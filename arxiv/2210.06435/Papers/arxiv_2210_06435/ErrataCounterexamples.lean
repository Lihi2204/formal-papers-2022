module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparna M P, P Paramanathan, "Bivariate
   fractal interpolation functions on triangular domain for numerical integration and
   approximation", arXiv:2210.06435 (v1), https://arxiv.org/abs/2210.06435. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06435.IntegrationAndError

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Instantiation and Source Counterexamples

This module provides:
1. Concrete non-degenerate 4-subtriangle instantiations:
   - `canonicalFourSubtriangleIFS` on $D = \mathrm{conv}\{(0, 0), (2, 0), (0, 2)\}$ with
     non-trivial interpolation data and uniform scaling $\alpha_{n7} = 1/3$, proving joint
     satisfiability of `ValidTriangulation`, `Nonempty (InterpSpace D)`, and bounded horizontal
     linear coefficients.
   - `strictFourSubtriangleIFS` on `strictTriangle`
     ($D = \mathrm{conv}\{(0, 0), (4, 1), (1, 4)\}$) with 4-subtriangle midpoint subdivision
     `fourSubVertsOf` and uniform scaling $\alpha_{n7} = 1/3$, proving `ValidTriangulation`,
     `Nonempty (InterpSpace D)`, strict $\ell_1$ horizontal contraction
     (`strictFourSubtriangleIFS_strict_contraction`), and the attractor–graph identity
     (`strictFourSubtriangleIFS_attractor_eq_graph`).
2. Compiling Lean counterexamples on genuine `TriangulationIFSData` instances for the
   source discrepancies documented in `README.md` (*Formalization Notes*):
   - `prop2_1_weightedR3_counterexample`: in `main.tex` (Section 2.2, Proposition 2.1,
     lines 184–227), no $\theta > 0$ makes `canonicalFourSubtriangleIFS` hyperbolic in the
     weighted $\ell_1$ metric $\sigma$ on `WeightedR3 θ` because $L_1$ preserves the horizontal
     $\ell_1$ distance $2$ between $(0, 0)$ and $(0, 2)$.
   - `erratum1_shared_edge_mismatch` (on `erratum1IFS`) and `erratum1Strict_shared_edge_mismatch`
     (on `erratum1StrictIFS`, which additionally satisfies strict $\ell_1$ contraction
     `erratum1Strict_hbase` and `WeightedR3`-hyperbolicity `erratum1Strict_hyperbolic`): in
     `main.tex` (Section 2.2, Proof of Theorem 2.1, lines 243–276), unequal vertical scaling
     factors $\alpha_{0,7} = 1/2 \neq -1/2 = \alpha_{3,7}$ across a shared edge yield distinct
     Read–Bajraktarević branches at an interior point of the shared edge $D_0 \cap D_3$.
   - `erratum2_lemma6_1_constant_counterexample`: in `main.tex` (Section 6, Proof of Lemma 6.1,
     lines 471 & 479), the unnormalized constant $k' = 12 \max_{n,j}|x_{nj}| \max_{n,j}|y_{nj}|$
     gives $w_f(\delta) k' \le 24 \varepsilon^4 < \varepsilon^2 / 16 \le \|f - g\|_\infty$ on a
     scaled triangulation of diameter $\sqrt{2}\varepsilon$ ($\varepsilon = 1/100$).
   - `erratum3_section3_signed_det_counterexample` (on `constOneFourSubtriangleIFS`): in `main.tex`
     (Section 3, lines 348 & 359), using the signed determinant $\det(L_n)$ rather than
     $|\det(L_n)|$ in the change-of-variables Jacobian gives $\det(L_3) = -1/4 < 0$ on the inverted
     central subtriangle $D_3$, yielding $B_{\mathrm{signed}} = M / 2 \neq M$ for the constant-one
     interpolant ($M > 0$, $A_{\mathrm{signed}} = 0$).
-/

namespace Papers.arxiv_2210_06435

public section

section FourSubtriangleGeometry

/-- Scaled 4-subtriangle vertex family on $D_\varepsilon = \mathrm{conv}\{(0,0), (\varepsilon,0),
(0,\varepsilon)\}$ subdivided at edge midpoints $(\varepsilon/2, 0)$, $(0, \varepsilon/2)$, and
$(\varepsilon/2, \varepsilon/2)$, properly 3-colored by vertex indices $0, 1, 2$:
- Color 0: $(0, 0)$ and $(\varepsilon/2, \varepsilon/2)$,
- Color 1: $(\varepsilon/2, 0)$ and $(0, \varepsilon)$,
- Color 2: $(0, \varepsilon/2)$ and $(\varepsilon, 0)$. -/
noncomputable def fourSubVerts (ε : ℝ) : Fin 4 → Fin 3 → Point2
  | 0, 0 => mkPoint2 0 0
  | 0, 1 => mkPoint2 (ε / 2) 0
  | 0, 2 => mkPoint2 0 (ε / 2)
  | 1, 0 => mkPoint2 (ε / 2) (ε / 2)
  | 1, 1 => mkPoint2 (ε / 2) 0
  | 1, 2 => mkPoint2 ε 0
  | 2, 0 => mkPoint2 (ε / 2) (ε / 2)
  | 2, 1 => mkPoint2 0 ε
  | 2, 2 => mkPoint2 0 (ε / 2)
  | 3, 0 => mkPoint2 (ε / 2) (ε / 2)
  | 3, 1 => mkPoint2 (ε / 2) 0
  | 3, 2 => mkPoint2 0 (ε / 2)

@[simp]
private theorem xCoord_mkPoint2' (a b : ℝ) : xCoord (mkPoint2 a b) = a := rfl

@[simp]
private theorem yCoord_mkPoint2' (a b : ℝ) : yCoord (mkPoint2 a b) = b := rfl

@[simp]
private theorem xCoord_add_pt (p q : Point2) : xCoord (p + q) = xCoord p + xCoord q := rfl

@[simp]
private theorem yCoord_add_pt (p q : Point2) : yCoord (p + q) = yCoord p + yCoord q := rfl

@[simp]
private theorem xCoord_smul_pt (c : ℝ) (p : Point2) : xCoord (c • p) = c * xCoord p := rfl

@[simp]
private theorem yCoord_smul_pt (c : ℝ) (p : Point2) : yCoord (c • p) = c * yCoord p := rfl

/-- Outer non-degenerate triangle $D_\varepsilon = \mathrm{conv}\{(0,0), (\varepsilon,0),
(0,\varepsilon)\}$ for $\varepsilon > 0$. -/
noncomputable def scaledBaseTriangle (ε : ℝ) (hε : 0 < ε) : Triangle2 where
  v₁ := mkPoint2 0 0
  v₂ := mkPoint2 ε 0
  v₃ := mkPoint2 0 ε
  area_ne_zero := by
    simp only [twiceSignedArea_def, xCoord_mkPoint2, yCoord_mkPoint2]
    have : (0 - ε) * (0 - ε) - (0 - 0) * (0 - 0) = ε ^ 2 := by ring
    rw [this]
    exact pow_ne_zero 2 hε.ne'

private theorem mem_scaledBaseDomain_iff {ε : ℝ} (hε : 0 < ε) (p : Point2) :
    p ∈ (scaledBaseTriangle ε hε).domain ↔
      0 ≤ xCoord p ∧ 0 ≤ yCoord p ∧ xCoord p + yCoord p ≤ ε := by
  have hb0 : baryCoord (scaledBaseTriangle ε hε) 0 p = (ε - xCoord p - yCoord p) / ε := by
    simp only [baryCoord_def, scaledBaseTriangle, twiceSignedArea_def,
      xCoord_mkPoint2, yCoord_mkPoint2]
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
    ring
  have hb1 : baryCoord (scaledBaseTriangle ε hε) 1 p = xCoord p / ε := by
    simp only [baryCoord_def, scaledBaseTriangle, twiceSignedArea_def,
      xCoord_mkPoint2, yCoord_mkPoint2]
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
    ring
  have hb2 : baryCoord (scaledBaseTriangle ε hε) 2 p = yCoord p / ε := by
    simp only [baryCoord_def, scaledBaseTriangle, twiceSignedArea_def,
      xCoord_mkPoint2, yCoord_mkPoint2]
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
    ring
  constructor
  · intro hp
    have h0 := baryCoord_nonneg_of_mem_domain (scaledBaseTriangle ε hε) hp 0
    have h1 := baryCoord_nonneg_of_mem_domain (scaledBaseTriangle ε hε) hp 1
    have h2 := baryCoord_nonneg_of_mem_domain (scaledBaseTriangle ε hε) hp 2
    rw [hb0, div_nonneg_iff] at h0
    rw [hb1, div_nonneg_iff] at h1
    rw [hb2, div_nonneg_iff] at h2
    rcases h0 with ⟨h0a, _⟩ | ⟨_, h0b⟩
    · rcases h1 with ⟨h1a, _⟩ | ⟨_, h1b⟩
      · rcases h2 with ⟨h2a, _⟩ | ⟨_, h2b⟩
        · exact ⟨h1a, h2a, by linarith⟩
        · linarith
      · linarith
    · linarith
  · rintro ⟨hx, hy, hxy⟩
    have hsum : baryCoord (scaledBaseTriangle ε hε) 0 p +
        baryCoord (scaledBaseTriangle ε hε) 1 p +
        baryCoord (scaledBaseTriangle ε hε) 2 p = 1 := by
      rw [hb0, hb1, hb2]
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp
      ring
    have hrec := baryCoord_reconstruct (scaledBaseTriangle ε hε) p
    rw [← hrec]
    have hsum_mem := (convex_convexHull ℝ
        ({(scaledBaseTriangle ε hε).v₁, (scaledBaseTriangle ε hε).v₂,
          (scaledBaseTriangle ε hε).v₃} : Set Point2)).sum_mem (t := Finset.univ)
      (w := fun i => baryCoord (scaledBaseTriangle ε hε) i p)
      (z := (scaledBaseTriangle ε hε).vertex)
      (fun i _ => by
        fin_cases i
        · change 0 ≤ baryCoord (scaledBaseTriangle ε hε) 0 p
          rw [hb0]; exact div_nonneg (by linarith) hε.le
        · change 0 ≤ baryCoord (scaledBaseTriangle ε hε) 1 p
          rw [hb1]; exact div_nonneg hx hε.le
        · change 0 ≤ baryCoord (scaledBaseTriangle ε hε) 2 p
          rw [hb2]; exact div_nonneg hy hε.le)
      (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
      (fun i _ => by
        fin_cases i <;> simp only [Triangle2.vertex_def] <;> exact subset_convexHull ℝ _ (by simp))
    dsimp only [Triangle2.domain_def]
    simpa only [Fin.sum_univ_three, Triangle2.vertex_def, add_assoc] using hsum_mem

theorem fourSubVerts_nondeg {ε : ℝ} (hε : 0 < ε) (n : Fin 4) :
    twiceSignedArea (fourSubVerts ε n 0) (fourSubVerts ε n 1) (fourSubVerts ε n 2) ≠ 0 := by
  have hε2 : ε / 2 ≠ 0 := div_ne_zero hε.ne' (by norm_num)
  fin_cases n <;>
    simp only [fourSubVerts, twiceSignedArea_def, xCoord_mkPoint2, yCoord_mkPoint2]
  · have h : (0 - ε / 2) * (0 - ε / 2) - (0 - 0) * (0 - 0) = (ε / 2) ^ 2 := by ring
    rw [h]; exact pow_ne_zero 2 hε2
  · have h : (ε / 2 - ε / 2) * (ε / 2 - 0) - (ε / 2 - ε) * (ε / 2 - 0) = (ε / 2) ^ 2 := by ring
    rw [h]; exact pow_ne_zero 2 hε2
  · have h : (ε / 2 - 0) * (ε / 2 - ε / 2) - (ε / 2 - 0) * (ε / 2 - ε) = (ε / 2) ^ 2 := by ring
    rw [h]; exact pow_ne_zero 2 hε2
  · have h : (ε / 2 - ε / 2) * (ε / 2 - ε / 2) - (ε / 2 - 0) * (ε / 2 - 0) =
        -((ε / 2) ^ 2) := by ring
    rw [h]; exact neg_ne_zero.mpr (pow_ne_zero 2 hε2)

theorem fourSubVerts_mem_domain {ε : ℝ} (hε : 0 < ε) (n : Fin 4) (j : Fin 3) :
    fourSubVerts ε n j ∈ (scaledBaseTriangle ε hε).domain := by
  rw [mem_scaledBaseDomain_iff hε]
  fin_cases n <;> fin_cases j <;>
    simp only [fourSubVerts, xCoord_mkPoint2, yCoord_mkPoint2] <;>
    refine ⟨by linarith, by linarith, by linarith⟩

theorem fourSubVerts_cover {ε : ℝ} (hε : 0 < ε) :
    (scaledBaseTriangle ε hε).domain =
      ⋃ n : Fin 4, convexHull ℝ (Set.range (fourSubVerts ε n)) := by
  ext p
  constructor
  · intro hp
    rw [mem_scaledBaseDomain_iff hε] at hp
    rcases hp with ⟨hx, hy, hxy⟩
    rw [Set.mem_iUnion]
    have hε2 : ε / 2 ≠ 0 := div_ne_zero hε.ne' (by norm_num)
    by_cases hx1 : xCoord p ≤ ε / 2
    · by_cases hy1 : yCoord p ≤ ε / 2
      · by_cases hsum1 : xCoord p + yCoord p ≤ ε / 2
        · refine ⟨0, ?_⟩
          let w0 := (ε / 2 - xCoord p - yCoord p) / (ε / 2)
          let w1 := xCoord p / (ε / 2)
          let w2 := yCoord p / (ε / 2)
          have hp_eq : w0 • fourSubVerts ε 0 0 + w1 • fourSubVerts ε 0 1 +
              w2 • fourSubVerts ε 0 2 = p := by
            apply point2_ext <;> simp [w0, w1, w2, fourSubVerts] <;> field_simp
          rw [← hp_eq]
          have hsum_mem := (convex_convexHull ℝ (Set.range (fourSubVerts ε 0))).sum_mem
            (t := Finset.univ) (w := ![w0, w1, w2]) (z := fourSubVerts ε 0)
            (fun i _ => by
              fin_cases i <;> dsimp [w0, w1, w2] <;>
                exact div_nonneg (by linarith) (by linarith))
            (by simp [Fin.sum_univ_three, w0, w1, w2]; field_simp; ring)
            (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
          simpa [Fin.sum_univ_three, add_assoc] using hsum_mem
        · refine ⟨3, ?_⟩
          let w0 := (xCoord p + yCoord p - ε / 2) / (ε / 2)
          let w1 := (ε / 2 - yCoord p) / (ε / 2)
          let w2 := (ε / 2 - xCoord p) / (ε / 2)
          have hp_eq : w0 • fourSubVerts ε 3 0 + w1 • fourSubVerts ε 3 1 +
              w2 • fourSubVerts ε 3 2 = p := by
            apply point2_ext <;>
              simp only [w0, w1, w2, fourSubVerts, xCoord_add_pt, xCoord_smul_pt,
                yCoord_add_pt, yCoord_smul_pt, xCoord_mkPoint2, yCoord_mkPoint2] <;>
              (field_simp; linarith)
          rw [← hp_eq]
          have hsum_mem := (convex_convexHull ℝ (Set.range (fourSubVerts ε 3))).sum_mem
            (t := Finset.univ) (w := ![w0, w1, w2]) (z := fourSubVerts ε 3)
            (fun i _ => by
              fin_cases i <;> dsimp [w0, w1, w2] <;>
                exact div_nonneg (by linarith) (by linarith))
            (by simp [Fin.sum_univ_three, w0, w1, w2]; field_simp; ring)
            (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
          simpa [Fin.sum_univ_three, add_assoc] using hsum_mem
      · refine ⟨2, ?_⟩
        let w0 := xCoord p / (ε / 2)
        let w1 := (yCoord p - ε / 2) / (ε / 2)
        let w2 := (ε - xCoord p - yCoord p) / (ε / 2)
        have hp_eq : w0 • fourSubVerts ε 2 0 + w1 • fourSubVerts ε 2 1 +
            w2 • fourSubVerts ε 2 2 = p := by
          apply point2_ext <;> simp [w0, w1, w2, fourSubVerts] <;> field_simp; ring
        rw [← hp_eq]
        have hsum_mem := (convex_convexHull ℝ (Set.range (fourSubVerts ε 2))).sum_mem
          (t := Finset.univ) (w := ![w0, w1, w2]) (z := fourSubVerts ε 2)
          (fun i _ => by
            fin_cases i <;> dsimp [w0, w1, w2] <;>
              exact div_nonneg (by linarith) (by linarith))
          (by simp [Fin.sum_univ_three, w0, w1, w2]; field_simp; ring)
          (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
        simpa [Fin.sum_univ_three, add_assoc] using hsum_mem
    · refine ⟨1, ?_⟩
      let w0 := yCoord p / (ε / 2)
      let w1 := (ε - xCoord p - yCoord p) / (ε / 2)
      let w2 := (xCoord p - ε / 2) / (ε / 2)
      have hp_eq : w0 • fourSubVerts ε 1 0 + w1 • fourSubVerts ε 1 1 +
          w2 • fourSubVerts ε 1 2 = p := by
        apply point2_ext <;> simp [w0, w1, w2, fourSubVerts] <;> field_simp; ring
      rw [← hp_eq]
      have hsum_mem := (convex_convexHull ℝ (Set.range (fourSubVerts ε 1))).sum_mem
        (t := Finset.univ) (w := ![w0, w1, w2]) (z := fourSubVerts ε 1)
        (fun i _ => by
          fin_cases i <;> dsimp [w0, w1, w2] <;>
            exact div_nonneg (by linarith) (by linarith))
        (by simp [Fin.sum_univ_three, w0, w1, w2]; field_simp; ring)
        (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
      simpa [Fin.sum_univ_three, add_assoc] using hsum_mem
  · intro hp
    rw [Set.mem_iUnion] at hp
    rcases hp with ⟨n, hn⟩
    refine convexHull_min ?_ (convex_convexHull ℝ _) hn
    rintro _ ⟨j, rfl⟩
    exact fourSubVerts_mem_domain hε n j

private theorem fourSubVerts_valid_geom {ε : ℝ} (hε : 0 < ε) (n m : Fin 4) (p : Point2)
    (hn : p ∈ convexHull ℝ (Set.range (fourSubVerts ε n)))
    (hm : p ∈ convexHull ℝ (Set.range (fourSubVerts ε m))) :
    p ∈ convexHull ℝ {q : Point2 | ∃ j : Fin 3,
      fourSubVerts ε n j = q ∧ fourSubVerts ε m j = q} := by
  have hn_ineq : ∀ r : Fin 4, ∀ q ∈ convexHull ℝ (Set.range (fourSubVerts ε r)),
      match r with
      | 0 => 0 ≤ xCoord q ∧ 0 ≤ yCoord q ∧ xCoord q + yCoord q ≤ ε / 2
      | 1 => ε / 2 ≤ xCoord q ∧ 0 ≤ yCoord q ∧ xCoord q + yCoord q ≤ ε
      | 2 => 0 ≤ xCoord q ∧ ε / 2 ≤ yCoord q ∧ xCoord q + yCoord q ≤ ε
      | 3 => xCoord q ≤ ε / 2 ∧ yCoord q ≤ ε / 2 ∧ ε / 2 ≤ xCoord q + yCoord q := by
    intro r q hq
    fin_cases r
    all_goals dsimp only
    · refine convexHull_min (t := {x | 0 ≤ xCoord x ∧ 0 ≤ yCoord x ∧ xCoord x + yCoord x ≤ ε / 2})
        ?_ (fun x hx y hy a b ha hb hab => ?_) hq
      · intro x hx; rcases hx with ⟨j, rfl⟩
        fin_cases j <;>
          simp only [fourSubVerts, xCoord_mkPoint2, yCoord_mkPoint2, Set.mem_ofPred_eq] <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [Set.mem_ofPred_eq, xCoord_add_pt, xCoord_smul_pt, yCoord_add_pt, yCoord_smul_pt]
          at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · refine convexHull_min (t := {x | ε / 2 ≤ xCoord x ∧ 0 ≤ yCoord x ∧ xCoord x + yCoord x ≤ ε})
        ?_ (fun x hx y hy a b ha hb hab => ?_) hq
      · intro x hx; rcases hx with ⟨j, rfl⟩
        fin_cases j <;>
          simp only [fourSubVerts, xCoord_mkPoint2, yCoord_mkPoint2, Set.mem_ofPred_eq] <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [Set.mem_ofPred_eq, xCoord_add_pt, xCoord_smul_pt, yCoord_add_pt, yCoord_smul_pt]
          at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · refine convexHull_min (t := {x | 0 ≤ xCoord x ∧ ε / 2 ≤ yCoord x ∧ xCoord x + yCoord x ≤ ε})
        ?_ (fun x hx y hy a b ha hb hab => ?_) hq
      · intro x hx; rcases hx with ⟨j, rfl⟩
        fin_cases j <;>
          simp only [fourSubVerts, xCoord_mkPoint2, yCoord_mkPoint2, Set.mem_ofPred_eq] <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [Set.mem_ofPred_eq, xCoord_add_pt, xCoord_smul_pt, yCoord_add_pt, yCoord_smul_pt]
          at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · refine convexHull_min
        (t := {x | xCoord x ≤ ε / 2 ∧ yCoord x ≤ ε / 2 ∧ ε / 2 ≤ xCoord x + yCoord x})
        ?_ (fun x hx y hy a b ha hb hab => ?_) hq
      · intro x hx; rcases hx with ⟨j, rfl⟩
        fin_cases j <;>
          simp only [fourSubVerts, xCoord_mkPoint2, yCoord_mkPoint2, Set.mem_ofPred_eq] <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [Set.mem_ofPred_eq, xCoord_add_pt, xCoord_smul_pt, yCoord_add_pt, yCoord_smul_pt]
          at hx hy ⊢
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hn_p := hn_ineq n p hn
  have hm_p := hn_ineq m p hm
  have hε2 : ε / 2 ≠ 0 := div_ne_zero hε.ne' (by norm_num)
  let S : Set Point2 := {q : Point2 | ∃ j : Fin 3,
    fourSubVerts ε n j = q ∧ fourSubVerts ε m j = q}
  change p ∈ convexHull ℝ S
  fin_cases n <;> fin_cases m
  all_goals dsimp only at hn_p hm_p ⊢
  · convert hn using 2; ext q; simp [S]
  · have hp_eq : p = mkPoint2 (ε / 2) 0 := point2_ext (by simp; linarith) (by simp; linarith)
    rw [hp_eq]
    exact subset_convexHull ℝ S ⟨1, by simp [fourSubVerts], by simp [fourSubVerts]⟩
  · have hp_eq : p = mkPoint2 0 (ε / 2) := point2_ext (by simp; linarith) (by simp; linarith)
    rw [hp_eq]
    exact subset_convexHull ℝ S ⟨2, by simp [fourSubVerts], by simp [fourSubVerts]⟩
  · have hsum1 : xCoord p + yCoord p = ε / 2 := by linarith
    let w1 := xCoord p / (ε / 2)
    let w2 := yCoord p / (ε / 2)
    have hp_eq : w1 • mkPoint2 (ε / 2) 0 + w2 • mkPoint2 0 (ε / 2) = p := by
      apply point2_ext <;> simp [w1, w2] <;> field_simp
    rw [← hp_eq]
    refine convex_convexHull ℝ S
      (subset_convexHull ℝ S ⟨1, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (subset_convexHull ℝ S ⟨2, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) ?_
    dsimp [w1, w2]; field_simp; linarith
  · have hp_eq : p = mkPoint2 (ε / 2) 0 := point2_ext (by simp; linarith) (by simp; linarith)
    rw [hp_eq]
    exact subset_convexHull ℝ S ⟨1, by simp [fourSubVerts], by simp [fourSubVerts]⟩
  · convert hn using 2; ext q; simp [S]
  · have hp_eq : p = mkPoint2 (ε / 2) (ε / 2) := point2_ext (by simp; linarith) (by simp; linarith)
    rw [hp_eq]
    exact subset_convexHull ℝ S ⟨0, by simp [fourSubVerts], by simp [fourSubVerts]⟩
  · have hx1 : xCoord p = ε / 2 := by linarith
    let w0 := yCoord p / (ε / 2)
    let w1 := (ε / 2 - yCoord p) / (ε / 2)
    have hp_eq : w0 • mkPoint2 (ε / 2) (ε / 2) + w1 • mkPoint2 (ε / 2) 0 = p := by
      apply point2_ext <;> simp [w0, w1] <;> field_simp; linarith
    rw [← hp_eq]
    refine convex_convexHull ℝ S
      (subset_convexHull ℝ S ⟨0, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (subset_convexHull ℝ S ⟨1, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) ?_
    dsimp [w0, w1]; field_simp; linarith
  · have hp_eq : p = mkPoint2 0 (ε / 2) := point2_ext (by simp; linarith) (by simp; linarith)
    rw [hp_eq]
    exact subset_convexHull ℝ S ⟨2, by simp [fourSubVerts], by simp [fourSubVerts]⟩
  · have hp_eq : p = mkPoint2 (ε / 2) (ε / 2) := point2_ext (by simp; linarith) (by simp; linarith)
    rw [hp_eq]
    exact subset_convexHull ℝ S ⟨0, by simp [fourSubVerts], by simp [fourSubVerts]⟩
  · convert hn using 2; ext q; simp [S]
  · have hy1 : yCoord p = ε / 2 := by linarith
    let w0 := xCoord p / (ε / 2)
    let w2 := (ε / 2 - xCoord p) / (ε / 2)
    have hp_eq : w0 • mkPoint2 (ε / 2) (ε / 2) + w2 • mkPoint2 0 (ε / 2) = p := by
      apply point2_ext <;> simp [w0, w2] <;> field_simp; linarith
    rw [← hp_eq]
    refine convex_convexHull ℝ S
      (subset_convexHull ℝ S ⟨0, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (subset_convexHull ℝ S ⟨2, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) ?_
    dsimp [w0, w2]; field_simp; linarith
  · have hsum1 : xCoord p + yCoord p = ε / 2 := by linarith
    let w1 := xCoord p / (ε / 2)
    let w2 := yCoord p / (ε / 2)
    have hp_eq : w1 • mkPoint2 (ε / 2) 0 + w2 • mkPoint2 0 (ε / 2) = p := by
      apply point2_ext <;> simp [w1, w2] <;> field_simp
    rw [← hp_eq]
    refine convex_convexHull ℝ S
      (subset_convexHull ℝ S ⟨1, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (subset_convexHull ℝ S ⟨2, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) ?_
    dsimp [w1, w2]; field_simp; linarith
  · have hx1 : xCoord p = ε / 2 := by linarith
    let w0 := yCoord p / (ε / 2)
    let w1 := (ε / 2 - yCoord p) / (ε / 2)
    have hp_eq : w0 • mkPoint2 (ε / 2) (ε / 2) + w1 • mkPoint2 (ε / 2) 0 = p := by
      apply point2_ext <;> simp [w0, w1] <;> field_simp; linarith
    rw [← hp_eq]
    refine convex_convexHull ℝ S
      (subset_convexHull ℝ S ⟨0, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (subset_convexHull ℝ S ⟨1, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) ?_
    dsimp [w0, w1]; field_simp; linarith
  · have hy1 : yCoord p = ε / 2 := by linarith
    let w0 := xCoord p / (ε / 2)
    let w2 := (ε / 2 - xCoord p) / (ε / 2)
    have hp_eq : w0 • mkPoint2 (ε / 2) (ε / 2) + w2 • mkPoint2 0 (ε / 2) = p := by
      apply point2_ext <;> simp [w0, w2] <;> field_simp; linarith
    rw [← hp_eq]
    refine convex_convexHull ℝ S
      (subset_convexHull ℝ S ⟨0, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (subset_convexHull ℝ S ⟨2, by simp [fourSubVerts], by simp [fourSubVerts]⟩)
      (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith)) ?_
    dsimp [w0, w2]; field_simp; linarith
  · convert hn using 2; ext q; simp [S]

/-- 4-subtriangle midpoint subdivision of an arbitrary non-degenerate triangle `T`, properly
3-colored by vertex indices `0, 1, 2`. -/
@[expose] noncomputable def fourSubVertsOf (T : Triangle2) : Fin 4 → Fin 3 → Point2
  | 0, 0 => T.v₁
  | 0, 1 => ((1 : ℝ) / 2) • (T.v₁ + T.v₂)
  | 0, 2 => ((1 : ℝ) / 2) • (T.v₁ + T.v₃)
  | 1, 0 => ((1 : ℝ) / 2) • (T.v₂ + T.v₃)
  | 1, 1 => ((1 : ℝ) / 2) • (T.v₁ + T.v₂)
  | 1, 2 => T.v₂
  | 2, 0 => ((1 : ℝ) / 2) • (T.v₂ + T.v₃)
  | 2, 1 => T.v₃
  | 2, 2 => ((1 : ℝ) / 2) • (T.v₁ + T.v₃)
  | 3, 0 => ((1 : ℝ) / 2) • (T.v₂ + T.v₃)
  | 3, 1 => ((1 : ℝ) / 2) • (T.v₁ + T.v₂)
  | 3, 2 => ((1 : ℝ) / 2) • (T.v₁ + T.v₃)

theorem fourSubVertsOf_0_0 (T : Triangle2) : fourSubVertsOf T 0 0 = T.v₁ := rfl
theorem fourSubVertsOf_0_1 (T : Triangle2) :
    fourSubVertsOf T 0 1 = ((1 : ℝ) / 2) • (T.v₁ + T.v₂) := rfl
theorem fourSubVertsOf_0_2 (T : Triangle2) :
    fourSubVertsOf T 0 2 = ((1 : ℝ) / 2) • (T.v₁ + T.v₃) := rfl
theorem fourSubVertsOf_1_0 (T : Triangle2) :
    fourSubVertsOf T 1 0 = ((1 : ℝ) / 2) • (T.v₂ + T.v₃) := rfl
theorem fourSubVertsOf_3_1 (T : Triangle2) :
    fourSubVertsOf T 3 1 = ((1 : ℝ) / 2) • (T.v₁ + T.v₂) := rfl
theorem fourSubVertsOf_3_2 (T : Triangle2) :
    fourSubVertsOf T 3 2 = ((1 : ℝ) / 2) • (T.v₁ + T.v₃) := rfl

/-- Canonical affine equivalence mapping the standard reference triangle
$\mathrm{conv}\{(0, 0), (1, 0), (0, 1)\}$ onto `T`. -/
noncomputable def stdToTriangle (T : Triangle2) : Point2 ≃ᵃ[ℝ] Point2 :=
  let detT := twiceSignedArea T.v₁ T.v₂ T.v₃
  let dx2 := xCoord T.v₂ - xCoord T.v₁
  let dy2 := yCoord T.v₂ - yCoord T.v₁
  let dx3 := xCoord T.v₃ - xCoord T.v₁
  let dy3 := yCoord T.v₃ - yCoord T.v₁
  { toFun := fun p => mkPoint2
      (xCoord T.v₁ + dx2 * xCoord p + dx3 * yCoord p)
      (yCoord T.v₁ + dy2 * xCoord p + dy3 * yCoord p)
    invFun := fun q => mkPoint2
      ((dy3 * (xCoord q - xCoord T.v₁) - dx3 * (yCoord q - yCoord T.v₁)) / detT)
      ((-dy2 * (xCoord q - xCoord T.v₁) + dx2 * (yCoord q - yCoord T.v₁)) / detT)
    left_inv := fun p => by
      have hdet : detT ≠ 0 := T.area_ne_zero
      have hdet_eq : detT = dx2 * dy3 - dx3 * dy2 := by
        dsimp [detT, dx2, dy2, dx3, dy3, twiceSignedArea_def]
        ring
      apply point2_ext <;>
        simp only [xCoord_mkPoint2, yCoord_mkPoint2] <;>
        (field_simp [hdet]; rw [hdet_eq]; ring)
    right_inv := fun q => by
      have hdet : detT ≠ 0 := T.area_ne_zero
      have hdet_eq : detT = dx2 * dy3 - dx3 * dy2 := by
        dsimp [detT, dx2, dy2, dx3, dy3, twiceSignedArea_def]
        ring
      apply point2_ext <;>
        simp only [xCoord_mkPoint2, yCoord_mkPoint2] <;>
        (field_simp [hdet]; rw [hdet_eq]; ring)
    linear :=
      { toFun := fun p => mkPoint2
          (dx2 * xCoord p + dx3 * yCoord p)
          (dy2 * xCoord p + dy3 * yCoord p)
        invFun := fun q => mkPoint2
          ((dy3 * xCoord q - dx3 * yCoord q) / detT)
          ((-dy2 * xCoord q + dx2 * yCoord q) / detT)
        map_add' := fun p q => by
          apply point2_ext <;>
            simp only [xCoord_add_pt, yCoord_add_pt, xCoord_mkPoint2, yCoord_mkPoint2] <;> ring
        map_smul' := fun r p => by
          apply point2_ext <;>
            simp only [xCoord_smul_pt, yCoord_smul_pt, xCoord_mkPoint2, yCoord_mkPoint2,
              RingHom.id_apply] <;> ring
        left_inv := fun p => by
          have hdet : detT ≠ 0 := T.area_ne_zero
          have hdet_eq : detT = dx2 * dy3 - dx3 * dy2 := by
            dsimp [detT, dx2, dy2, dx3, dy3, twiceSignedArea_def]
            ring
          apply point2_ext <;>
            simp only [xCoord_mkPoint2, yCoord_mkPoint2] <;>
            (field_simp [hdet]; rw [hdet_eq]; ring)
        right_inv := fun q => by
          have hdet : detT ≠ 0 := T.area_ne_zero
          have hdet_eq : detT = dx2 * dy3 - dx3 * dy2 := by
            dsimp [detT, dx2, dy2, dx3, dy3, twiceSignedArea_def]
            ring
          apply point2_ext <;>
            simp only [xCoord_mkPoint2, yCoord_mkPoint2] <;>
            (field_simp [hdet]; rw [hdet_eq]; ring) }
    map_vadd' := fun p v => by
      dsimp only [vadd_eq_add]
      apply point2_ext <;>
        simp only [Equiv.coe_fn_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          xCoord_add_pt, yCoord_add_pt, xCoord_mkPoint2, yCoord_mkPoint2] <;>
        ring }

private theorem stdToTriangle_apply_vertex (T : Triangle2) (j : Fin 3) :
    stdToTriangle T ((scaledBaseTriangle 1 zero_lt_one).vertex j) = T.vertex j := by
  fin_cases j <;> apply point2_ext <;>
    simp [stdToTriangle, scaledBaseTriangle, Triangle2.vertex_def,
      xCoord_mkPoint2, yCoord_mkPoint2]

theorem stdToTriangle_apply_fourSubVerts (T : Triangle2) (n : Fin 4) (j : Fin 3) :
    stdToTriangle T (fourSubVerts 1 n j) = fourSubVertsOf T n j := by
  fin_cases n <;> fin_cases j <;> apply point2_ext <;>
    simp [stdToTriangle, fourSubVerts, fourSubVertsOf,
      xCoord_add_pt, yCoord_add_pt, xCoord_smul_pt, yCoord_smul_pt,
      xCoord_mkPoint2, yCoord_mkPoint2] <;>
    ring

private theorem twiceSignedArea_stdToTriangle (T : Triangle2) (p₁ p₂ p₃ : Point2) :
    twiceSignedArea (stdToTriangle T p₁) (stdToTriangle T p₂) (stdToTriangle T p₃) =
      twiceSignedArea T.v₁ T.v₂ T.v₃ * twiceSignedArea p₁ p₂ p₃ := by
  simp only [stdToTriangle, twiceSignedArea_def, AffineEquiv.coe_mk, Equiv.coe_fn_mk,
    xCoord_mkPoint2, yCoord_mkPoint2]
  ring

private theorem stdToTriangle_image_domain (T : Triangle2) :
    stdToTriangle T '' (scaledBaseTriangle 1 zero_lt_one).domain = T.domain := by
  change (stdToTriangle T).toAffineMap ''
      convexHull ℝ ({(scaledBaseTriangle 1 zero_lt_one).v₁,
        (scaledBaseTriangle 1 zero_lt_one).v₂,
        (scaledBaseTriangle 1 zero_lt_one).v₃} : Set Point2) =
    convexHull ℝ ({T.v₁, T.v₂, T.v₃} : Set Point2)
  rw [AffineMap.image_convexHull]
  congr 1
  ext q
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
    AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨p, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (stdToTriangle_apply_vertex T 0)
    · exact Or.inr (Or.inl (stdToTriangle_apply_vertex T 1))
    · exact Or.inr (Or.inr (stdToTriangle_apply_vertex T 2))
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, stdToTriangle_apply_vertex T 0⟩
    · exact ⟨_, Or.inr (Or.inl rfl), stdToTriangle_apply_vertex T 1⟩
    · exact ⟨_, Or.inr (Or.inr rfl), stdToTriangle_apply_vertex T 2⟩

private theorem stdToTriangle_image_subDomain (T : Triangle2) (n : Fin 4) :
    stdToTriangle T '' convexHull ℝ (Set.range (fourSubVerts 1 n)) =
      convexHull ℝ (Set.range (fourSubVertsOf T n)) := by
  change (stdToTriangle T).toAffineMap '' convexHull ℝ (Set.range (fourSubVerts 1 n)) =
    convexHull ℝ (Set.range (fourSubVertsOf T n))
  rw [AffineMap.image_convexHull, ← Set.range_comp]
  congr 1
  ext q
  simp only [Set.mem_range, Function.comp_apply, AffineEquiv.coe_toAffineMap,
    stdToTriangle_apply_fourSubVerts]

theorem fourSubVertsOf_nondeg (T : Triangle2) (n : Fin 4) :
    twiceSignedArea (fourSubVertsOf T n 0) (fourSubVertsOf T n 1) (fourSubVertsOf T n 2) ≠ 0 := by
  rw [← stdToTriangle_apply_fourSubVerts T n 0, ← stdToTriangle_apply_fourSubVerts T n 1,
    ← stdToTriangle_apply_fourSubVerts T n 2, twiceSignedArea_stdToTriangle]
  exact mul_ne_zero T.area_ne_zero (fourSubVerts_nondeg zero_lt_one n)

theorem fourSubVertsOf_mem_domain (T : Triangle2) (n : Fin 4) (j : Fin 3) :
    fourSubVertsOf T n j ∈ T.domain := by
  rw [← stdToTriangle_apply_fourSubVerts, ← stdToTriangle_image_domain]
  exact Set.mem_image_of_mem _ (fourSubVerts_mem_domain zero_lt_one n j)

theorem fourSubVertsOf_cover (T : Triangle2) :
    T.domain = ⋃ n : Fin 4, convexHull ℝ (Set.range (fourSubVertsOf T n)) := by
  rw [← stdToTriangle_image_domain T, fourSubVerts_cover zero_lt_one, Set.image_iUnion]
  exact Set.iUnion_congr fun n => stdToTriangle_image_subDomain T n

theorem fourSubVertsOf_valid_geom (T : Triangle2) (n m : Fin 4) (p : Point2)
    (hn : p ∈ convexHull ℝ (Set.range (fourSubVertsOf T n)))
    (hm : p ∈ convexHull ℝ (Set.range (fourSubVertsOf T m))) :
    p ∈ convexHull ℝ {q : Point2 | ∃ j : Fin 3,
      fourSubVertsOf T n j = q ∧ fourSubVertsOf T m j = q} := by
  rw [← stdToTriangle_image_subDomain T n] at hn
  rw [← stdToTriangle_image_subDomain T m] at hm
  obtain ⟨p₀, hp₀n, rfl⟩ := hn
  obtain ⟨p₁, hp₁m, hp_eq⟩ := hm
  have hp₀₁ : p₀ = p₁ := (stdToTriangle T).injective hp_eq.symm
  subst hp₀₁
  have hgeom := fourSubVerts_valid_geom zero_lt_one n m p₀ hp₀n hp₁m
  have himg : stdToTriangle T p₀ ∈ (stdToTriangle T).toAffineMap ''
      convexHull ℝ {q : Point2 | ∃ j : Fin 3, fourSubVerts 1 n j = q ∧ fourSubVerts 1 m j = q} :=
    Set.mem_image_of_mem _ hgeom
  rw [AffineMap.image_convexHull] at himg
  refine convexHull_mono ?_ himg
  rintro q ⟨q₀, ⟨j, rfl, hmj⟩, rfl⟩
  have hmj' : stdToTriangle T (fourSubVerts 1 m j) = stdToTriangle T (fourSubVerts 1 n j) :=
    congrArg (stdToTriangle T) hmj
  rw [stdToTriangle_apply_fourSubVerts] at hmj'
  exact ⟨j, (stdToTriangle_apply_fourSubVerts T n j).symm, hmj'⟩

private theorem continuous_xCoord : Continuous xCoord :=
  (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)

private theorem continuous_yCoord : Continuous yCoord :=
  (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)

end FourSubtriangleGeometry

section CanonicalInstance

/-- Non-degenerate 4-subtriangle `TriangulationIFSData` on $D = \mathrm{conv}\{(0,0), (2,0),
(0,2)\}$ with non-trivial vertex/midpoint data and uniform vertical scaling $\alpha_{n7} = 1/3$. -/
@[expose] noncomputable def canonicalFourSubtriangleIFS : TriangulationIFSData where
  base := scaledBaseTriangle 2 (by norm_num)
  zBase := ![1, 3, 3]
  ι := Fin 4
  subVerts := fourSubVerts 2
  subVerts_nondeg := fourSubVerts_nondeg (by norm_num)
  subVerts_mem_domain := fourSubVerts_mem_domain (by norm_num)
  zSub
    | 0 => ![1, 2, 2]
    | 1 => ![3, 2, 3]
    | 2 => ![3, 3, 2]
    | 3 => ![3, 2, 2]
  zSub_consistent := by
    intro n m j k h
    fin_cases n <;> fin_cases m <;> fin_cases j <;> fin_cases k <;>
      simp [fourSubVerts, mkPoint2_def] at h ⊢
  zSub_base_consistent := by
    intro n j k h
    fin_cases n <;> fin_cases j <;> fin_cases k <;>
      simp [fourSubVerts, scaledBaseTriangle, Triangle2.vertex_def, mkPoint2_def] at h ⊢
  alpha7 := fun _ => 1 / 3
  abs_alpha7_lt_one := fun _ => by norm_num
  cover_domain := fourSubVerts_cover (by norm_num)

/-- The canonical 4-subtriangle IFS satisfies `ValidTriangulation` (edge-to-edge vertex-color
matching and shared-edge vertical scaling compatibility). -/
theorem canonicalFourSubtriangleIFS_valid : canonicalFourSubtriangleIFS.ValidTriangulation :=
  ⟨fun n m p hn hm => fourSubVerts_valid_geom (by norm_num) n m p hn hm,
   fun _ _ _ _ _ _ => rfl⟩

/-- The affine function $f_0(x, y) = 1 + x + y$ inhabits `InterpSpace canonicalFourSubtriangleIFS`,
confirming joint non-vacuity of `ValidTriangulation` and `Nonempty (InterpSpace D)`. -/
theorem canonicalFourSubtriangleIFS_nonempty_interpSpace :
    Nonempty (InterpSpace canonicalFourSubtriangleIFS) := by
  refine ⟨⟨⟨fun p => 1 + xCoord p.1 + yCoord p.1,
    (continuous_const.add (continuous_xCoord.comp continuous_subtype_val)).add
      (continuous_yCoord.comp continuous_subtype_val)⟩, ?_⟩⟩
  intro n j
  change 1 + xCoord (canonicalFourSubtriangleIFS.subVerts n j) +
      yCoord (canonicalFourSubtriangleIFS.subVerts n j) =
    canonicalFourSubtriangleIFS.zSub n j
  fin_cases n <;> fin_cases j <;>
    simp [canonicalFourSubtriangleIFS, fourSubVerts] <;>
    norm_num

/-- Every subtriangle affine map $L_n$ of `canonicalFourSubtriangleIFS` satisfies the horizontal
column-sum bounds $|α_{n1}| + |α_{n3}| \le 1$ and $|α_{n2}| + |α_{n4}| \le 1$ (with strict
equality $1/2$ on the corner and central triangles $n \in \{0, 3\}$). -/
theorem canonicalFourSubtriangleIFS_horizontal_bounds (n : Fin 4) :
    |canonicalFourSubtriangleIFS.alpha1 n| +
      |canonicalFourSubtriangleIFS.alpha3 n| ≤ 1 ∧
    |canonicalFourSubtriangleIFS.alpha2 n| +
      |canonicalFourSubtriangleIFS.alpha4 n| ≤ 1 := by
  fin_cases n <;>
    simp [canonicalFourSubtriangleIFS, TriangulationIFSData.alpha1_def,
      TriangulationIFSData.alpha2_def, TriangulationIFSData.alpha3_def,
      TriangulationIFSData.alpha4_def, TriangulationIFSData.baseDet_def, scaledBaseTriangle,
      fourSubVerts, twiceSignedArea_def, xCoord_mkPoint2, yCoord_mkPoint2] <;>
    norm_num

/-- Non-degenerate acute triangle $T_{\mathrm{strict}} = \mathrm{conv}\{(0, 0), (4, 1), (1, 4)\}$
for which all four midpoint-subdivision affine maps $L_n$ are strict $\ell_1$ contractions. -/
@[expose] noncomputable def strictTriangle : Triangle2 where
  v₁ := mkPoint2 0 0
  v₂ := mkPoint2 4 1
  v₃ := mkPoint2 1 4
  area_ne_zero := by
    simp only [twiceSignedArea_def, xCoord_mkPoint2, yCoord_mkPoint2]
    norm_num

/-- Strict contraction 4-subtriangle `TriangulationIFSData` witness on `strictTriangle` with
midpoint subdivision `fourSubVertsOf strictTriangle`, affine interpolation data
$z(x, y) = 1 + x + 2y$, and uniform vertical scaling $\alpha_{n7} = 1/3$. -/
@[expose] noncomputable def strictFourSubtriangleIFS : TriangulationIFSData where
  base := strictTriangle
  zBase j :=
    let q := strictTriangle.vertex j
    1 + xCoord q + 2 * yCoord q
  ι := Fin 4
  subVerts := fourSubVertsOf strictTriangle
  subVerts_nondeg := fourSubVertsOf_nondeg strictTriangle
  subVerts_mem_domain := fourSubVertsOf_mem_domain strictTriangle
  zSub n j :=
    let q := fourSubVertsOf strictTriangle n j
    1 + xCoord q + 2 * yCoord q
  zSub_consistent := fun _ _ _ _ h => by dsimp only; rw [h]
  zSub_base_consistent := fun _ _ _ h => by dsimp only; rw [h]
  alpha7 := fun _ => 1 / 3
  abs_alpha7_lt_one := fun _ => by norm_num
  cover_domain := fourSubVertsOf_cover strictTriangle

/-- `strictFourSubtriangleIFS` satisfies `ValidTriangulation`. -/
theorem strictFourSubtriangleIFS_valid : strictFourSubtriangleIFS.ValidTriangulation :=
  ⟨fun n m p hn hm => fourSubVertsOf_valid_geom strictTriangle n m p hn hm,
   fun _ _ _ _ _ _ => rfl⟩

/-- The affine function $f_0(x, y) = 1 + x + 2y$ inhabits `InterpSpace strictFourSubtriangleIFS`. -/
theorem strictFourSubtriangleIFS_nonempty_interpSpace :
    Nonempty (InterpSpace strictFourSubtriangleIFS) := by
  refine ⟨⟨⟨fun p => 1 + xCoord p.1 + 2 * yCoord p.1,
    (continuous_const.add (continuous_xCoord.comp continuous_subtype_val)).add
      (continuous_const.mul (continuous_yCoord.comp continuous_subtype_val))⟩, ?_⟩⟩
  intro n j
  rfl

/-- Every base affine map $L_n$ of `strictFourSubtriangleIFS` is a strict $\ell_1$ contraction:
$\max(|\alpha_{n1}| + |\alpha_{n3}|, |\alpha_{n2}| +
  |\alpha_{n4}|) < 1$ for all $n \in \mathrm{Fin}\ 4$. -/
theorem strictFourSubtriangleIFS_strict_contraction :
    ∀ n : Fin 4,
      max (|strictFourSubtriangleIFS.alpha1 n| + |strictFourSubtriangleIFS.alpha3 n|)
        (|strictFourSubtriangleIFS.alpha2 n| + |strictFourSubtriangleIFS.alpha4 n|) < 1 := by
  intro n
  fin_cases n <;>
    simp [strictFourSubtriangleIFS, TriangulationIFSData.alpha1_def,
      TriangulationIFSData.alpha2_def, TriangulationIFSData.alpha3_def,
      TriangulationIFSData.alpha4_def, TriangulationIFSData.baseDet_def,
      strictTriangle, fourSubVertsOf, twiceSignedArea_def,
      xCoord_add_pt, yCoord_add_pt, xCoord_smul_pt, yCoord_smul_pt,
      xCoord_mkPoint2, yCoord_mkPoint2] <;>
    norm_num

/-- Instantiation of Theorem 2.1 (`TriangulationIFSData.graph_eq_attractor`) on
`strictFourSubtriangleIFS`: the graph of the unique fixed-point BFIF coincides with the unique
nonempty compact IFS attractor $G$. -/
theorem strictFourSubtriangleIFS_attractor_eq_graph :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (G : TopologicalSpace.NonemptyCompacts (WeightedR3 θ)),
      Dynamics.IsHyperbolicIFS (strictFourSubtriangleIFS.weightedIfsMap θ) ∧
      (G : Set (WeightedR3 θ)) =
        ⋃ n, strictFourSubtriangleIFS.weightedIfsMap θ n ''
          (G : Set (WeightedR3 θ)) ∧
      (∀ G' : TopologicalSpace.NonemptyCompacts (WeightedR3 θ),
        (G' : Set (WeightedR3 θ)) =
          ⋃ n, strictFourSubtriangleIFS.weightedIfsMap θ n ''
            (G' : Set (WeightedR3 θ)) → G' = G) ∧
      strictFourSubtriangleIFS.bfifGraphCompacts strictFourSubtriangleIFS_valid θ = G :=
  strictFourSubtriangleIFS.graph_eq_attractor
    strictFourSubtriangleIFS_valid
    strictFourSubtriangleIFS_strict_contraction

end CanonicalInstance

section ErrataCounterexamples

/-- **Proposition 2.1 Counterexample** (`main.tex`, Section 2.2,
Proposition 2.1, lines 184–227):
On `canonicalFourSubtriangleIFS` ($D = \mathrm{conv}\{(0, 0), (2, 0), (0, 2)\}$, $\alpha_{n7} =
1/3$), which satisfies `ValidTriangulation` and $|\alpha_{n7}| < 1$, no $\theta > 0$ makes the
weighted-$\ell_1$ IFS `canonicalFourSubtriangleIFS.weightedIfsMap θ` hyperbolic on `WeightedR3 θ`:
the branch $w_1$ maps $(0, 0, 0)$ to $((1, 1), F_1(0, 0, 0))$ and $(0, 2, 0)$ to
$((2, 0), F_1(0, 2, 0))$, so $\sigma(w_1(p), w_1(q)) \ge |1 - 2| + |1 - 0| = 2 = \sigma(p, q)$. -/
theorem prop2_1_weightedR3_counterexample :
    ¬ ∃ (θ : ℝ) (_ : Fact (0 < θ)),
      Dynamics.IsHyperbolicIFS (canonicalFourSubtriangleIFS.weightedIfsMap θ) := by
  rintro ⟨θ, hθ, r, hr⟩
  have hθ_pos : 0 < θ := Fact.out
  let n₁ : canonicalFourSubtriangleIFS.ι := (1 : Fin 4)
  have hcont : ContractingWith r (canonicalFourSubtriangleIFS.weightedIfsMap θ n₁) :=
    hr.contractingWith n₁
  have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hcont.1
  let p : WeightedR3 θ := WeightedR3.ofCoords (mkPoint2 0 0) 0
  let q : WeightedR3 θ := WeightedR3.ofCoords (mkPoint2 0 2) 0
  have hpq : dist p q = 2 := by
    rw [WeightedR3.dist_eq]
    simp [p, q, xCoord_mkPoint2, yCoord_mkPoint2]
  have hL1p : canonicalFourSubtriangleIFS.baseAffineMap n₁ (mkPoint2 0 0) =
      mkPoint2 1 1 := by
    have h := canonicalFourSubtriangleIFS.baseAffineMap_apply_vertex n₁ 0
    simpa [n₁, canonicalFourSubtriangleIFS, scaledBaseTriangle, Triangle2.vertex_def,
      fourSubVerts] using h
  have hL1q : canonicalFourSubtriangleIFS.baseAffineMap n₁ (mkPoint2 0 2) =
      mkPoint2 2 0 := by
    have h := canonicalFourSubtriangleIFS.baseAffineMap_apply_vertex n₁ 2
    simpa [n₁, canonicalFourSubtriangleIFS, scaledBaseTriangle, Triangle2.vertex_def,
      fourSubVerts] using h
  have hdist_ge : (2 : ℝ) ≤
      dist (canonicalFourSubtriangleIFS.weightedIfsMap θ n₁ p)
        (canonicalFourSubtriangleIFS.weightedIfsMap θ n₁ q) := by
    rw [WeightedR3.dist_eq,
      canonicalFourSubtriangleIFS.point_weightedIfsMap θ n₁ p,
      canonicalFourSubtriangleIFS.point_weightedIfsMap θ n₁ q]
    have hp_pt : p.point = mkPoint2 0 0 := WeightedR3.point_ofCoords _ _
    have hq_pt : q.point = mkPoint2 0 2 := WeightedR3.point_ofCoords _ _
    rw [hp_pt, hq_pt, hL1p, hL1q, xCoord_mkPoint2, xCoord_mkPoint2,
      yCoord_mkPoint2, yCoord_mkPoint2]
    have hnonneg : 0 ≤ θ * |((canonicalFourSubtriangleIFS.weightedIfsMap θ n₁ p).height -
        (canonicalFourSubtriangleIFS.weightedIfsMap θ n₁ q).height)| :=
      mul_nonneg hθ_pos.le (abs_nonneg _)
    norm_num at hnonneg ⊢
    linarith
  have hdist_le := hcont.dist_le_mul p q
  rw [hpq] at hdist_le
  linarith

/-- **Erratum 1 Counterexample** (`main.tex`, Section 2.2, Proof of
Theorem 2.1, lines 243–276):
On the valid 4-subtriangle triangulation of $D = \mathrm{conv}\{(0,0),(2,0),(0,2)\}$ with zero
interpolation data $z_{nj} = 0$, taking $\alpha_{0,7} = 1/2$ on $D_0 = \mathrm{conv}\{(0,0),(1,0),
(0,1)\}$ and $\alpha_{3,7} = -1/2$ on $D_3 = \mathrm{conv}\{(1,1),(1,0),(0,1)\}$ satisfies all
explicit hypotheses of Theorem 2.1 (`-1 < α_{n7} < 1` and hyperbolic IFS), yet for
$f \in \mathbb{F}$ given by $f(x, y) = x(x - 1)(x - 2)$, the two branches of $(Tf)(1/4, 3/4)$ on
the shared edge $D_0 \cap D_3$ evaluate to $3/16 \neq -3/16$. -/
@[expose] noncomputable def erratum1IFS : TriangulationIFSData where
  base := canonicalFourSubtriangleIFS.base
  zBase := fun _ => 0
  ι := Fin 4
  subVerts := canonicalFourSubtriangleIFS.subVerts
  subVerts_nondeg := canonicalFourSubtriangleIFS.subVerts_nondeg
  subVerts_mem_domain := canonicalFourSubtriangleIFS.subVerts_mem_domain
  zSub := fun _ _ => 0
  zSub_consistent := fun _ _ _ _ _ => rfl
  zSub_base_consistent := fun _ _ _ _ => rfl
  alpha7 := ![1 / 2, 0, 0, -1 / 2]
  abs_alpha7_lt_one := fun n => by fin_cases n <;> norm_num
  cover_domain := canonicalFourSubtriangleIFS.cover_domain

theorem erratum1_shared_edge_mismatch :
    ∃ (f : InterpSpace erratum1IFS) (p : erratum1IFS.base.domain),
      p.1 ∈ erratum1IFS.subDomain (0 : Fin 4) ∧
      p.1 ∈ erratum1IFS.subDomain (3 : Fin 4) ∧
      erratum1IFS.rbBranch (0 : Fin 4) f p ≠ erratum1IFS.rbBranch (3 : Fin 4) f p := by
  have hx_sub : Continuous fun q : erratum1IFS.base.domain => xCoord q.1 :=
    continuous_xCoord.comp continuous_subtype_val
  let f : InterpSpace erratum1IFS :=
    ⟨⟨fun q => xCoord q.1 * (xCoord q.1 - 1) * (xCoord q.1 - 2),
      (hx_sub.mul (hx_sub.sub continuous_const)).mul (hx_sub.sub continuous_const)⟩, by
      intro n j
      change xCoord (erratum1IFS.subVerts n j) * (xCoord (erratum1IFS.subVerts n j) - 1) *
          (xCoord (erratum1IFS.subVerts n j) - 2) =
        erratum1IFS.zSub n j
      fin_cases n <;> fin_cases j <;>
        simp [erratum1IFS, canonicalFourSubtriangleIFS, fourSubVerts]⟩
  let p : Point2 := mkPoint2 (1 / 4) (3 / 4)
  have hp0 : p ∈ erratum1IFS.subDomain (0 : Fin 4) := by
    have hp_eq : ((1 : ℝ) / 4) • fourSubVerts 2 0 1 +
        ((3 : ℝ) / 4) • fourSubVerts 2 0 2 = p := by
      apply point2_ext <;>
        simp [p, fourSubVerts, xCoord_mkPoint2, yCoord_mkPoint2]
    change p ∈ convexHull ℝ (Set.range (fourSubVerts 2 0))
    rw [← hp_eq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self 1))
      (subset_convexHull ℝ _ (Set.mem_range_self 2)) (by norm_num) (by norm_num) (by norm_num)
  have hp3 : p ∈ erratum1IFS.subDomain (3 : Fin 4) := by
    have hp_eq : ((1 : ℝ) / 4) • fourSubVerts 2 3 1 +
        ((3 : ℝ) / 4) • fourSubVerts 2 3 2 = p := by
      apply point2_ext <;>
        simp [p, fourSubVerts, xCoord_mkPoint2, yCoord_mkPoint2]
    change p ∈ convexHull ℝ (Set.range (fourSubVerts 2 3))
    rw [← hp_eq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self 1))
      (subset_convexHull ℝ _ (Set.mem_range_self 2)) (by norm_num) (by norm_num) (by norm_num)
  have hp_dom : p ∈ erratum1IFS.base.domain :=
    erratum1IFS.subDomain_subset_domain (0 : Fin 4) hp0
  let u : Point2 := mkPoint2 (1 / 2) (3 / 2)
  have hL0 : erratum1IFS.baseAffineMap (0 : Fin 4) u = p := by
    apply point2_ext
    · rw [erratum1IFS.xCoord_baseAffineMap (0 : Fin 4)]
      simp [erratum1IFS, canonicalFourSubtriangleIFS,
        TriangulationIFSData.alpha1_def, TriangulationIFSData.alpha2_def,
        TriangulationIFSData.beta1_def, TriangulationIFSData.baseDet_def,
        scaledBaseTriangle, fourSubVerts,
        twiceSignedArea_def, u, p, xCoord_mkPoint2, yCoord_mkPoint2]
      norm_num
    · rw [erratum1IFS.yCoord_baseAffineMap (0 : Fin 4)]
      simp [erratum1IFS, canonicalFourSubtriangleIFS,
        TriangulationIFSData.alpha3_def, TriangulationIFSData.alpha4_def,
        TriangulationIFSData.beta2_def, TriangulationIFSData.baseDet_def,
        scaledBaseTriangle, fourSubVerts,
        twiceSignedArea_def, u, p, xCoord_mkPoint2, yCoord_mkPoint2]
      norm_num
  have hL3 : erratum1IFS.baseAffineMap (3 : Fin 4) u = p := by
    apply point2_ext
    · rw [erratum1IFS.xCoord_baseAffineMap (3 : Fin 4)]
      simp [erratum1IFS, canonicalFourSubtriangleIFS,
        TriangulationIFSData.alpha1_def, TriangulationIFSData.alpha2_def,
        TriangulationIFSData.beta1_def, TriangulationIFSData.baseDet_def,
        scaledBaseTriangle, fourSubVerts,
        twiceSignedArea_def, u, p, xCoord_mkPoint2, yCoord_mkPoint2]
      norm_num
    · rw [erratum1IFS.yCoord_baseAffineMap (3 : Fin 4)]
      simp [erratum1IFS, canonicalFourSubtriangleIFS,
        TriangulationIFSData.alpha3_def, TriangulationIFSData.alpha4_def,
        TriangulationIFSData.beta2_def, TriangulationIFSData.baseDet_def,
        scaledBaseTriangle, fourSubVerts,
        twiceSignedArea_def, u, p, xCoord_mkPoint2, yCoord_mkPoint2]
      norm_num
  have hinv0 : erratum1IFS.baseAffineInv (0 : Fin 4) p = u := by
    rw [← hL0, erratum1IFS.baseAffineInv_apply_baseAffineMap (0 : Fin 4)]
  have hinv3 : erratum1IFS.baseAffineInv (3 : Fin 4) p = u := by
    rw [← hL3, erratum1IFS.baseAffineInv_apply_baseAffineMap (3 : Fin 4)]
  have hQ0 : erratum1IFS.planarPart (0 : Fin 4) u = 0 := by
    simp [TriangulationIFSData.planarPart_def, TriangulationIFSData.alpha5_def,
      TriangulationIFSData.alpha6_def, TriangulationIFSData.beta3_def, erratum1IFS]
  have hQ3 : erratum1IFS.planarPart (3 : Fin 4) u = 0 := by
    simp [TriangulationIFSData.planarPart_def, TriangulationIFSData.alpha5_def,
      TriangulationIFSData.alpha6_def, TriangulationIFSData.beta3_def, erratum1IFS]
  have hu_dom : u ∈ erratum1IFS.base.domain :=
    hinv0 ▸ erratum1IFS.baseAffineInv_mapsTo_baseDomain (0 : Fin 4) hp0
  have hsub0 : (⟨erratum1IFS.baseAffineInv (0 : Fin 4) p,
      erratum1IFS.baseAffineInv_mapsTo_baseDomain (0 : Fin 4) hp0⟩ :
      erratum1IFS.base.domain) = ⟨u, hu_dom⟩ := Subtype.ext hinv0
  have hsub3 : (⟨erratum1IFS.baseAffineInv (3 : Fin 4) p,
      erratum1IFS.baseAffineInv_mapsTo_baseDomain (3 : Fin 4) hp3⟩ :
      erratum1IFS.base.domain) = ⟨u, hu_dom⟩ := Subtype.ext hinv3
  refine ⟨f, ⟨p, hp_dom⟩, hp0, hp3, ?_⟩
  rw [erratum1IFS.rbBranch_eq_of_mem (0 : Fin 4) f ⟨p, hp_dom⟩ hp0,
    erratum1IFS.rbBranch_eq_of_mem (3 : Fin 4) f ⟨p, hp_dom⟩ hp3,
    TriangulationIFSData.verticalMap_def erratum1IFS (0 : Fin 4),
    TriangulationIFSData.verticalMap_def erratum1IFS (3 : Fin 4)]
  dsimp only
  rw [hsub0, hsub3, hinv0, hinv3, hQ0, hQ3, zero_add, zero_add]
  change (1 / 2 : ℝ) * (xCoord u * (xCoord u - 1) * (xCoord u - 2)) ≠
    (-1 / 2 : ℝ) * (xCoord u * (xCoord u - 1) * (xCoord u - 2))
  simp only [u, xCoord_mkPoint2]
  norm_num

/-- **Erratum 1 Strict-Contraction Counterexample** (`main.tex`,
Section 2.2, Proof of Theorem 2.1, lines 243–276):
Variant of `erratum1IFS` on the acute triangle `strictTriangle` (`fourSubVertsOf strictTriangle`)
with zero interpolation data $z_{nj} = 0$ and $\alpha_{0,7} = 1/2 \neq -1/2 = \alpha_{3,7}$. Unlike
`erratum1IFS`, this instance satisfies BOTH the strict horizontal $\ell_1$-contraction condition
(`erratum1Strict_hbase`) AND `WeightedR3`-hyperbolicity (`erratum1Strict_hyperbolic`), yet still
exhibits a shared-edge Read–Bajraktarević branch mismatch (`erratum1Strict_shared_edge_mismatch`).
-/
@[expose] noncomputable def erratum1StrictIFS : TriangulationIFSData where
  base := strictTriangle
  zBase := fun _ => 0
  ι := Fin 4
  subVerts := fourSubVertsOf strictTriangle
  subVerts_nondeg := fourSubVertsOf_nondeg strictTriangle
  subVerts_mem_domain := fourSubVertsOf_mem_domain strictTriangle
  zSub := fun _ _ => 0
  zSub_consistent := fun _ _ _ _ _ => rfl
  zSub_base_consistent := fun _ _ _ _ => rfl
  alpha7 := ![1 / 2, 0, 0, -1 / 2]
  abs_alpha7_lt_one := fun n => by fin_cases n <;> norm_num
  cover_domain := fourSubVertsOf_cover strictTriangle

/-- `erratum1StrictIFS` satisfies the strict horizontal $\ell_1$-contraction condition `hbase`. -/
theorem erratum1Strict_hbase :
    ∀ n : Fin 4,
      max (|erratum1StrictIFS.alpha1 n| + |erratum1StrictIFS.alpha3 n|)
        (|erratum1StrictIFS.alpha2 n| + |erratum1StrictIFS.alpha4 n|) < 1 := by
  intro n
  have h1 : erratum1StrictIFS.alpha1 n = strictFourSubtriangleIFS.alpha1 n := by
    simp [TriangulationIFSData.alpha1_def, TriangulationIFSData.baseDet_def,
      erratum1StrictIFS, strictFourSubtriangleIFS]
  have h2 : erratum1StrictIFS.alpha2 n = strictFourSubtriangleIFS.alpha2 n := by
    simp [TriangulationIFSData.alpha2_def, TriangulationIFSData.baseDet_def,
      erratum1StrictIFS, strictFourSubtriangleIFS]
  have h3 : erratum1StrictIFS.alpha3 n = strictFourSubtriangleIFS.alpha3 n := by
    simp [TriangulationIFSData.alpha3_def, TriangulationIFSData.baseDet_def,
      erratum1StrictIFS, strictFourSubtriangleIFS]
  have h4 : erratum1StrictIFS.alpha4 n = strictFourSubtriangleIFS.alpha4 n := by
    simp [TriangulationIFSData.alpha4_def, TriangulationIFSData.baseDet_def,
      erratum1StrictIFS, strictFourSubtriangleIFS]
  rw [h1, h2, h3, h4]
  exact strictFourSubtriangleIFS_strict_contraction n

/-- `erratum1StrictIFS` is hyperbolic on `WeightedR3 θ` for a suitable $\theta > 0$ (Proposition
2.1). -/
theorem erratum1Strict_hyperbolic :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)),
      Dynamics.IsHyperbolicIFS (erratum1StrictIFS.weightedIfsMap θ) := by
  obtain ⟨θ, hθ, _, _, hc_ifs, _⟩ :=
    exists_hyperbolic_metric_and_attractor erratum1StrictIFS erratum1Strict_hbase
  exact ⟨θ, hθ, hc_ifs.isHyperbolicIFS⟩

/-- Even under full `WeightedR3`-hyperbolicity (`erratum1Strict_hyperbolic`), unequal vertical
scaling factors $\alpha_{0,7} = 1/2 \neq -1/2 = \alpha_{3,7}$ across the shared edge
$D_0 \cap D_3$ cause the two branches of $(Tf)(p)$ to disagree at the shared-edge interior point
$p = \frac{1}{4} m_{12} + \frac{3}{4} m_{13}$. -/
theorem erratum1Strict_shared_edge_mismatch :
    ∃ (f : InterpSpace erratum1StrictIFS) (p : erratum1StrictIFS.base.domain),
      p.1 ∈ erratum1StrictIFS.subDomain (0 : Fin 4) ∧
      p.1 ∈ erratum1StrictIFS.subDomain (3 : Fin 4) ∧
      erratum1StrictIFS.rbBranch (0 : Fin 4) f p ≠
        erratum1StrictIFS.rbBranch (3 : Fin 4) f p := by
  let b1 : Point2 → ℝ := baryCoord strictTriangle 1
  have hb1_cont : Continuous b1 := by
    convert (strictTriangle.affineBasis.coord 1).continuous_of_finiteDimensional using 1
    ext q
    exact baryCoord_eq_simplex_coord strictTriangle 1 q
  have hb1_sub : Continuous fun q : erratum1StrictIFS.base.domain => b1 q.1 :=
    hb1_cont.comp continuous_subtype_val
  have hb1_v0 : b1 strictTriangle.v₁ = 0 := by
    simpa [b1, Triangle2.vertex_zero] using baryCoord_apply_vertex strictTriangle 1 0
  have hb1_v1 : b1 strictTriangle.v₂ = 1 := by
    simpa [b1, Triangle2.vertex_one] using baryCoord_apply_vertex strictTriangle 1 1
  have hb1_v2 : b1 strictTriangle.v₃ = 0 := by
    simpa [b1, Triangle2.vertex_two] using baryCoord_apply_vertex strictTriangle 1 2
  have hb1_m12 : b1 (((1 : ℝ) / 2) • (strictTriangle.v₁ + strictTriangle.v₂)) = 1 / 2 := by
    dsimp only [b1]
    rw [smul_add, baryCoord_combo strictTriangle 1 (by norm_num)]
    change (1 / 2 : ℝ) * b1 strictTriangle.v₁ + (1 / 2 : ℝ) * b1 strictTriangle.v₂ = 1 / 2
    rw [hb1_v0, hb1_v1]; norm_num
  have hb1_m13 : b1 (((1 : ℝ) / 2) • (strictTriangle.v₁ + strictTriangle.v₃)) = 0 := by
    dsimp only [b1]
    rw [smul_add, baryCoord_combo strictTriangle 1 (by norm_num)]
    change (1 / 2 : ℝ) * b1 strictTriangle.v₁ + (1 / 2 : ℝ) * b1 strictTriangle.v₃ = 0
    rw [hb1_v0, hb1_v2]; norm_num
  have hb1_m23 : b1 (((1 : ℝ) / 2) • (strictTriangle.v₂ + strictTriangle.v₃)) = 1 / 2 := by
    dsimp only [b1]
    rw [smul_add, baryCoord_combo strictTriangle 1 (by norm_num)]
    change (1 / 2 : ℝ) * b1 strictTriangle.v₂ + (1 / 2 : ℝ) * b1 strictTriangle.v₃ = 1 / 2
    rw [hb1_v1, hb1_v2]; norm_num
  let f : InterpSpace erratum1StrictIFS :=
    ⟨⟨fun q => b1 q.1 * (b1 q.1 - 1 / 2) * (b1 q.1 - 1),
      (hb1_sub.mul (hb1_sub.sub continuous_const)).mul (hb1_sub.sub continuous_const)⟩, by
      intro n j
      change b1 (erratum1StrictIFS.subVerts n j) *
          (b1 (erratum1StrictIFS.subVerts n j) - 1 / 2) *
          (b1 (erratum1StrictIFS.subVerts n j) - 1) =
        erratum1StrictIFS.zSub n j
      fin_cases n <;> fin_cases j <;>
        simp only [erratum1StrictIFS, fourSubVertsOf, hb1_v0, hb1_v1, hb1_v2,
          hb1_m12, hb1_m13, hb1_m23] <;>
        norm_num⟩
  let p : Point2 :=
    ((1 : ℝ) / 4) • fourSubVertsOf strictTriangle 0 1 +
      ((3 : ℝ) / 4) • fourSubVertsOf strictTriangle 0 2
  have hp0 : p ∈ erratum1StrictIFS.subDomain (0 : Fin 4) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self 1))
      (subset_convexHull ℝ _ (Set.mem_range_self 2)) (by norm_num) (by norm_num) (by norm_num)
  have hp3 : p ∈ erratum1StrictIFS.subDomain (3 : Fin 4) := by
    change ((1 : ℝ) / 4) • fourSubVertsOf strictTriangle 3 1 +
        ((3 : ℝ) / 4) • fourSubVertsOf strictTriangle 3 2 ∈
      convexHull ℝ (Set.range (fourSubVertsOf strictTriangle 3))
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self 1))
      (subset_convexHull ℝ _ (Set.mem_range_self 2)) (by norm_num) (by norm_num) (by norm_num)
  have hp_dom : p ∈ erratum1StrictIFS.base.domain :=
    erratum1StrictIFS.subDomain_subset_domain (0 : Fin 4) hp0
  let u : Point2 := ((1 : ℝ) / 4) • strictTriangle.v₂ + ((3 : ℝ) / 4) • strictTriangle.v₃
  have haff_combo : ∀ (A : Point2 →ᵃ[ℝ] Point2) (a b : Point2),
      A (((1 : ℝ) / 4) • a + ((3 : ℝ) / 4) • b) = ((1 : ℝ) / 4) • A a + ((3 : ℝ) / 4) • A b := by
    intro A a b
    have hrew : ((1 : ℝ) / 4) • a + ((3 : ℝ) / 4) • b = ((1 : ℝ) / 4) • (a -ᵥ b) +ᵥ b := by
      rw [vsub_eq_sub, vadd_eq_add]; module
    rw [hrew, A.map_vadd, map_smul, A.linear_apply_vsub, vsub_eq_sub, vadd_eq_add]
    module
  have hL0 : erratum1StrictIFS.baseAffineMap (0 : Fin 4) u = p := by
    dsimp only [u, p]
    rw [haff_combo]
    have h1 := erratum1StrictIFS.baseAffineMap_apply_vertex (0 : Fin 4) 1
    have h2 := erratum1StrictIFS.baseAffineMap_apply_vertex (0 : Fin 4) 2
    simpa [erratum1StrictIFS, Triangle2.vertex_one, Triangle2.vertex_two] using
      congrArg₂ (fun x y => ((1 : ℝ) / 4) • x + ((3 : ℝ) / 4) • y) h1 h2
  have hL3 : erratum1StrictIFS.baseAffineMap (3 : Fin 4) u = p := by
    dsimp only [u, p]
    rw [haff_combo]
    have h1 := erratum1StrictIFS.baseAffineMap_apply_vertex (3 : Fin 4) 1
    have h2 := erratum1StrictIFS.baseAffineMap_apply_vertex (3 : Fin 4) 2
    simpa [erratum1StrictIFS, Triangle2.vertex_one, Triangle2.vertex_two, fourSubVertsOf] using
      congrArg₂ (fun x y => ((1 : ℝ) / 4) • x + ((3 : ℝ) / 4) • y) h1 h2
  have hinv0 : erratum1StrictIFS.baseAffineInv (0 : Fin 4) p = u := by
    rw [← hL0, erratum1StrictIFS.baseAffineInv_apply_baseAffineMap (0 : Fin 4)]
  have hinv3 : erratum1StrictIFS.baseAffineInv (3 : Fin 4) p = u := by
    rw [← hL3, erratum1StrictIFS.baseAffineInv_apply_baseAffineMap (3 : Fin 4)]
  have hQ0 : erratum1StrictIFS.planarPart (0 : Fin 4) u = 0 := by
    simp [TriangulationIFSData.planarPart_def, TriangulationIFSData.alpha5_def,
      TriangulationIFSData.alpha6_def, TriangulationIFSData.beta3_def, erratum1StrictIFS]
  have hQ3 : erratum1StrictIFS.planarPart (3 : Fin 4) u = 0 := by
    simp [TriangulationIFSData.planarPart_def, TriangulationIFSData.alpha5_def,
      TriangulationIFSData.alpha6_def, TriangulationIFSData.beta3_def, erratum1StrictIFS]
  have hu_dom : u ∈ erratum1StrictIFS.base.domain :=
    hinv0 ▸ erratum1StrictIFS.baseAffineInv_mapsTo_baseDomain (0 : Fin 4) hp0
  have hsub0 : (⟨erratum1StrictIFS.baseAffineInv (0 : Fin 4) p,
      erratum1StrictIFS.baseAffineInv_mapsTo_baseDomain (0 : Fin 4) hp0⟩ :
      erratum1StrictIFS.base.domain) = ⟨u, hu_dom⟩ := Subtype.ext hinv0
  have hsub3 : (⟨erratum1StrictIFS.baseAffineInv (3 : Fin 4) p,
      erratum1StrictIFS.baseAffineInv_mapsTo_baseDomain (3 : Fin 4) hp3⟩ :
      erratum1StrictIFS.base.domain) = ⟨u, hu_dom⟩ := Subtype.ext hinv3
  have hb1_u : b1 u = 1 / 4 := by
    dsimp only [b1, u]
    rw [baryCoord_combo strictTriangle 1 (by norm_num)]
    change (1 / 4 : ℝ) * b1 strictTriangle.v₂ + (3 / 4 : ℝ) * b1 strictTriangle.v₃ = 1 / 4
    rw [hb1_v1, hb1_v2]; norm_num
  refine ⟨f, ⟨p, hp_dom⟩, hp0, hp3, ?_⟩
  rw [erratum1StrictIFS.rbBranch_eq_of_mem (0 : Fin 4) f ⟨p, hp_dom⟩ hp0,
    erratum1StrictIFS.rbBranch_eq_of_mem (3 : Fin 4) f ⟨p, hp_dom⟩ hp3,
    TriangulationIFSData.verticalMap_def erratum1StrictIFS (0 : Fin 4),
    TriangulationIFSData.verticalMap_def erratum1StrictIFS (3 : Fin 4)]
  dsimp only
  rw [hsub0, hsub3, hinv0, hinv3, hQ0, hQ3, zero_add, zero_add]
  change (1 / 2 : ℝ) * (b1 u * (b1 u - 1 / 2) * (b1 u - 1)) ≠
    (-1 / 2 : ℝ) * (b1 u * (b1 u - 1 / 2) * (b1 u - 1))
  rw [hb1_u]
  norm_num

/-- **Erratum 2 Counterexample** (`main.tex`, Section 6, Proof of
Lemma 6.1, lines 471 & 479):
On the scaled 4-subtriangle triangulation of $D_\varepsilon = \mathrm{conv}\{(0,0),(\varepsilon,0),
(0,\varepsilon)\}$ with $\varepsilon = 1/100$, zero vertical scaling $\alpha_{n7} = 0$, and smooth
quadratic data $f(x, y) = x(\varepsilon/2 - x)$, the paper's unnormalized constant
$k'_{\mathrm{paper}} = 12 \max_{n,j}|x_{nj}| \max_{n,j}|y_{nj}| = 12 \varepsilon^2$ gives
$w_f(\delta)\, k'_{\mathrm{paper}} \le 24 \varepsilon^4 = 2.4 \times 10^{-7}$, which is strictly
smaller than $\|f - g\|_\infty \ge |f(\varepsilon/4, 0) - g(\varepsilon/4, 0)| = \varepsilon^2 / 16
= 6.25 \times 10^{-6}$. -/
@[expose] noncomputable def erratum2IFS : TriangulationIFSData where
  base := scaledBaseTriangle (1 / 100) (by norm_num)
  zBase j :=
    let q := (scaledBaseTriangle (1 / 100) (by norm_num)).vertex j
    xCoord q * (1 / 200 - xCoord q)
  ι := Fin 4
  subVerts := fourSubVerts (1 / 100)
  subVerts_nondeg := fourSubVerts_nondeg (by norm_num)
  subVerts_mem_domain := fourSubVerts_mem_domain (by norm_num)
  zSub n j :=
    let q := fourSubVerts (1 / 100) n j
    xCoord q * (1 / 200 - xCoord q)
  zSub_consistent := fun _ _ _ _ h => by dsimp only; rw [h]
  zSub_base_consistent := fun _ _ _ h => by dsimp only; rw [h]
  alpha7 := fun _ => 0
  abs_alpha7_lt_one := fun _ => by norm_num
  cover_domain := fourSubVerts_cover (by norm_num)

theorem erratum2_valid : erratum2IFS.ValidTriangulation :=
  ⟨fun n m p hn hm => fourSubVerts_valid_geom (by norm_num) n m p hn hm,
   fun _ _ _ _ _ _ => rfl⟩

theorem erratum2_lemma6_1_constant_counterexample :
    ∃ f : C(erratum2IFS.base.domain, ℝ),
      (∀ (n : Fin 4) (j : Fin 3),
        f ⟨erratum2IFS.subVerts (n : Fin 4) j, erratum2IFS.subVerts_mem_domain (n : Fin 4) j⟩ =
          erratum2IFS.zSub (n : Fin 4) j) ∧
      let g := erratum2IFS.rbFixedPoint erratum2_valid
      let maxX : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin 4 × Fin 3 =>
        |xCoord (erratum2IFS.subVerts (p.1 : Fin 4) p.2)|
      let maxY : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin 4 × Fin 3 =>
        |yCoord (erratum2IFS.subVerts (p.1 : Fin 4) p.2)|
      let kPaper : ℝ := 12 * maxX * maxY
      ∀ δ : ℝ, 0 ≤ δ →
        f.modulusOfContinuity δ * kPaper < dist f g.toContinuousMap := by
  have hx_sub : Continuous fun q : erratum2IFS.base.domain => xCoord q.1 :=
    continuous_xCoord.comp continuous_subtype_val
  let f : C(erratum2IFS.base.domain, ℝ) :=
    ⟨fun q => xCoord q.1 * (1 / 200 - xCoord q.1),
      hx_sub.mul (continuous_const.sub hx_sub)⟩
  have hf_data : ∀ (n : Fin 4) (j : Fin 3),
      f ⟨erratum2IFS.subVerts (n : Fin 4) j, erratum2IFS.subVerts_mem_domain (n : Fin 4) j⟩ =
        erratum2IFS.zSub (n : Fin 4) j := fun _ _ => rfl
  refine ⟨f, hf_data, ?_⟩
  dsimp only
  let g := erratum2IFS.rbFixedPoint erratum2_valid
  let maxX : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin 4 × Fin 3 =>
    |xCoord (erratum2IFS.subVerts (p.1 : Fin 4) p.2)|
  let maxY : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin 4 × Fin 3 =>
    |yCoord (erratum2IFS.subVerts (p.1 : Fin 4) p.2)|
  let kPaper : ℝ := 12 * maxX * maxY
  have hmaxX : maxX ≤ 1 / 100 := by
    rw [Finset.sup'_le_iff]
    rintro ⟨n, j⟩ _
    fin_cases n <;> fin_cases j <;>
      simp [erratum2IFS, fourSubVerts] <;> norm_num
  have hmaxY : maxY ≤ 1 / 100 := by
    rw [Finset.sup'_le_iff]
    rintro ⟨n, j⟩ _
    fin_cases n <;> fin_cases j <;>
      simp [erratum2IFS, fourSubVerts] <;> norm_num
  have hmaxX_nonneg : 0 ≤ maxX := by
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun p : Fin 4 × Fin 3 => |xCoord (erratum2IFS.subVerts (p.1 : Fin 4) p.2)|)
        (Finset.mem_univ (0, 0)))
  have hmaxY_nonneg : 0 ≤ maxY := by
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun p : Fin 4 × Fin 3 => |yCoord (erratum2IFS.subVerts (p.1 : Fin 4) p.2)|)
        (Finset.mem_univ (0, 0)))
  have hk_le : kPaper ≤ 12 * (1 / 100) * (1 / 100) := by
    dsimp only [kPaper]
    have h1 : 12 * maxX ≤ 12 * (1 / 100) := by linarith
    exact mul_le_mul h1 hmaxY hmaxY_nonneg (by norm_num)
  have hk_nonneg : 0 ≤ kPaper := by
    dsimp only [kPaper]
    exact mul_nonneg (mul_nonneg (by norm_num) hmaxX_nonneg) hmaxY_nonneg
  let p₀ : Point2 := mkPoint2 (1 / 400) 0
  have hp₀_sub0 : p₀ ∈ erratum2IFS.subDomain (0 : Fin 4) := by
    have hp_eq : ((1 : ℝ) / 2) • fourSubVerts (1 / 100) 0 0 +
        ((1 : ℝ) / 2) • fourSubVerts (1 / 100) 0 1 = p₀ := by
      apply point2_ext <;>
        simp [p₀, fourSubVerts, xCoord_mkPoint2, yCoord_mkPoint2]; norm_num
    change p₀ ∈ convexHull ℝ (Set.range (fourSubVerts (1 / 100) 0))
    rw [← hp_eq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self 0))
      (subset_convexHull ℝ _ (Set.mem_range_self 1)) (by norm_num) (by norm_num) (by norm_num)
  have hp₀_dom : p₀ ∈ erratum2IFS.base.domain :=
    erratum2IFS.subDomain_subset_domain (0 : Fin 4) hp₀_sub0
  let p₀Dom : erratum2IFS.base.domain := ⟨p₀, hp₀_dom⟩
  have hg_p₀ : g.toContinuousMap p₀Dom = 0 := by
    have hrel := erratum2IFS.bfif_subPlane_relation erratum2_valid (0 : Fin 4) hp₀_sub0
    have hα0 : erratum2IFS.alpha7 (0 : Fin 4) = 0 := rfl
    rw [hα0, zero_mul, add_zero] at hrel
    rw [hrel]
    simp [erratum2IFS, TriangulationIFSData.subPlane_def, planeThrough_def, fourSubVerts]
    norm_num
  have hdist_ge : (1 : ℝ) / 160000 ≤ dist f g.toContinuousMap := by
    have hpt := ContinuousMap.dist_apply_le_dist (f := f) (g := g.toContinuousMap) p₀Dom
    rw [Real.dist_eq, hg_p₀, sub_zero] at hpt
    have hf_val : |f p₀Dom| = 1 / 160000 := by
      simp [f, p₀Dom, p₀, xCoord_mkPoint2]
      norm_num
    linarith
  intro δ hδ
  have hw_le : f.modulusOfContinuity δ ≤ 2 * (1 / 10000) := by
    refine (f.modulusOfContinuity_le_iff hδ (by norm_num)).mpr fun p q _ => ?_
    rw [Real.dist_eq]
    have hp_ineq := (mem_scaledBaseDomain_iff (by norm_num) p.1).mp p.2
    have hq_ineq := (mem_scaledBaseDomain_iff (by norm_num) q.1).mp q.2
    have hfp : |f p| ≤ 1 / 10000 := by
      dsimp [f]
      rw [abs_le]
      constructor <;> nlinarith [hp_ineq.1, hp_ineq.2.1, hp_ineq.2.2]
    have hfq : |f q| ≤ 1 / 10000 := by
      dsimp [f]
      rw [abs_le]
      constructor <;> nlinarith [hq_ineq.1, hq_ineq.2.1, hq_ineq.2.2]
    calc |f p - f q| ≤ |f p| + |f q| := abs_sub _ _
      _ ≤ 2 * (1 / 10000) := by linarith
  have hprod : f.modulusOfContinuity δ * kPaper ≤
      (2 * (1 / 10000)) * (12 * (1 / 100) * (1 / 100)) :=
    mul_le_mul hw_le hk_le hk_nonneg (by norm_num)
  linarith

/-- Constant-one 4-subtriangle `TriangulationIFSData` on $D = \mathrm{conv}\{(0, 0), (2, 0),
(0, 2)\}$ with $z_j = 1$, $z_{nj} = 1$, and $\alpha_{n7} = 0$, used to demonstrate that the
Section 3 double-integral formula fails when $\det(L_n)$ is used without absolute values. -/
@[expose] noncomputable def constOneFourSubtriangleIFS : TriangulationIFSData where
  base := canonicalFourSubtriangleIFS.base
  zBase := fun _ => 1
  ι := Fin 4
  subVerts := canonicalFourSubtriangleIFS.subVerts
  subVerts_nondeg := canonicalFourSubtriangleIFS.subVerts_nondeg
  subVerts_mem_domain := canonicalFourSubtriangleIFS.subVerts_mem_domain
  zSub := fun _ _ => 1
  zSub_consistent := fun _ _ _ _ _ => rfl
  zSub_base_consistent := fun _ _ _ _ => rfl
  alpha7 := fun _ => 0
  abs_alpha7_lt_one := fun _ => by norm_num
  cover_domain := canonicalFourSubtriangleIFS.cover_domain

/-- `constOneFourSubtriangleIFS` satisfies `ValidTriangulation`. -/
theorem constOneFourSubtriangleIFS_valid : constOneFourSubtriangleIFS.ValidTriangulation :=
  ⟨fun n m p hn hm => fourSubVerts_valid_geom (by norm_num) n m p hn hm,
   fun _ _ _ _ _ _ => rfl⟩

/-- The constant function $f_0 \equiv 1$ inhabits `InterpSpace constOneFourSubtriangleIFS`. -/
theorem constOneFourSubtriangleIFS_nonempty_interpSpace :
    Nonempty (InterpSpace constOneFourSubtriangleIFS) :=
  ⟨⟨ContinuousMap.const _ 1, fun _ _ => rfl⟩⟩

private theorem constOneFourSubtriangleIFS_det_eq (n : Fin 4) :
    (constOneFourSubtriangleIFS.baseLinearMatrix n).det =
      match n with
      | 0 => 1 / 4
      | 1 => 1 / 4
      | 2 => 1 / 4
      | 3 => -1 / 4 := by
  rw [constOneFourSubtriangleIFS.det_baseLinearMatrix n]
  fin_cases n <;>
    simp [constOneFourSubtriangleIFS, canonicalFourSubtriangleIFS,
      TriangulationIFSData.baseDet_def, scaledBaseTriangle, fourSubVerts,
      twiceSignedArea_def, xCoord_mkPoint2, yCoord_mkPoint2] <;>
    norm_num

/-- On the inverted central subtriangle $D_3$, the linear part of $L_3$ has negative determinant
$\det(L_3) = -1/4$. -/
theorem constOneFourSubtriangleIFS_det_three :
    (constOneFourSubtriangleIFS.baseLinearMatrix (3 : Fin 4)).det = -1 / 4 :=
  constOneFourSubtriangleIFS_det_eq 3

/-- **Section 3 Signed-Determinant Counterexample** (`main.tex`,
Section 3, lines 348 & 359):
On `constOneFourSubtriangleIFS`, where the unique fixed-point BFIF is identically $1$ on $D$ and
$\det(L_3) = -1/4 < 0$, replacing $|\det(L_n)|$ by the signed determinant $\det(L_n)$ yields
$M > 0$, $A_{\mathrm{signed}} = 0$, and $B_{\mathrm{signed}} = M / 2$, so both $M =
B_{\mathrm{signed}} + A_{\mathrm{signed}} M$ and
$M = B_{\mathrm{signed}} / (1 - A_{\mathrm{signed}})$ fail. -/
theorem erratum3_section3_signed_det_counterexample :
    let M : ℝ := ∫ p in constOneFourSubtriangleIFS.base.domain,
      constOneFourSubtriangleIFS.bfifExt constOneFourSubtriangleIFS_valid p
    let A_signed : ℝ := ∑ n : Fin 4,
      constOneFourSubtriangleIFS.alpha7 n *
        (constOneFourSubtriangleIFS.baseLinearMatrix n).det
    let B_signed : ℝ := ∑ n : Fin 4,
      (constOneFourSubtriangleIFS.baseLinearMatrix n).det *
        ∫ u in constOneFourSubtriangleIFS.base.domain,
          constOneFourSubtriangleIFS.planarPart n u
    0 < M ∧ B_signed = (1 / 2) * M ∧
      M ≠ B_signed + A_signed * M ∧ M ≠ B_signed / (1 - A_signed) := by
  dsimp only
  let hvalid := constOneFourSubtriangleIFS_valid
  let fOne : InterpSpace constOneFourSubtriangleIFS :=
    ⟨ContinuousMap.const _ 1, fun _ _ => rfl⟩
  have hfix_one : constOneFourSubtriangleIFS.rbOperator hvalid fOne = fOne := by
    ext p
    rw [TriangulationIFSData.rbOperator_apply]
    have hp : p.1 ∈ ⋃ n, constOneFourSubtriangleIFS.subDomain n :=
      constOneFourSubtriangleIFS.cover_domain ▸ p.2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
    rw [constOneFourSubtriangleIFS.rbFun_eq_of_mem hvalid fOne n p hn,
      TriangulationIFSData.verticalMap_def constOneFourSubtriangleIFS n]
    have hα : constOneFourSubtriangleIFS.alpha7 n = 0 := rfl
    rw [hα, zero_mul, add_zero,
      constOneFourSubtriangleIFS.planarPart_eq_subPlane_sub_basePlane n,
      constOneFourSubtriangleIFS.baseAffineMap_apply_baseAffineInv n, hα, zero_mul, sub_zero,
      constOneFourSubtriangleIFS.subPlane_eq_bary_sum n]
    have hz : ∀ j : Fin 3, constOneFourSubtriangleIFS.zSub n j = 1 := fun _ => rfl
    rw [hz 0, hz 1, hz 2, mul_one, mul_one, mul_one,
      baryCoord_sum_one (constOneFourSubtriangleIFS.subTriangle n) p.1]
    rfl
  have hrb_eq : fOne = constOneFourSubtriangleIFS.rbFixedPoint hvalid :=
    constOneFourSubtriangleIFS.rbFixedPoint_unique hvalid hfix_one
  have hbfif_one : ∀ p ∈ constOneFourSubtriangleIFS.base.domain,
      constOneFourSubtriangleIFS.bfifExt hvalid p = 1 := by
    intro p hp
    rw [constOneFourSubtriangleIFS.bfifExt_eq_of_mem hvalid hp, ← hrb_eq]
    rfl
  let M : ℝ := ∫ p in constOneFourSubtriangleIFS.base.domain,
    constOneFourSubtriangleIFS.bfifExt hvalid p
  let A_signed : ℝ := ∑ n : Fin 4,
    constOneFourSubtriangleIFS.alpha7 n *
      (constOneFourSubtriangleIFS.baseLinearMatrix n).det
  let B_signed : ℝ := ∑ n : Fin 4,
    (constOneFourSubtriangleIFS.baseLinearMatrix n).det *
      ∫ u in constOneFourSubtriangleIFS.base.domain,
        constOneFourSubtriangleIFS.planarPart n u
  have hM_eq_vol : M = (MeasureTheory.volume constOneFourSubtriangleIFS.base.domain).toReal := by
    dsimp only [M]
    rw [MeasureTheory.setIntegral_congr_fun
        constOneFourSubtriangleIFS.isCompact_baseDomain.measurableSet hbfif_one,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hplanar_one : ∀ (n : Fin 4) (u : Point2),
      constOneFourSubtriangleIFS.planarPart n u = 1 := by
    intro n u
    rw [constOneFourSubtriangleIFS.planarPart_eq_subPlane_sub_basePlane n]
    have hα : constOneFourSubtriangleIFS.alpha7 n = 0 := rfl
    rw [hα, zero_mul, sub_zero, constOneFourSubtriangleIFS.subPlane_eq_bary_sum n]
    have hz : ∀ j : Fin 3, constOneFourSubtriangleIFS.zSub n j = 1 := fun _ => rfl
    rw [hz 0, hz 1, hz 2, mul_one, mul_one, mul_one,
      baryCoord_sum_one (constOneFourSubtriangleIFS.subTriangle n) _]
  have hint_planar : ∀ n : Fin 4,
      (∫ u in constOneFourSubtriangleIFS.base.domain,
        constOneFourSubtriangleIFS.planarPart n u) = M := by
    intro n
    have hcongr : (∫ u in constOneFourSubtriangleIFS.base.domain,
          constOneFourSubtriangleIFS.planarPart n u) =
        ∫ _ in constOneFourSubtriangleIFS.base.domain, (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun
        constOneFourSubtriangleIFS.isCompact_baseDomain.measurableSet
        fun u _ => hplanar_one n u
    rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, hM_eq_vol]
    rfl
  have hM_pos : 0 < M := by
    rw [hM_eq_vol]
    let c : Point2 := mkPoint2 (1 / 2) (1 / 2)
    have hball_sub : Metric.ball c (1 / 4) ⊆ constOneFourSubtriangleIFS.base.domain := by
      intro p hp
      rw [Metric.mem_ball, dist_eq_norm] at hp
      have hx_abs : |xCoord p - 1 / 2| < 1 / 4 := by
        have h0 := PiLp.norm_apply_le (p := 2) (p - c) 0
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h0
        change |xCoord p - xCoord c| ≤ ‖p - c‖ at h0
        have hc0 : xCoord c = 1 / 2 := xCoord_mkPoint2 (1 / 2) (1 / 2)
        rw [hc0] at h0
        exact lt_of_le_of_lt h0 hp
      have hy_abs : |yCoord p - 1 / 2| < 1 / 4 := by
        have h1 := PiLp.norm_apply_le (p := 2) (p - c) 1
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
        change |yCoord p - yCoord c| ≤ ‖p - c‖ at h1
        have hc1 : yCoord c = 1 / 2 := yCoord_mkPoint2 (1 / 2) (1 / 2)
        rw [hc1] at h1
        exact lt_of_le_of_lt h1 hp
      rw [abs_sub_lt_iff] at hx_abs hy_abs
      change p ∈ (scaledBaseTriangle 2 (by norm_num)).domain
      rw [mem_scaledBaseDomain_iff (by norm_num)]
      refine ⟨by linarith, by linarith, by linarith⟩
    have hball_pos : 0 < MeasureTheory.volume (Metric.ball c (1 / 4)) :=
      Metric.isOpen_ball.measure_pos MeasureTheory.volume
        (Metric.nonempty_ball.mpr (by norm_num))
    have hvol_pos : MeasureTheory.volume constOneFourSubtriangleIFS.base.domain ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hball_pos (MeasureTheory.measure_mono hball_sub))
    have hvol_top : MeasureTheory.volume constOneFourSubtriangleIFS.base.domain ≠ ⊤ :=
      constOneFourSubtriangleIFS.isCompact_baseDomain.measure_lt_top.ne
    exact ENNReal.toReal_pos hvol_pos hvol_top
  have hA : A_signed = 0 := by
    dsimp only [A_signed]
    have hα : ∀ n : Fin 4, constOneFourSubtriangleIFS.alpha7 n = 0 := fun _ => rfl
    simp [hα]
  have hB : B_signed = (1 / 2) * M := by
    dsimp only [B_signed]
    simp_rw [hint_planar, ← Finset.sum_mul, Fin.sum_univ_four,
      constOneFourSubtriangleIFS_det_eq]
    ring
  have hne1 : M ≠ B_signed + A_signed * M := by
    rw [hB, hA, zero_mul, add_zero]
    linarith
  have hne2 : M ≠ B_signed / (1 - A_signed) := by
    rw [hB, hA, sub_zero, div_one]
    linarith
  exact ⟨hM_pos, hB, hne1, hne2⟩

end ErrataCounterexamples

end

end Papers.arxiv_2210_06435

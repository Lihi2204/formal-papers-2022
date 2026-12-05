module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2209_02873.BenchmarkNormX
public import Papers.arxiv_2209_02873.BenchmarkNormY
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.PathTreeRecurrence
public import Papers.arxiv_2209_02873.SpecialPDEs
public import Papers.arxiv_2209_02873.VariableCoeffStability
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2209_02873.BenchmarkAllNStability
import Papers.arxiv_2209_02873.CharacteristicPoly

/-!
# Numerical Tables 1, 2, and 4 Verification and `D_7^1` Erratum

Verified numerical bounds for Section 5 of `arXiv:2209.02873v1`:

1. **Table 1 (`\label{tab:eigen_test}`, `N = 2..8`, `dv = 1 / 10`)**: existence and spectral
   completeness of all 28 roots within `1 / 10000` of the printed entries (`μ.im = 0`, `2 < μ.re`),
   plus a compiling counterexample refuting the duplicated terms in Table 1's printed `D_7^1`.
2. **Tables 2 & 4**: verified numerical upper
   bounds on `‖X⁻¹‖` and `(1 + W).l2CondNumber` for all six `(N, M)` pairs from `(25, 800)`
   through `(800, 819200)` with `dv = 1 / M` (`dv / dz² = 25 / 32`).

## Main declarations (in `Papers.arxiv_2209_02873`)

* `paperBenchmarkPDE_table1_roots`, `table1_D7_duplicate_terms_counterexample`.
* `paperBenchmarkPDE_table2_table4_bounds`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 5:
  - Table 1 -> `paperBenchmarkPDE_table1_roots`,
    `table1_D7_duplicate_terms_counterexample`
  - Table 2 and Table 4 ->
    `paperBenchmarkPDE_table2_table4_bounds`.

## Formalization Notes

* Table 1 (`\label{tab:eigen_test}`, lines 1030–1034) prints the two terms
  `-A₁ B₃ B₄ B₅ B₆ C₂ + A₂ A₄ B₁ B₆ C₃ C₅` twice in `D_7^1`
  (`table1_D7_duplicate_terms_counterexample`).
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### 2. Table 1 Roots (`N = 2..8`) and `D_7^1` Erratum -/

section Table1Verification

private def recD1 {R : Type*} [Ring R] (A B C : ℕ → R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | 2 => -B 1
  | n + 3 => -B (n + 2) * recD1 A B C (n + 2) - A (n + 1) * C (n + 2) * recD1 A B C (n + 1)

private lemma compactPolyD1_eq_recD1 {R : Type*} [CommRing R] (A B C : ℕ → R) :
    ∀ n : ℕ, 2 ≤ n → compactPolyD1 A B C n = recD1 A B C n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => exact compactPolyD1_two A B C
    | 3 => rw [compactPolyD1_three]; dsimp [recD1]; ring
    | m + 4 =>
      have hrec := compactPolyD1_add_two A B C (N := m + 2) (by omega)
      have ih1 := ih (m + 3) (by omega) (by omega)
      have ih2 := ih (m + 2) (by omega) (by omega)
      rw [hrec, ih1, ih2]
      dsimp [recD1]

private lemma map_recD1 {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (A B C : ℕ → R) :
    ∀ n : ℕ, f (recD1 A B C n) = recD1 (fun j ↦ f (A j)) (fun j ↦ f (B j)) (fun j ↦ f (C j)) n
  | 0 => map_zero f
  | 1 => map_one f
  | 2 => by simp [recD1]
  | n + 3 => by
      have ih1 := map_recD1 f A B C (n + 2)
      have ih2 := map_recD1 f A B C (n + 1)
      simp only [recD1, map_sub, map_mul, map_neg, ih1, ih2]

private lemma recD1_congr {R : Type*} [Ring R] {A B C A' B' C' : ℕ → R}
    (h : ∀ j : ℕ, 1 ≤ j → A j = A' j ∧ B j = B' j ∧ C j = C' j) :
    ∀ n : ℕ, recD1 A B C n = recD1 A' B' C' n
  | 0 => rfl
  | 1 => rfl
  | 2 => by simp [recD1, (h 1 le_rfl).2.1]
  | n + 3 => by
      have ih1 := recD1_congr h (n + 2)
      have ih2 := recD1_congr h (n + 1)
      have hA := (h (n + 1) (by omega)).1
      have hB := (h (n + 2) (by omega)).2.1
      have hC := (h (n + 2) (by omega)).2.2
      simp only [recD1, ih1, ih2, hA, hB, hC]

private lemma continuous_recD1 (A B C : ℝ → ℕ → ℝ)
    (hA : ∀ j : ℕ, Continuous (fun x ↦ A x j))
    (hB : ∀ j : ℕ, Continuous (fun x ↦ B x j))
    (hC : ∀ j : ℕ, Continuous (fun x ↦ C x j)) :
    ∀ n : ℕ, Continuous (fun x ↦ recD1 (A x) (B x) (C x) n)
  | 0 => continuous_const
  | 1 => continuous_const
  | 2 => (hB 1).neg
  | n + 3 =>
      let _ := continuous_recD1 A B C hA hB hC (n + 2)
      let _ := continuous_recD1 A B C hA hB hC (n + 1)
      (((hB (n + 2)).neg.mul (continuous_recD1 A B C hA hB hC (n + 2))).sub
        (((hA (n + 1)).mul (hC (n + 2))).mul (continuous_recD1 A B C hA hB hC (n + 1))))

private noncomputable def benchA (N : ℕ) (dv x : ℝ) (j : ℕ) : ℝ :=
  let u : ℝ := (j : ℝ) + N;
  -((12 * u ^ 2 - 5) * (2 * u - 1)) / (24 * u) - x * ((2 * u - 5) / (24 * dv * u))

private noncomputable def benchB (N : ℕ) (dv x : ℝ) (j : ℕ) : ℝ :=
  let u : ℝ := (j : ℝ) + N;
  (12 * u ^ 2 - 5) / 6 - x * (5 / (6 * dv))

private noncomputable def benchC (N : ℕ) (dv x : ℝ) (j : ℕ) : ℝ :=
  let u : ℝ := (j : ℝ) + N;
  -((12 * u ^ 2 - 5) * (2 * u + 1)) / (24 * u) - x * ((2 * u + 5) / (24 * dv * u))

private noncomputable def benchCharReal (N : ℕ) (dv x : ℝ) : ℝ :=
  recD1 (benchA N dv x) (benchB N dv x) (benchC N dv x) N

private lemma eval_compactCharD1_bench_ofReal {N : ℕ} (hN : 2 ≤ N) (dv x : ℝ) :
    Polynomial.eval (x : ℂ) (paperBenchmarkPDE.compactCharD1 N dv) =
      (benchCharReal N dv x : ℂ) := by
  have hN0 : 0 < N := by omega
  rw [CompactConvDiffPDE.compactCharD1_def, eval_compactCharD1,
    compactPolyD1_eq_recD1 _ _ _ N hN]
  have hcongr := recD1_congr (R := ℝ)
    (A := fun j ↦ paperBenchmarkPDE.nCoeff N j - x * paperBenchmarkPDE.rCoeff N dv j)
    (B := fun j ↦ paperBenchmarkPDE.mCoeff N j - x * paperBenchmarkPDE.qCoeff N dv j)
    (C := fun j ↦ paperBenchmarkPDE.lCoeff N j - x * paperBenchmarkPDE.pCoeff N dv j)
    (A' := benchA N dv x) (B' := benchB N dv x) (C' := benchC N dv x)
    (fun j hj ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rw [paperBenchmarkPDE_nCoeff hN0 hj, paperBenchmarkPDE_rCoeff hN0 hj dv]; rfl
      · rw [paperBenchmarkPDE_mCoeff hN0 hj, paperBenchmarkPDE_qCoeff]; rfl
      · rw [paperBenchmarkPDE_lCoeff hN0 hj, paperBenchmarkPDE_pCoeff hN0 hj dv]; rfl) N
  have hmap := map_recD1 Complex.ofRealHom
    (fun j ↦ paperBenchmarkPDE.nCoeff N j - x * paperBenchmarkPDE.rCoeff N dv j)
    (fun j ↦ paperBenchmarkPDE.mCoeff N j - x * paperBenchmarkPDE.qCoeff N dv j)
    (fun j ↦ paperBenchmarkPDE.lCoeff N j - x * paperBenchmarkPDE.pCoeff N dv j) N
  dsimp [benchCharReal]
  rw [← hcongr]
  simp only [Complex.ofRealHom_eq_coe] at hmap
  push_cast at hmap
  exact hmap.symm

private lemma continuous_benchCharReal (N : ℕ) (dv : ℝ) :
    Continuous (fun x ↦ benchCharReal N dv x) := by
  refine continuous_recD1 (benchA N dv) (benchB N dv) (benchC N dv) ?_ ?_ ?_ N <;> intro j
  · dsimp [benchA]; fun_prop
  · dsimp [benchB]; fun_prop
  · dsimp [benchC]; fun_prop

private lemma exists_root_in_interval_of_neg_mul {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (hsign : (f a < 0 ∧ 0 < f b) ∨ (0 < f a ∧ f b < 0)) :
    ∃ μ ∈ Set.Icc a b, f μ = 0 := by
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
  · exact intermediate_value_Icc' hab hf.continuousOn ⟨hb.le, ha.le⟩

private lemma isChain_sub_lt_pairwise :
    ∀ L : List ℝ, L.IsChain (fun a b ↦ b + 1 / 5000 < a) → L.Pairwise (fun a b ↦ b + 1 / 5000 < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: c :: cs, h => by
    rw [List.isChain_cons_cons] at h
    have ih := isChain_sub_lt_pairwise (c :: cs) h.2
    rw [List.pairwise_cons]
    refine ⟨fun b hb ↦ ?_, ih⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact h.1
    · have hcb := (List.pairwise_cons.mp ih).1 b hb'
      linarith

private lemma bench_table1_verify {N : ℕ} (hN : 2 ≤ N) (centers : List ℝ)
    (hlen : centers.length = N - 1)
    (hchain : centers.IsChain (fun a b ↦ b + 1 / 5000 < a))
    (hgt2 : ∀ r ∈ centers, 2 + 1 / 5000 < r)
    (hsign : ∀ r ∈ centers,
      (benchCharReal N (1 / 10) (r - 1 / 10000) < 0 ∧
        0 < benchCharReal N (1 / 10) (r + 1 / 10000)) ∨
      (0 < benchCharReal N (1 / 10) (r - 1 / 10000) ∧
        benchCharReal N (1 / 10) (r + 1 / 10000) < 0)) :
    (∀ r ∈ centers, ∃ μ : ℝ, |μ - r| ≤ 1 / 10000 ∧
      Polynomial.eval (μ : ℂ) (paperBenchmarkPDE.compactCharD1 N (1 / 10)) = 0) ∧
    (∀ μ ∈ spectrum ℂ ((paperBenchmarkPDE.compactMatW N (1 / 10)).map Complex.ofRealHom),
      μ.im = 0 ∧ 2 < μ.re ∧ ∃ r ∈ centers, |μ.re - r| ≤ 1 / 10000) := by
  have hroot : ∀ r ∈ centers, ∃ μ : ℝ, |μ - r| ≤ 1 / 10000 ∧
      Polynomial.eval (μ : ℂ) (paperBenchmarkPDE.compactCharD1 N (1 / 10)) = 0 := by
    intro r hr
    obtain ⟨μ, hμ_mem, hμ0⟩ := exists_root_in_interval_of_neg_mul
      (continuous_benchCharReal N (1 / 10)) (by linarith) (hsign r hr)
    refine ⟨μ, abs_sub_le_iff.mpr ⟨by linarith [hμ_mem.2], by linarith [hμ_mem.1]⟩, ?_⟩
    rw [eval_compactCharD1_bench_ofReal hN, hμ0, Complex.ofReal_zero]
  refine ⟨hroot, ?_⟩
  choose rootFn hrootFn using hroot
  let rootsList : List ℝ := centers.attach.map (fun r ↦ rootFn r.1 r.2)
  have hp_chain : centers.Pairwise (fun a b ↦ b + 1 / 5000 < a) :=
    isChain_sub_lt_pairwise centers hchain
  have hp_roots : rootsList.Pairwise (· > ·) := by
    dsimp [rootsList]
    rw [List.pairwise_map]
    have hp_attach : centers.attach.Pairwise
        (fun x y : {x // x ∈ centers} ↦ y.1 + 1 / 5000 < x.1) := by
      have h : (centers.attach.map Subtype.val).Pairwise (fun a b ↦ b + 1 / 5000 < a) := by
        simpa only [List.attach_map_subtype_val] using hp_chain
      exact List.pairwise_map.mp h
    refine hp_attach.imp ?_
    intro x y hxy
    have hx := abs_le.mp (hrootFn x.1 x.2).1
    have hy := abs_le.mp (hrootFn y.1 y.2).1
    linarith
  have hnodup_R : rootsList.Nodup := hp_roots.nodup
  have hnodup_C : (rootsList.map Complex.ofReal).Nodup :=
    hnodup_R.map Complex.ofReal_injective
  let S : Finset ℂ := (rootsList.map Complex.ofReal).toFinset
  have hScard : S.card = N - 1 := by
    dsimp [S]
    rw [List.toFinset_card_of_nodup hnodup_C, List.length_map]
    dsimp [rootsList]
    rw [List.length_map, List.length_attach, hlen]
  have hX : IsUnit (paperBenchmarkPDE.compactMatX N (1 / 10)) :=
    (paperBenchmarkPDE_compactMatX_isStrictlyRowDiagDominant hN (by norm_num)).2
  have hdet_ne : (paperBenchmarkPDE.compactMatX N (1 / 10)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hX).ne_zero
  have hp_ne : paperBenchmarkPDE.compactCharD1 N (1 / 10) ≠ 0 := by
    rw [CompactConvDiffPDE.compactCharD1_def]
    exact compactCharD1_ne_zero_of_det_ne_zero _ _ _ _ _ _ hN
      (by simpa [CompactConvDiffPDE.compactMatX_def] using hdet_ne)
  have hp_deg : (paperBenchmarkPDE.compactCharD1 N (1 / 10)).natDegree = N - 1 := by
    rw [CompactConvDiffPDE.compactCharD1_def]
    exact natDegree_compactCharD1_eq_of_det_ne_zero _ _ _ _ _ _ hN
      (by simpa [CompactConvDiffPDE.compactMatX_def] using hdet_ne)
  have hsub : S ⊆ (paperBenchmarkPDE.compactCharD1 N (1 / 10)).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    simp only [S, List.mem_toFinset, List.mem_map, rootsList, List.mem_attach, true_and,
      Subtype.exists] at hz
    obtain ⟨μ, ⟨r, hr, rfl⟩, rfl⟩ := hz
    exact (hrootFn r hr).2
  have hcard_le : (paperBenchmarkPDE.compactCharD1 N (1 / 10)).roots.toFinset.card ≤ S.card := by
    rw [hScard, ← hp_deg]
    exact (Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' (paperBenchmarkPDE.compactCharD1 N (1 / 10)))
  have hSeq : S = (paperBenchmarkPDE.compactCharD1 N (1 / 10)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  intro μ hμ
  have hμ_eval : Polynomial.eval μ (paperBenchmarkPDE.compactCharD1 N (1 / 10)) = 0 :=
    (paperBenchmarkPDE.eval_compactCharD1_eq_zero_iff_mem_spectrum hN hX μ).mpr hμ
  have hμ_mem : μ ∈ S := by
    rw [hSeq, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    exact hμ_eval
  simp only [S, List.mem_toFinset, List.mem_map, rootsList, List.mem_attach, true_and,
    Subtype.exists] at hμ_mem
  obtain ⟨μR, ⟨r, hr, rfl⟩, rfl⟩ := hμ_mem
  have hbd : |rootFn r hr - r| ≤ 1 / 10000 := (hrootFn r hr).1
  have hr2 := hgt2 r hr
  refine ⟨rfl, ?_, r, hr, hbd⟩
  change 2 < rootFn r hr
  linarith [(abs_le.mp hbd).1, hr2]

private noncomputable def benchD1Fast (N : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -benchB N (1 / 10) x 1
  | n + 3 =>
      let r1 := benchD1Fast N x (n + 2);
      let r0 := benchD1Fast N x (n + 1);
      -benchB N (1 / 10) x (n + 2) * r1 -
        benchA N (1 / 10) x (n + 1) * benchC N (1 / 10) x (n + 2) * r0

private lemma benchCharReal_eq_fast (N : ℕ) (x : ℝ) :
    benchCharReal N (1 / 10) x = benchD1Fast N x N := by
  suffices h : ∀ k : ℕ,
      recD1 (benchA N (1 / 10) x) (benchB N (1 / 10) x) (benchC N (1 / 10) x) k =
        benchD1Fast N x k from h N
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => rfl
    | m + 3 =>
      rw [recD1, benchD1Fast, ih (m + 2) (by omega), ih (m + 1) (by omega)]

/-- Root existence and spectral completeness for `paperBenchmarkPDE` (`N = 2..8`, `dv = 1 / 10`):
for each `N ∈ {2, ..., 8}`, every listed four-decimal-place value `r` lies within `1 / 10000`
(1 ULP) of a real root of `paperBenchmarkPDE.compactCharD1 N (1 / 10)`, and conversely every
complex eigenvalue of `paperBenchmarkPDE.compactMatW N (1 / 10)` is real, `> 2`, and within
`1 / 10000` of a listed value. -/
theorem paperBenchmarkPDE_table1_roots :
    let table1 : List (ℕ × List ℝ) :=
      [ (2, [2.0600]),
        (3, [7.9419, 2.1218]),
        (4, [17.7303, 8.0194, 2.1423]),
        (5, [31.4791, 17.5329, 8.1618, 2.1491]),
        (6, [49.3158, 30.5320, 17.8975, 8.2353, 2.1517]),
        (7, [71.3459, 47.0817, 31.0721, 18.1722, 8.2712, 2.1528]),
        (8, [97.6417, 67.3382, 47.5424, 31.6907, 18.3334, 8.2896, 2.1534]) ]
    ∀ p ∈ table1,
      (∀ r ∈ p.2, ∃ μ : ℝ, |μ - r| ≤ 1 / 10000 ∧
        Polynomial.eval (μ : ℂ) (paperBenchmarkPDE.compactCharD1 p.1 (1 / 10)) = 0) ∧
      (∀ μ ∈ spectrum ℂ ((paperBenchmarkPDE.compactMatW p.1 (1 / 10)).map Complex.ofRealHom),
        μ.im = 0 ∧ 2 < μ.re ∧ ∃ r ∈ p.2, |μ.re - r| ≤ 1 / 10000) := by
  intro table1
  have h2 := bench_table1_verify (N := 2) (by decide) [2.0600] rfl (List.isChain_singleton _)
    (by simp only [List.mem_singleton, forall_eq]; norm_num) fun r hr ↦ by
      simp only [List.mem_singleton] at hr; subst hr
      simp only [benchCharReal_eq_fast]
      left; constructor <;> (dsimp [benchD1Fast, benchB]; norm_num)
  have h3 := bench_table1_verify (N := 3) (by decide) [7.9419, 2.1218] rfl
    (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; norm_num)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      norm_num)
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [benchCharReal_eq_fast]
      rcases hr with rfl | rfl <;> [left; right] <;>
        constructor <;> (dsimp [benchD1Fast, benchA, benchB, benchC]; norm_num)
  have h4 := bench_table1_verify (N := 4) (by decide) [17.7303, 8.0194, 2.1423] rfl
    (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; norm_num)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      norm_num)
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [benchCharReal_eq_fast]
      rcases hr with rfl | rfl | rfl <;> [left; right; left] <;>
        constructor <;> (dsimp [benchD1Fast, benchA, benchB, benchC]; norm_num)
  have h5 := bench_table1_verify (N := 5) (by decide) [31.4791, 17.5329, 8.1618, 2.1491] rfl
    (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; norm_num)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      norm_num)
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [benchCharReal_eq_fast]
      rcases hr with rfl | rfl | rfl | rfl <;> [left; right; left; right] <;>
        constructor <;> (dsimp [benchD1Fast, benchA, benchB, benchC]; norm_num)
  have h6 := bench_table1_verify (N := 6) (by decide) [49.3158, 30.5320, 17.8975, 8.2353, 2.1517]
    rfl (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; norm_num)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      norm_num)
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [benchCharReal_eq_fast]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> [left; right; left; right; left] <;>
        constructor <;> (dsimp [benchD1Fast, benchA, benchB, benchC]; norm_num)
  have h7 := bench_table1_verify (N := 7) (by decide)
    [71.3459, 47.0817, 31.0721, 18.1722, 8.2712, 2.1528]
    rfl (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; norm_num)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      norm_num)
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [benchCharReal_eq_fast]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        [left; right; left; right; left; right] <;>
        constructor <;> (dsimp [benchD1Fast, benchA, benchB, benchC]; norm_num)
  have h8 := bench_table1_verify (N := 8) (by decide)
    [97.6417, 67.3382, 47.5424, 31.6907, 18.3334, 8.2896, 2.1534]
    rfl (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; norm_num)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      norm_num)
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [benchCharReal_eq_fast]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        [left; right; left; right; left; right; left] <;>
        constructor <;> (dsimp [benchD1Fast, benchA, benchB, benchC]; norm_num)
  intro p hp
  simp only [table1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- Repeating the two terms `-A₁ B₃ B₄ B₅ B₆ C₂ + A₂ A₄ B₁ B₆ C₃ C₅` yields a 15-term sum
(rather than `F_7 = 13` terms) that differs from `compactPolyD1 A B C 7` by
`-A₁ B₃ B₄ B₅ B₆ C₂ + A₂ A₄ B₁ B₆ C₃ C₅` (`= 2 ≠ 0` at `A = 2, B = 1, C = 1`). -/
theorem table1_D7_duplicate_terms_counterexample :
    let printedD7 : (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun A B C ↦
      A 1 * A 3 * B 5 * B 6 * C 2 * C 4 - A 1 * A 3 * A 5 * C 2 * C 4 * C 6 +
        A 1 * A 4 * B 3 * B 6 * C 2 * C 5 + A 1 * A 5 * B 3 * B 4 * C 2 * C 6 -
        A 1 * B 3 * B 4 * B 5 * B 6 * C 2 + A 2 * A 4 * B 1 * B 6 * C 3 * C 5 -
        A 1 * B 3 * B 4 * B 5 * B 6 * C 2 + A 2 * A 4 * B 1 * B 6 * C 3 * C 5 +
        A 2 * A 5 * B 1 * B 4 * C 3 * C 6 - A 2 * B 1 * B 4 * B 5 * B 6 * C 3 +
        A 3 * A 5 * B 1 * B 2 * C 4 * C 6 - A 3 * B 1 * B 2 * B 5 * B 6 * C 4 -
        A 4 * B 1 * B 2 * B 3 * B 6 * C 5 - A 5 * B 1 * B 2 * B 3 * B 4 * C 6 +
        B 1 * B 2 * B 3 * B 4 * B 5 * B 6
    (∀ A B C : ℕ → ℝ, printedD7 A B C - compactPolyD1 A B C 7 =
      -A 1 * B 3 * B 4 * B 5 * B 6 * C 2 + A 2 * A 4 * B 1 * B 6 * C 3 * C 5) ∧
      printedD7 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) ≠
        compactPolyD1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) 7 := by
  intro printedD7
  have hdiff : ∀ A B C : ℕ → ℝ, printedD7 A B C - compactPolyD1 A B C 7 =
      -A 1 * B 3 * B 4 * B 5 * B 6 * C 2 + A 2 * A 4 * B 1 * B 6 * C 3 * C 5 := fun A B C ↦ by
    dsimp [printedD7]; rw [compactPolyD1_seven]; ring
  refine ⟨hdiff, fun heq ↦ ?_⟩
  have h0 := hdiff (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1)
  rw [heq, sub_self] at h0
  norm_num at h0

end Table1Verification

/-! ### 3. Tables 2 and 4 -/

section Tables2And4

private lemma bench_table24_row {N M : ℕ} (hN : 6 ≤ N) (hM : 0 < M)
    {gVal rVal cVal al ah cl ch : ℝ}
    (hah : 0 < ah) (hcl : 1 ≤ cl) (hch : 1 < ch)
    (hg_eq : benchmarkGramMarginLB N (1 / (M : ℝ)) = gVal)
    (hr_eq : benchmarkRowL1Bound N = rVal)
    (hc_eq : benchmarkColL1Bound N = cVal)
    (hal_lt : al ^ 2 * gVal < 1) (hah_gt : 1 < ah ^ 2 * gVal)
    (hcl_lt : (cl - 1) ^ 2 * gVal < rVal * cVal)
    (hch_gt : rVal * cVal < (ch - 1) ^ 2 * gVal) :
    let dv : ℝ := 1 / (M : ℝ)
    let g := benchmarkGramMarginLB N dv
    let R := benchmarkRowL1Bound N
    let C := benchmarkColL1Bound N
    let W := paperBenchmarkPDE.compactMatW N dv
    al < (Real.sqrt g)⁻¹ ∧ (Real.sqrt g)⁻¹ < ah ∧
      ‖(paperBenchmarkPDE.compactMatX N dv)⁻¹‖ ≤ ah ∧
      cl < 1 + (Real.sqrt g)⁻¹ * Real.sqrt (R * C) ∧
      1 + (Real.sqrt g)⁻¹ * Real.sqrt (R * C) < ch ∧
      (1 + W).l2CondNumber ≤ ch := by
  intro dv g R C W
  have hdv : 0 < dv := by dsimp [dv]; positivity
  have hg_pos : 0 < g := benchmarkGramMarginLB_pos hN hdv
  have hsg_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg_pos
  have hRC_nn : 0 ≤ R * C := mul_nonneg
    ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      ((paperBenchmarkPDE_rowL1_bound_and_attained (by omega) dv).1 ⟨0, by omega⟩))
    ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (paperBenchmarkPDE_colL1_bound (by omega) dv ⟨0, by omega⟩))
  have hal_g : al < (Real.sqrt g)⁻¹ := by
    have h1 : (al * Real.sqrt g) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hg_pos.le, one_pow]
      change al ^ 2 * g < 1
      rw [show g = gVal from hg_eq]
      exact hal_lt
    have h2 : al * Real.sqrt g < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one h1
    calc
      al = (al * Real.sqrt g) * (Real.sqrt g)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hsg_pos.ne', mul_one]
      _ < 1 * (Real.sqrt g)⁻¹ := mul_lt_mul_of_pos_right h2 (inv_pos.mpr hsg_pos)
      _ = (Real.sqrt g)⁻¹ := one_mul _
  have hah_g : (Real.sqrt g)⁻¹ < ah := by
    have h1 : 1 ^ 2 < (ah * Real.sqrt g) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hg_pos.le, one_pow]
      change 1 < ah ^ 2 * g
      rw [show g = gVal from hg_eq]
      exact hah_gt
    have h2 : 1 < ah * Real.sqrt g := lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
    calc
      (Real.sqrt g)⁻¹ = 1 * (Real.sqrt g)⁻¹ := (one_mul _).symm
      _ < (ah * Real.sqrt g) * (Real.sqrt g)⁻¹ := mul_lt_mul_of_pos_right h2 (inv_pos.mpr hsg_pos)
      _ = ah := by rw [mul_assoc, mul_inv_cancel₀ hsg_pos.ne', mul_one]
  have hXinv : ‖(paperBenchmarkPDE.compactMatX N dv)⁻¹‖ ≤ ah :=
    (l2_opNorm_inv_paperBenchmarkPDE_le hN hdv).trans hah_g.le
  have hcl_g : cl < 1 + (Real.sqrt g)⁻¹ * Real.sqrt (R * C) := by
    have hsq : (cl - 1) * Real.sqrt g < Real.sqrt (R * C) := by
      by_cases hcl1 : cl = 1
      · rw [hcl1, sub_self, zero_mul, Real.sqrt_pos]
        rw [show R = rVal from hr_eq, show C = cVal from hc_eq]
        rw [hcl1, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at hcl_lt
        exact hcl_lt
      · have hcl_gt1 : 0 < cl - 1 :=
          lt_of_le_of_ne (sub_nonneg.mpr hcl) (sub_ne_zero.mpr hcl1).symm
        have hsq2 : ((cl - 1) * Real.sqrt g) ^ 2 < (Real.sqrt (R * C)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hg_pos.le, Real.sq_sqrt hRC_nn]
          rw [show g = gVal from hg_eq, show R = rVal from hr_eq, show C = cVal from hc_eq]
          exact hcl_lt
        exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq2
    have hdiv : cl - 1 < (Real.sqrt g)⁻¹ * Real.sqrt (R * C) := by
      calc
        cl - 1 = (Real.sqrt g)⁻¹ * ((cl - 1) * Real.sqrt g) := by
          rw [mul_comm (cl - 1), ← mul_assoc, inv_mul_cancel₀ hsg_pos.ne', one_mul]
        _ < (Real.sqrt g)⁻¹ * Real.sqrt (R * C) :=
          mul_lt_mul_of_pos_left hsq (inv_pos.mpr hsg_pos)
    linarith
  have hch_g : 1 + (Real.sqrt g)⁻¹ * Real.sqrt (R * C) < ch := by
    have hch0 : 0 < ch - 1 := sub_pos.mpr hch
    have hsq2 : (Real.sqrt (R * C)) ^ 2 < ((ch - 1) * Real.sqrt g) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hg_pos.le, Real.sq_sqrt hRC_nn]
      rw [show g = gVal from hg_eq, show R = rVal from hr_eq, show C = cVal from hc_eq]
      exact hch_gt
    have hsq : Real.sqrt (R * C) < (ch - 1) * Real.sqrt g :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq2
    have hdiv : (Real.sqrt g)⁻¹ * Real.sqrt (R * C) < ch - 1 := by
      calc
        (Real.sqrt g)⁻¹ * Real.sqrt (R * C)
            < (Real.sqrt g)⁻¹ * ((ch - 1) * Real.sqrt g) :=
              mul_lt_mul_of_pos_left hsq (inv_pos.mpr hsg_pos)
        _ = ch - 1 := by
              rw [mul_comm (ch - 1), ← mul_assoc, inv_mul_cancel₀ hsg_pos.ne', one_mul]
    linarith
  have hY : ‖paperBenchmarkPDE.compactMatY N dv‖ ≤ Real.sqrt (R * C) :=
    l2_opNorm_paperBenchmarkPDE_compactMatY_le (by omega) dv
  have hW_le : ‖W‖ ≤ (Real.sqrt g)⁻¹ * Real.sqrt (R * C) := by
    dsimp [W]
    rw [CompactConvDiffPDE.compactMatW_def]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
      (l2_opNorm_inv_paperBenchmarkPDE_le hN hdv) hY (norm_nonneg _) (by positivity))
  have hcond_le : (1 + W).l2CondNumber ≤ ch := by
    have hcond :=
      (paperBenchmarkPDE_all_N_stability_and_conditioning (by omega : 2 ≤ N) hdv).2.2.2.2.2.2.2.2.1
    change (1 + W).l2CondNumber ≤ 1 + ‖W‖ at hcond
    linarith
  exact ⟨hal_g, hah_g, hXinv, hcl_g, hch_g, hcond_le⟩

/-- Concrete numerical bounds for `paperBenchmarkPDE` across all six `(N, M)` discretizations from
`(25, 800)` to `(800, 819200)` with `dv = 1 / M`: `(Real.sqrt (benchmarkGramMarginLB N dv))⁻¹` and
`1 + (Real.sqrt g)⁻¹ * Real.sqrt (R * C)` lie strictly within rational tolerances, bounding
`‖(paperBenchmarkPDE.compactMatX N dv)⁻¹‖` and `(1 + W).l2CondNumber`. -/
theorem paperBenchmarkPDE_table2_table4_bounds :
    (193587e-8 < (Real.sqrt (benchmarkGramMarginLB 25 (1 / 800)))⁻¹ ∧
      (Real.sqrt (benchmarkGramMarginLB 25 (1 / 800)))⁻¹ < 193588e-8 ∧
      ‖(paperBenchmarkPDE.compactMatX 25 (1 / 800))⁻¹‖ ≤ 193588e-8 ∧
      (1 + paperBenchmarkPDE.compactMatW 25 (1 / 800)).l2CondNumber ≤ 18.85) ∧
    (484086e-9 < (Real.sqrt (benchmarkGramMarginLB 50 (1 / 3200)))⁻¹ ∧
      (Real.sqrt (benchmarkGramMarginLB 50 (1 / 3200)))⁻¹ < 484087e-9 ∧
      ‖(paperBenchmarkPDE.compactMatX 50 (1 / 3200))⁻¹‖ ≤ 484087e-9 ∧
      (1 + paperBenchmarkPDE.compactMatW 50 (1 / 3200)).l2CondNumber ≤ 19.60) ∧
    (121028e-9 < (Real.sqrt (benchmarkGramMarginLB 100 (1 / 12800)))⁻¹ ∧
      (Real.sqrt (benchmarkGramMarginLB 100 (1 / 12800)))⁻¹ < 121029e-9 ∧
      ‖(paperBenchmarkPDE.compactMatX 100 (1 / 12800))⁻¹‖ ≤ 121029e-9 ∧
      (1 + paperBenchmarkPDE.compactMatW 100 (1 / 12800)).l2CondNumber ≤ 19.98) ∧
    (302575e-10 < (Real.sqrt (benchmarkGramMarginLB 200 (1 / 51200)))⁻¹ ∧
      (Real.sqrt (benchmarkGramMarginLB 200 (1 / 51200)))⁻¹ < 302576e-10 ∧
      ‖(paperBenchmarkPDE.compactMatX 200 (1 / 51200))⁻¹‖ ≤ 302576e-10 ∧
      (1 + paperBenchmarkPDE.compactMatW 200 (1 / 51200)).l2CondNumber ≤ 20.18) ∧
    (756441e-11 < (Real.sqrt (benchmarkGramMarginLB 400 (1 / 204800)))⁻¹ ∧
      (Real.sqrt (benchmarkGramMarginLB 400 (1 / 204800)))⁻¹ < 756442e-11 ∧
      ‖(paperBenchmarkPDE.compactMatX 400 (1 / 204800))⁻¹‖ ≤ 756442e-11 ∧
      (1 + paperBenchmarkPDE.compactMatW 400 (1 / 204800)).l2CondNumber ≤ 20.27) ∧
    (189110e-11 < (Real.sqrt (benchmarkGramMarginLB 800 (1 / 819200)))⁻¹ ∧
      (Real.sqrt (benchmarkGramMarginLB 800 (1 / 819200)))⁻¹ < 189111e-11 ∧
      ‖(paperBenchmarkPDE.compactMatX 800 (1 / 819200))⁻¹‖ ≤ 189111e-11 ∧
      (1 + paperBenchmarkPDE.compactMatW 800 (1 / 819200)).l2CondNumber ≤ 20.32) := by
  have r25 := bench_table24_row (N := 25) (M := 800) (by decide) (by decide)
    (al := 193587e-8) (ah := 193588e-8) (cl := 18.84) (ch := 18.85)
    (by norm_num) (by norm_num) (by norm_num)
    (gVal := 17936213582500 / 67217661) (rVal := 27643 / 3) (cVal := 254730229 / 27636)
    (by rw [benchmarkGramMarginLB_def]; norm_num) (by rw [benchmarkRowL1Bound_def]; norm_num)
    (by rw [benchmarkColL1Bound_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r50 := bench_table24_row (N := 50) (M := 3200) (by decide) (by decide)
    (al := 484086e-9) (ah := 484087e-9) (cl := 19.59) (ch := 19.60)
    (by norm_num) (by norm_num) (by norm_num)
    (gVal := 11102063572660000 / 2601654363) (rVal := 115243 / 3)
    (cVal := 4427059829 / 115236)
    (by rw [benchmarkGramMarginLB_def]; norm_num) (by rw [benchmarkRowL1Bound_def]; norm_num)
    (by rw [benchmarkColL1Bound_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r100 := bench_table24_row (N := 100) (M := 12800) (by decide) (by decide)
    (al := 121028e-9) (ah := 121029e-9) (cl := 19.97) (ch := 19.98)
    (by norm_num) (by norm_num) (by norm_num)
    (gVal := 299245216173053440000 / 4383314832897) (rVal := 470443 / 3)
    (cVal := 73772519029 / 470436)
    (by rw [benchmarkGramMarginLB_def]; norm_num) (by rw [benchmarkRowL1Bound_def]; norm_num)
    (by rw [benchmarkColL1Bound_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r200 := bench_table24_row (N := 200) (M := 51200) (by decide) (by decide)
    (al := 302575e-10) (ah := 302576e-10) (cl := 20.17) (ch := 20.18)
    (by norm_num) (by norm_num) (by norm_num)
    (gVal := 320717833958236119040000 / 293623307359767) (rVal := 1900843 / 3)
    (cVal := 1204402637429 / 1900836)
    (by rw [benchmarkGramMarginLB_def]; norm_num) (by rw [benchmarkRowL1Bound_def]; norm_num)
    (by rw [benchmarkColL1Bound_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r400 := bench_table24_row (N := 400) (M := 204800) (by decide) (by decide)
    (al := 756441e-11) (ah := 756442e-11) (cl := 20.26) (ch := 20.27)
    (by norm_num) (by norm_num) (by norm_num)
    (gVal := 335936663656980675952640000 / 19222407213495507) (rVal := 7641643 / 3)
    (cVal := 19464907674229 / 7641636)
    (by rw [benchmarkGramMarginLB_def]; norm_num) (by rw [benchmarkRowL1Bound_def]; norm_num)
    (by rw [benchmarkColL1Bound_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r800 := bench_table24_row (N := 800) (M := 819200) (by decide) (by decide)
    (al := 189110e-11) (ah := 189111e-11) (cl := 20.31) (ch := 20.32)
    (by norm_num) (by norm_num) (by norm_num)
    (gVal := 347903498160252244711178240000 / 1244199174326094987) (rVal := 30643243 / 3)
    (cVal := 313002800947829 / 30643236)
    (by rw [benchmarkGramMarginLB_def]; norm_num) (by rw [benchmarkRowL1Bound_def]; norm_num)
    (by rw [benchmarkColL1Bound_def]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨r25.1, r25.2.1, r25.2.2.1, r25.2.2.2.2.2⟩,
    ⟨r50.1, r50.2.1, r50.2.2.1, r50.2.2.2.2.2⟩,
    ⟨r100.1, r100.2.1, r100.2.2.1, r100.2.2.2.2.2⟩,
    ⟨r200.1, r200.2.1, r200.2.2.1, r200.2.2.2.2.2⟩,
    ⟨r400.1, r400.2.1, r400.2.2.1, r400.2.2.2.2.2⟩,
    ⟨r800.1, r800.2.1, r800.2.2.1, r800.2.2.2.2.2⟩⟩

end Tables2And4


end Papers.arxiv_2209_02873

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v2),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2202_02633.Defs

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Tactic.FinCases

/-!
# Preliminary Spectral Results for Hollow Symmetric Matrices

Formalizes Section 2 and Subsection 2.1 of `arXiv:2202.02633v2` (`arXiv:2202.02633`,
`main.tex` L265--379) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **Prop 2.1, Ex 2.2, Rem 2.3, Lem 2.4, Obs 2.5**: length-2 hollow spectral arbitrariness (and
  counterexample on `⊤ : SimpleGraph (Fin 4)`), spectra of `K_n` (incl. Rem 4.5 `MM_0(K_n) = n-1`),
  disjoint unions, PSD nullity realization, and `q(G) = 1 ↔ G = ⊥` / `q_0(G) = 1 ↔ G = ⊥` /
  `|V| ≤ q_0(G) * MM_0(G)`.
- **Props 2.6--2.9, Cors 2.10--2.13, Lem 2.11**: `K_3 ⊕ K_r`, `q_0(G) ≤ mr_0(G) + 1`, zero
  eigenvalues from `MR_0(G) < |V|`, vertex deletion interlacing (repaired + counterexample on
  `K_4`), and Cartesian product `G □ K_2` / hypercube bounds `q_0(Q_d) = 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v2`), Section 2
and Subsection 2.1 (`lines 265--379`).

## Formalization notes

- **Proposition 2.1 (`\label{q02specarb}`, `main.tex:273--277`)** and **Proposition 2.9
  (`\label{q02delv}`, `main.tex:330--335`)**: Statements say "ordered multiplicity list of $G$"
  (`\mathbf{m}(G)`) rather than hollow ordered multiplicity list (`\mathbf{m}_0(G)`), and
  Proposition 2.9 writes $v \in V(G - v)$ instead of $v \in V(G)$. Repaired using
  `hollowOrderedMultiplicityLists G` and explicit `⊤ : SimpleGraph (Fin 4)` counterexamples
  `prop_2_1_counterexample_completeGraph_four` and `prop_2_9_counterexample_completeGraph_four`.
- **Example 2.2 (`\label{q0-Kn}`, `main.tex:281`)**: Minor typographical error `(n-1, a)` for
  `(n-1, 1)`; formalized as `pred_one_mem_hollowOrderedMultiplicityLists_top`.
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph

/-! ### Private Structural Helpers -/

private lemma hollow_isSymm {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : A.IsSymm := (mem_hollowSymmPattern_iff.mp hA).1.1
private lemma hollow_offDiag {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) {i j : V} (hij : i ≠ j) : A i j ≠ 0 ↔ G.Adj i j :=
  (mem_hollowSymmPattern_iff.mp hA).1.2 i j hij
private lemma hollow_isHollow {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : IsHollow A := (mem_hollowSymmPattern_iff.mp hA).2

private lemma exists_pair_of_length_eq_two {α : Type*} (l : List α) (hl : l.length = 2) :
    ∃ x y, l = [x, y] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> first | (simp at hl; done) | exact ⟨x, y, rfl⟩

private lemma eq_zero_of_rank_eq_zero {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.rank = 0) : M = 0 := by
  classical
  ext i j
  have h : M.mulVecLin (Pi.single j (1 : ℝ)) ∈ (⊥ : Submodule ℝ (V → ℝ)) :=
    (Submodule.finrank_eq_zero.mp hM) ▸ LinearMap.mem_range_self _ _
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using
    congrFun ((Submodule.mem_bot ℝ).mp h) i

private lemma oml_eq_two_of_replicate {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hspec : symmSpectrum A = Multiset.replicate a μ₁ + Multiset.replicate b μ₂) :
    orderedMultiplicityList A = [a, b] := by
  simpa using (orderedMultiplicityList_eq_of_symmSpectrum_eq (μ := ![μ₁, μ₂]) (m := ![a, b])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hμ)
    (fun i ↦ by fin_cases i <;> simp [ha, hb]) (by rw [hspec, Fin.sum_univ_two]; rfl)).2

private lemma two_eigenvalues_of_oml {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ) {m₁ m₂ : ℕ}
    (hm : orderedMultiplicityList A = [m₁, m₂]) :
    0 < m₁ ∧ 0 < m₂ ∧ m₁ + m₂ = Fintype.card V ∧
      ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧ (m₁ : ℝ) * μ₁ + (m₂ : ℝ) * μ₂ = 0 ∧
        distinctEigenvalues A = [μ₁, μ₂] ∧
        symmSpectrum A = Multiset.replicate m₁ μ₁ + Multiset.replicate m₂ μ₂ := by
  have hm₁ := pos_of_mem_orderedMultiplicityList (k := m₁) (by rw [hm]; simp)
  have hm₂ := pos_of_mem_orderedMultiplicityList (k := m₂) (by rw [hm]; simp)
  obtain ⟨μ₁, μ₂, hdist⟩ := exists_pair_of_length_eq_two (distinctEigenvalues A)
    (by rw [length_distinctEigenvalues, ← length_orderedMultiplicityList, hm]; rfl)
  have hlt := (List.pairwise_cons.mp (hdist ▸ pairwise_lt_distinctEigenvalues A)).1 μ₂ (by simp)
  have htr : (m₁ : ℝ) * μ₁ + (m₂ : ℝ) * μ₂ = 0 := by
    simpa [hm, hdist] using sum_orderedMultiplicityList_mul_distinctEigenvalues_eq_zero
      (hollow_isSymm hA) (hollow_isHollow hA)
  have : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁; have : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
  refine ⟨hm₁, hm₂, by simpa [hm] using sum_orderedMultiplicityList (hollow_isSymm hA),
    μ₁, μ₂, by nlinarith, by nlinarith, htr, hdist, by
      rw [symmSpectrum_eq_flatMap_orderedMultiplicityList A, hm, hdist]
      simp [← Multiset.coe_add, Multiset.coe_replicate]⟩

private lemma oml_length_two {V : Type*} [Fintype V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hq : distinctEigenvalueCount A = 2) :
    ∃ m₁ m₂ : ℕ, orderedMultiplicityList A = [m₁, m₂] ∧
      0 < m₁ ∧ 0 < m₂ ∧ m₁ + m₂ = Fintype.card V := by
  obtain ⟨m₁, m₂, hm⟩ := exists_pair_of_length_eq_two (orderedMultiplicityList A)
    (by rw [length_orderedMultiplicityList, hq])
  exact ⟨m₁, m₂, hm, pos_of_mem_orderedMultiplicityList (k := m₁) (by rw [hm]; simp),
    pos_of_mem_orderedMultiplicityList (k := m₂) (by rw [hm]; simp),
    by simpa [hm] using sum_orderedMultiplicityList hA⟩

private lemma monotone_fin_eq_of_map_eq_two_replicate {n a b : ℕ} {f : Fin n → ℝ}
    (hf : Monotone f) {x y : ℝ} (hxy : x < y) (hab : a + b = n)
    (hmap : Finset.univ.val.map f = Multiset.replicate a x + Multiset.replicate b y) :
    (∀ i : Fin n, i.1 < a → f i = x) ∧ (∀ i : Fin n, a ≤ i.1 → f i = y) := by
  classical
  have hmem (i : Fin n) : f i = x ∨ f i = y :=
    (Multiset.mem_add.mp (hmap ▸ Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩)).imp
      (fun h ↦ (Multiset.mem_replicate.mp h).2) (fun h ↦ (Multiset.mem_replicate.mp h).2)
  have hcard (z : ℝ) : (univ.filter (f · = z)).card = (Finset.univ.val.map f).count z := by
    rw [← card_val, filter_val, ← Multiset.countP_eq_card_filter]
    change Multiset.countP (f · = z) _ = Multiset.countP (z = ·) (Finset.univ.val.map f)
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  have hcx : (univ.filter (f · = x)).card = a :=
    (hcard x).trans (by rw [hmap]; simp [Multiset.count_replicate, hxy.ne'])
  have hcy : (univ.filter (f · = y)).card = b :=
    (hcard y).trans (by rw [hmap]; simp [Multiset.count_replicate, hxy.ne])
  refine ⟨fun i hi ↦ (hmem i).resolve_right fun hfy ↦ ?_,
    fun i hi ↦ (hmem i).resolve_left fun hfx ↦ ?_⟩
  · have := (card_le_card (s := univ.filter (f · = x)) (t := Iio i) fun j hj ↦ mem_Iio.mpr
      (lt_of_not_ge fun hij ↦ by linarith [hf hij, (mem_filter.mp hj).2])).trans_eq
      (Fin.card_Iio i); omega
  · have := (card_le_card (s := univ.filter (f · = y)) (t := Ioi i) fun j hj ↦ mem_Ioi.mpr
      (lt_of_not_ge fun hji ↦ by linarith [hf hji, (mem_filter.mp hj).2])).trans_eq
      (Fin.card_Ioi i); omega

/-! ### Proposition 2.1 (Repaired) and Counterexample -/

/-- **Proposition 2.1 (repaired)**: Every hollow ordered multiplicity list `[m₁, m₂]` of length 2
for a graph `G` of order at least `2` is hollow spectrally arbitrary. -/
theorem isHollowSpectrallyArbitrary_of_length_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (_hV : 2 ≤ Fintype.card V) {m₁ m₂ : ℕ} (hm : [m₁, m₂] ∈ hollowOrderedMultiplicityLists G) :
    IsHollowSpectrallyArbitrary G [m₁, m₂] := by
  rw [isHollowSpectrallyArbitrary_iff]; refine ⟨hm, fun μ hlen hpair hsum ↦ ?_⟩
  obtain ⟨μ₁, μ₂, rfl⟩ := exists_pair_of_length_eq_two μ hlen
  obtain ⟨A', hA', hm'⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hm
  obtain ⟨hm₁_p, hm₂_p, _, μ'₁, μ'₂, hμ'₁_n, _, htrace', _, hspec'⟩ :=
    two_eigenvalues_of_oml hA' hm'
  have htr : (m₁ : ℝ) * μ₁ + (m₂ : ℝ) * μ₂ = 0 := by simpa [add_zero] using hsum
  have hm₂_c : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂_p
  have hμ₁_n : μ₁ < 0 := by
    have := (List.pairwise_cons.mp hpair).1 μ₂ (by simp)
    have : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁_p; nlinarith
  let c : ℝ := μ₁ / μ'₁; have hc₁ : c * μ'₁ = μ₁ := div_mul_cancel₀ μ₁ hμ'₁_n.ne
  have hc₂ : c * μ'₂ = μ₂ :=
    mul_left_cancel₀ hm₂_c.ne' (by linear_combination c * htrace' - htr - (m₁ : ℝ) * hc₁)
  refine ⟨c • A', smul_mem_hollowSymmPattern G ℝ (div_ne_zero hμ₁_n.ne hμ'₁_n.ne) hA', ?_⟩
  rw [symmSpectrum_smul (hollow_isSymm hA') c, hspec', Multiset.map_add, Multiset.map_replicate,
    Multiset.map_replicate, hc₁, hc₂]; simp [← Multiset.coe_add, Multiset.coe_replicate]

/-- No matrix in `hollowSymmPattern (⊤ : SimpleGraph (Fin 4)) ℝ` realizes `[2, 2]`. -/
theorem not_mem_hollowOrderedMultiplicityLists_top_fin_four_two_two :
    [2, 2] ∉ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin 4)) := by
  rintro hmem; obtain ⟨B, hB, hm⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hmem
  obtain ⟨_, _, _, μ₁, μ₂, _, _, htrace, _, hspec⟩ := two_eigenvalues_of_oml hB hm
  have hμ_eq : μ₂ = -μ₁ := by norm_num at htrace; linarith
  have hsym := hollow_isSymm hB; have hoff := (mem_hollowSymmPattern_top_iff ℝ).mp hB |>.2.2
  have hB2 : (B ^ 2).IsSymm := by rw [Matrix.IsSymm, sq, transpose_mul, hsym.eq]
  have hsq : B ^ 2 = (μ₂ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := sub_eq_zero.mp
    (eq_zero_of_rank_eq_zero (by
      rw [rank_eq_countP_symmSpectrum_ne_zero (hB2.sub (isSymm_one.smul _)),
        symmSpectrum_sub_smul_one hB2, symmSpectrum_sq hsym, Multiset.countP_eq_zero]
      rintro x hx; obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hy; rcases Multiset.mem_add.mp (hspec ▸ hν)
        with h | h <;> simp [(Multiset.mem_replicate.mp h).2, hμ_eq]))
  have h0k (k : Fin 4) (hk : 0 ≠ k) : (B ^ 2) 0 k = 0 := by rw [hsq]; simp [hk]
  have h01 := h0k 1 (by decide); have h02 := h0k 2 (by decide); have h03 := h0k 3 (by decide)
  rw [sq, Matrix.mul_apply, Fin.sum_univ_four] at h01 h02 h03
  simp only [isHollow_iff.mp (hollow_isHollow hB), zero_mul, mul_zero, zero_add, add_zero,
    hsym.apply 1 2, hsym.apply 1 3, hsym.apply 2 3] at h01 h02 h03
  exact mul_ne_zero (mul_ne_zero (hoff 0 1 (by decide)) (hoff 0 2 (by decide)))
    (hoff 1 2 (by decide)) (by linear_combination (B 0 1 * h01 + B 0 2 * h02 - B 0 3 * h03) / 2)

/-- Explicit counterexample to un-repaired Proposition 2.1 on `⊤ : SimpleGraph (Fin 4)`. -/
theorem prop_2_1_counterexample_completeGraph_four :
    [2, 2] ∈ orderedMultiplicityLists (⊤ : SimpleGraph (Fin 4)) ∧
      [2, 2] ∉ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin 4)) ∧
      ¬ IsHollowSpectrallyArbitrary (⊤ : SimpleGraph (Fin 4)) [2, 2] := by
  have hnot := not_mem_hollowOrderedMultiplicityLists_top_fin_four_two_two
  refine ⟨?_, hnot, fun h ↦ hnot ((isHollowSpectrallyArbitrary_iff).mp h).1⟩
  let H : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 1, -1; 1, 1, -1, 1; 1, -1, -1, -1; -1, 1, -1, -1]
  have hH_sym : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH_sq : H ^ 2 = (4 : ℝ) • 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [H, mul_apply, Fin.sum_univ_four]
  have hmem_pm (μ : ℝ) (hμ : μ ∈ symmSpectrum H) : μ = -2 ∨ μ = 2 := by
    have hsq := (symmSpectrum_sq hH_sym) ▸ Multiset.mem_map.mpr ⟨μ, hμ, rfl⟩
    rw [hH_sq, symmSpectrum_smul isSymm_one 4, symmSpectrum_one, Fintype.card_fin] at hsq
    simp only [Multiset.map_replicate, Multiset.mem_replicate] at hsq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith [hsq.2] : μ ^ 2 = 2 ^ 2)).symm
  let a := (symmSpectrum H).count (-2 : ℝ); let b := (symmSpectrum H).count (2 : ℝ)
  have hsp : symmSpectrum H = Multiset.replicate a (-2 : ℝ) + Multiset.replicate b 2 := by
    ext x; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    rcases eq_or_ne (-2 : ℝ) x with rfl | h1; · norm_num [a]
    rcases eq_or_ne (2 : ℝ) x with rfl | h2; · norm_num [b]
    simp [h1, h2, Multiset.count_eq_zero.mpr fun hm ↦ (hmem_pm x hm).elim h1.symm h2.symm]
  have ha : (a : ℝ) + b = 4 := by exact_mod_cast (by simpa [hsp] using card_symmSpectrum hH_sym)
  have hb : -((a : ℝ) * 2) + b * 2 = 0 := by
    simpa [show H.trace = 0 by norm_num [H, trace, Fin.sum_univ_four], hsp] using
      sum_symmSpectrum hH_sym
  rw [show a = 2 by exact_mod_cast (by linarith : (a : ℝ) = 2),
    show b = 2 by exact_mod_cast (by linarith : (b : ℝ) = 2)] at hsp
  exact mem_orderedMultiplicityLists_iff.mpr ⟨H, (mem_symmPattern_top_iff ℝ).mpr ⟨hH_sym,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [H]⟩,
    oml_eq_two_of_replicate (by norm_num) 2 2 (by norm_num) (by norm_num) hsp⟩

/-! ### Example 2.2, Remark 2.3, and Observation 2.5 (parts 1 & 2) -/

/-- The spectrum of `(⊤ : SimpleGraph (Fin n)).adjMatrix ℝ` (`n ≥ 1`) consists of `-1` with
multiplicity `n - 1` and `n - 1` with multiplicity `1`. -/
theorem symmSpectrum_adjMatrix_top {n : ℕ} (hn : 1 ≤ n) :
    symmSpectrum ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) =
      Multiset.replicate (n - 1) (-1) + {((n : ℝ) - 1)} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [symmSpectrum_eq_charpoly_roots, charpoly_adjMatrix_top ℝ, Fintype.card_fin,
    show ((n - 1 : ℕ) : ℝ[X]) = C ((n : ℝ) - 1) by simp [Nat.cast_sub hn],
    show (X + 1 : ℝ[X]) = X - C (-1 : ℝ) by simp,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (X_sub_C_ne_zero _))),
    roots_X_sub_C, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton, add_comm]

/-- For `n ≥ 2`, `[n - 1, 1] ∈ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin n))`. -/
theorem pred_one_mem_hollowOrderedMultiplicityLists_top {n : ℕ} (hn : 2 ≤ n) :
    [n - 1, 1] ∈ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin n)) :=
  mem_hollowOrderedMultiplicityLists_iff.mpr ⟨(⊤ : SimpleGraph (Fin n)).adjMatrix ℝ,
    adjMatrix_mem_hollowSymmPattern _ ℝ, oml_eq_two_of_replicate (μ₁ := -1) (μ₂ := (n : ℝ) - 1)
      (by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith) (n - 1) 1 (by omega)
      zero_lt_one (by rw [symmSpectrum_adjMatrix_top (by omega), Multiset.replicate_one])⟩

/-- For `n ≥ 2`, `[1, n - 1] ∈ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin n))`. -/
theorem one_pred_mem_hollowOrderedMultiplicityLists_top {n : ℕ} (hn : 2 ≤ n) :
    [1, n - 1] ∈ hollowOrderedMultiplicityLists (⊤ : SimpleGraph (Fin n)) := by
  simpa using reverse_mem_hollowOrderedMultiplicityLists
    (pred_one_mem_hollowOrderedMultiplicityLists_top hn)

/-- For `n ≥ 2`, `[n - 1, 1]` is hollow spectrally arbitrary for `⊤ : SimpleGraph (Fin n)`. -/
theorem isHollowSpectrallyArbitrary_top_pred_one {n : ℕ} (hn : 2 ≤ n) :
    IsHollowSpectrallyArbitrary (⊤ : SimpleGraph (Fin n)) [n - 1, 1] :=
  isHollowSpectrallyArbitrary_of_length_two (by simpa using hn)
    (pred_one_mem_hollowOrderedMultiplicityLists_top hn)

/-- For `n ≥ 2`, `[1, n - 1]` is hollow spectrally arbitrary for `⊤ : SimpleGraph (Fin n)`. -/
theorem isHollowSpectrallyArbitrary_top_one_pred {n : ℕ} (hn : 2 ≤ n) :
    IsHollowSpectrallyArbitrary (⊤ : SimpleGraph (Fin n)) [1, n - 1] :=
  isHollowSpectrallyArbitrary_of_length_two (by simpa using hn)
    (one_pred_mem_hollowOrderedMultiplicityLists_top hn)

private lemma distinctEigenvalueCount_zero (V : Type*) [Fintype V] [Nonempty V] :
    distinctEigenvalueCount (0 : Matrix V V ℝ) = 1 := by
  rw [distinctEigenvalueCount_def, symmSpectrum_zero, Multiset.toFinset_replicate,
    ite_eq_right_iff.mpr fun h ↦ absurd h Fintype.card_ne_zero, card_singleton]

/-- **Observation 2.5 (part 1)**: For any nonempty finite graph `G`,
`minDistinctEigenvalues G = 1` if and only if `G = ⊥`. -/
theorem minDistinctEigenvalues_eq_one_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} : minDistinctEigenvalues G = 1 ↔ G = ⊥ := by
  refine ⟨fun hq ↦ ?_, fun h ↦ h ▸ le_antisymm ((minDistinctEigenvalues_le
    (hollowSymmPattern_subset_symmPattern _ ℝ ((mem_hollowSymmPattern_bot_iff ℝ).mpr
      rfl))).trans_eq (distinctEigenvalueCount_zero V)) (minDistinctEigenvalues_pos _)⟩
  obtain ⟨A, hA, hAq⟩ := exists_mem_symmPattern_distinctEigenvalueCount_eq G
  rw [hq, distinctEigenvalueCount_def] at hAq; obtain ⟨μ, hset⟩ := card_eq_one.mp hAq
  classical
  have heig : eigenvalueMultiplicity A μ = Fintype.card V := by
    rw [eigenvalueMultiplicity_def, ← card_symmSpectrum hA.1, Multiset.count_eq_card]
    exact fun x hx ↦ (mem_singleton.mp (hset ▸ Multiset.mem_toFinset.mpr hx)).symm
  have hA_eq : A = μ • 1 := sub_eq_zero.mp (eq_zero_of_rank_eq_zero (by
    have := (A - μ • (1 : Matrix V V ℝ)).rank_le_card_width
    rw [eigenvalueMultiplicity_eq_sub_rank hA.1 μ] at heig; omega))
  exact eq_bot_iff_forall_not_adj.mpr fun i j hadj ↦
    ((hA.2 i j (G.ne_of_adj hadj)).mpr hadj) (by rw [hA_eq]; simp [G.ne_of_adj hadj])

/-- **Observation 2.5 (part 2)**: For any nonempty finite graph `G`,
`minHollowDistinctEigenvalues G = 1` if and only if `G = ⊥`. -/
theorem minHollowDistinctEigenvalues_eq_one_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} : minHollowDistinctEigenvalues G = 1 ↔ G = ⊥ := by
  refine ⟨fun hq ↦ minDistinctEigenvalues_eq_one_iff.mp (le_antisymm
    ((minDistinctEigenvalues_le_minHollowDistinctEigenvalues G).trans_eq hq)
    (minDistinctEigenvalues_pos G)), fun h ↦ h ▸ le_antisymm ((minHollowDistinctEigenvalues_le
      ((mem_hollowSymmPattern_bot_iff ℝ).mpr rfl)).trans_eq (distinctEigenvalueCount_zero V))
      (minHollowDistinctEigenvalues_pos _)⟩

private lemma minHollowDistinctEigenvalues_eq_two {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (hne : H ≠ ⊥) (hle : minHollowDistinctEigenvalues H ≤ 2) :
    minHollowDistinctEigenvalues H = 2 := by
  have := minHollowDistinctEigenvalues_pos H
  have := mt minHollowDistinctEigenvalues_eq_one_iff.mp hne; omega

/-- **Example 2.2**: For `n ≥ 2`, `minHollowDistinctEigenvalues (⊤ : SimpleGraph (Fin n)) = 2`. -/
theorem minHollowDistinctEigenvalues_top {n : ℕ} (hn : 2 ≤ n) :
    minHollowDistinctEigenvalues (⊤ : SimpleGraph (Fin n)) = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨A, hA, hm⟩ :=
    mem_hollowOrderedMultiplicityLists_iff.mp (pred_one_mem_hollowOrderedMultiplicityLists_top hn)
  exact minHollowDistinctEigenvalues_eq_two (fun h ↦ by simpa [h] using (show
    (⊤ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ from by simp [Fin.ext_iff]))
    ((minHollowDistinctEigenvalues_le hA).trans_eq (by
      rw [← length_orderedMultiplicityList, hm]; rfl))

/-- **Example 2.2 & Remark 4.5 (`\label{Kn-q0-mr0}`)**: For `n ≥ 2`,
`maxHollowMultiplicity (⊤ : SimpleGraph (Fin n)) = n - 1`. -/
theorem maxHollowMultiplicity_top {n : ℕ} (hn : 2 ≤ n) :
    maxHollowMultiplicity (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  refine le_antisymm (maxHollowMultiplicity_le_iff.mpr fun A hA μ ↦ ?_) ?_
  · have hle := eigenvalueMultiplicity_le_card (hollow_isSymm hA) μ
    rw [Fintype.card_fin] at hle
    by_contra hgt
    have heig : eigenvalueMultiplicity A μ = n := by omega
    have hA_eq : A = μ • 1 := sub_eq_zero.mp (eq_zero_of_rank_eq_zero (by
      have := (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank_le_card_width
      rw [eigenvalueMultiplicity_eq_sub_rank (hollow_isSymm hA) μ, Fintype.card_fin] at heig
      omega))
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact ((hollow_offDiag hA hne).mpr (by simp))
      (by simpa [hne] using congrFun (congrFun hA_eq ⟨0, by omega⟩) ⟨1, by omega⟩)
  · have hspec := symmSpectrum_adjMatrix_top (n := n) (by omega)
    have hne : (-1 : ℝ) ≠ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    have hmult : eigenvalueMultiplicity ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) (-1) = n - 1 := by
      rw [eigenvalueMultiplicity_def, hspec, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_singleton]
      simp [hne]
    rw [← hmult]
    exact eigenvalueMultiplicity_le_maxHollowMultiplicity (adjMatrix_mem_hollowSymmPattern _ ℝ) (-1)

/-- **Remark 2.3**: The realizable hollow spectra of `G₁ ⊕g G₂` are precisely the multiset sums
`symmSpectrum A₁ + symmSpectrum A₂` for `A₁ ∈ hollowSymmPattern G₁ ℝ`,
`A₂ ∈ hollowSymmPattern G₂ ℝ`. -/
theorem exists_mem_hollowSymmPattern_sum_symmSpectrum_eq_iff {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {S : Multiset ℝ} :
    (∃ A ∈ hollowSymmPattern (G₁ ⊕g G₂) ℝ, symmSpectrum A = S) ↔
      ∃ A₁ ∈ hollowSymmPattern G₁ ℝ, ∃ A₂ ∈ hollowSymmPattern G₂ ℝ,
        symmSpectrum A₁ + symmSpectrum A₂ = S :=
  ⟨fun ⟨_, hA, hS⟩ ↦ let ⟨A₁, A₂, h₁, h₂, h⟩ := mem_hollowSymmPattern_sum_iff.mp hA
    ⟨A₁, h₁, A₂, h₂, by rw [← hS, h, symmSpectrum_fromBlocks_zero]⟩,
   fun ⟨A₁, h₁, A₂, h₂, h⟩ ↦ ⟨fromBlocks A₁ 0 0 A₂,
     mem_hollowSymmPattern_sum_iff.mpr ⟨A₁, A₂, h₁, h₂, rfl⟩,
     (symmSpectrum_fromBlocks_zero A₁ A₂).trans h⟩⟩

/-! ### Lemma 2.4 and Observation 2.5 (part 3) -/

/-- **Lemma 2.4**: If `G` is a nonempty finite graph with no isolated vertices, then there exists
`B ∈ hollowSymmPattern G ℝ` whose smallest eigenvalue `-1` has multiplicity
`maxPosSemidefNullity G`, so
`(orderedMultiplicityList B).head? = some (maxPosSemidefNullity G)`. -/
theorem exists_mem_hollowSymmPattern_head_orderedMultiplicityList_eq_maxPosSemidefNullity
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ B ∈ hollowSymmPattern G ℝ,
      eigenvalueMultiplicity B (-1) = maxPosSemidefNullity G ∧
        (orderedMultiplicityList B).head? = some (maxPosSemidefNullity G) := by
  classical
  obtain ⟨A, hA, hpsd, hrank⟩ := exists_mem_symmPattern_posSemidef_nullity_eq G
  have hdiag_pos (v : V) : 0 < A v v := lt_of_le_of_ne hpsd.diag_nonneg fun h0 ↦ by
    obtain ⟨w, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hnoiso v)
    have hAvw : A v w ≠ 0 := (hA.2 v w (G.ne_of_adj hadj)).mpr hadj
    let x : V → ℝ := -(A w w + 1) • Pi.single v 1 + (2 * A v w) • Pi.single w 1
    have hnn := hpsd.dotProduct_mulVec_nonneg x; rw [star_trivial] at hnn
    have hbil (u z : V) : Pi.single u (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single z (1 : ℝ)) = A u z := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have : x ⬝ᵥ (A *ᵥ x) = -(4 * A v w ^ 2) := by
      simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, neg_smul, dotProduct_neg, neg_dotProduct,
        Matrix.mulVec_neg, hbil, ← h0, hA.1.apply v w]; ring
    nlinarith [sq_pos_of_ne_zero hAvw]
  let d : V → ℝ := fun v ↦ (Real.sqrt (A v v))⁻¹; let D := Matrix.diagonal d
  let A' := D * A * D; let B := A' - (1 : ℝ) • 1
  have hd_pos (v : V) : 0 < d v := inv_pos.mpr (Real.sqrt_pos.mpr (hdiag_pos v))
  have hA'_sym : A'.IsSymm := by
    simp [A', D, Matrix.IsSymm, (isSymm_diagonal d).eq, hA.1.eq, Matrix.mul_assoc]
  have hB_mem : B ∈ hollowSymmPattern G ℝ := by
    rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff, isHollow_iff]
    refine ⟨⟨hA'_sym.sub (isSymm_one.smul 1), fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
    · simp only [B, A', D, one_smul, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero,
        Matrix.mul_diagonal, Matrix.diagonal_mul, mul_ne_zero_iff]
      exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ (hA.2 i j hij).mp h,
        fun hadj ↦ ⟨⟨(hd_pos i).ne', (hA.2 i j hij).mpr hadj⟩, (hd_pos j).ne'⟩⟩
    · simp [B, A', D, one_smul, Matrix.sub_apply, show d i * A i i * d i = 1 by
        dsimp [d]; field_simp [(Real.sqrt_pos.mpr (hdiag_pos i)).ne']
        exact (Real.sq_sqrt (hdiag_pos i).le).symm]
  have hA'_psd : A'.PosSemidef := (by rw [conjTranspose_eq_transpose_of_trivial,
    (isSymm_diagonal d).eq] : Dᴴ * A * D = A') ▸ hpsd.conjTranspose_mul_mul_same D
  have hD_det : IsUnit D.det :=
    IsUnit.mk0 _ (by rw [det_diagonal]; exact prod_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne')
  have hB_mult : eigenvalueMultiplicity B (-1) = maxPosSemidefNullity G := by
    rw [show (-1 : ℝ) = 0 - 1 by ring, eigenvalueMultiplicity_sub_smul_one hA'_sym 1 0,
      eigenvalueMultiplicity_zero hA'_sym, show A'.rank = A.rank from
        (rank_mul_eq_left_of_isUnit_det _ _ hD_det).trans
          (rank_mul_eq_right_of_isUnit_det _ _ hD_det), hrank]
  have hneg1_mem : (-1 : ℝ) ∈ distinctEigenvalues B := by
    have hL := G.lapMatrix_mem_symmPattern ℝ
    have h0 := eigenvalueMultiplicity_pos_iff.mpr ((mem_symmSpectrum_iff hL.1 (μ := 0)).mpr
      ⟨1, fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary V)),
        by simpa using G.lapMatrix_mulVec_one_eq_zero ℝ⟩)
    rw [eigenvalueMultiplicity_zero hL.1] at h0
    rw [mem_distinctEigenvalues_iff, ← eigenvalueMultiplicity_pos_iff, hB_mult]
    exact h0.trans_le (sub_rank_le_maxPosSemidefNullity hL (posSemidef_lapMatrix ℝ G))
  refine ⟨B, hB_mem, hB_mult, ?_⟩
  rcases hd : distinctEigenvalues B with _ | ⟨x, xs⟩
  · simp [hd] at hneg1_mem
  · have hx_le : x ≤ -1 := (List.mem_cons.mp (hd ▸ hneg1_mem)).elim (·.symm.le) fun hm ↦
      ((List.pairwise_cons.mp (hd ▸ pairwise_lt_distinctEigenvalues B)).1 (-1) hm).le
    have hx_ge : -1 ≤ x := by
      have hm := mem_distinctEigenvalues_iff.mp (hd ▸ List.mem_cons_self)
      rw [symmSpectrum_sub_smul_one hA'_sym 1, symmSpectrum_eq_map_eigenvalues hA'_sym] at hm
      obtain ⟨_, hν, rfl⟩ := Multiset.mem_map.mp hm
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hν; linarith [hA'_psd.eigenvalues_nonneg i]
    rw [orderedMultiplicityList_def, List.head?_map, hd]; simp [le_antisymm hx_le hx_ge, hB_mult]

/-- **Observation 2.5 (part 3)**:
`Fintype.card V ≤ minHollowDistinctEigenvalues G * maxHollowMultiplicity G`. -/
theorem card_le_minHollowDistinctEigenvalues_mul_maxHollowMultiplicity {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    Fintype.card V ≤ minHollowDistinctEigenvalues G * maxHollowMultiplicity G := by
  obtain ⟨A, hA, hq⟩ := exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq G
  have hle : ∀ l : List ℕ, (∀ k ∈ l, k ≤ maxHollowMultiplicity G) →
      l.sum ≤ l.length * maxHollowMultiplicity G := List.rec (by simp) fun x xs ih hl ↦ by
    have := hl x (by simp); have := ih fun y hy ↦ hl y (by simp [hy]); simp [Nat.add_mul]; omega
  simpa [sum_orderedMultiplicityList (hollow_isSymm hA), length_orderedMultiplicityList, hq] using
    hle (orderedMultiplicityList A) fun k hk ↦ by
      obtain ⟨μ, _, rfl⟩ := List.mem_map.mp (orderedMultiplicityList_def A ▸ hk)
      exact eigenvalueMultiplicity_le_maxHollowMultiplicity hA μ

/-! ### Propositions 2.6, 2.7, and 2.8 -/

private lemma distinctEigenvalueCount_le_three_of_subset {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {a b c : ℝ} (hsub : ∀ x ∈ symmSpectrum A, x = a ∨ x = b ∨ x = c) :
    distinctEigenvalueCount A ≤ 3 := by
  rw [distinctEigenvalueCount_def]
  exact (card_le_card (t := ({a, b, c} : Finset ℝ)) fun x hx ↦ by
    rcases hsub x (Multiset.mem_toFinset.mp hx) with rfl | rfl | rfl <;> simp).trans card_le_three

private lemma distinctEigenvalueCount_three_of_neg_zero_pos {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {μ₁ μ₂ : ℝ} (h1 : μ₁ ∈ symmSpectrum A) (h1n : μ₁ < 0)
    (h0 : (0 : ℝ) ∈ symmSpectrum A) (h2 : μ₂ ∈ symmSpectrum A) (h2p : 0 < μ₂) :
    3 ≤ distinctEigenvalueCount A := by
  rw [distinctEigenvalueCount_def]
  exact (card_eq_three.mpr ⟨μ₁, 0, μ₂, h1n.ne, (h1n.trans h2p).ne, h2p.ne, rfl⟩).symm.trans_le
    (card_le_card (by simp [insert_subset_iff, h1, h0, h2]))

private lemma distinctEigenvalues_fromBlocks_le {V W : Type*} [Fintype V] [Fintype W]
    (A₁ : Matrix V V ℝ) (A₂ : Matrix W W ℝ) :
    distinctEigenvalueCount A₁ ≤ distinctEigenvalueCount (fromBlocks A₁ 0 0 A₂) ∧
    distinctEigenvalueCount A₂ ≤ distinctEigenvalueCount (fromBlocks A₁ 0 0 A₂) ∧
    (distinctEigenvalueCount (fromBlocks A₁ 0 0 A₂) ≤ distinctEigenvalueCount A₁ →
      distinctEigenvalueCount (fromBlocks A₁ 0 0 A₂) ≤ distinctEigenvalueCount A₂ →
      distinctEigenvalues A₂ = distinctEigenvalues A₁) := by
  simp only [distinctEigenvalueCount_def, distinctEigenvalues_def, symmSpectrum_fromBlocks_zero,
    Multiset.toFinset_add]
  exact ⟨card_le_card subset_union_left, card_le_card subset_union_right, fun h1 h2 ↦
    by rw [eq_of_subset_of_card_le subset_union_right h2,
      ← eq_of_subset_of_card_le subset_union_left h1]⟩

/-- **Proposition 2.6**: If `r` is not a multiple of `3`, then
`minHollowDistinctEigenvalues ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin r))) = 3`. -/
theorem minHollowDistinctEigenvalues_sum_top_three_top {r : ℕ} (hr : ¬ 3 ∣ r) :
    minHollowDistinctEigenvalues
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin r))) = 3 := by
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h ↦ hr ⟨0, by simp [h]⟩
  refine le_antisymm ?_ (le_minHollowDistinctEigenvalues_iff.mpr fun _ hA ↦ ?_)
  · let A₃ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
    have hA₃ := adjMatrix_mem_hollowSymmPattern (⊤ : SimpleGraph (Fin 3)) ℝ
    have hsp3 : symmSpectrum A₃ = Multiset.replicate 2 (-1) + {2} := by
      rw [symmSpectrum_adjMatrix_top (n := 3) (by norm_num)]; norm_num
    rcases Nat.eq_or_lt_of_le hr_pos with rfl | hr2
    · refine (minHollowDistinctEigenvalues_le (mem_hollowSymmPattern_sum_iff.mpr ⟨A₃, 0, hA₃,
        by rw [Subsingleton.elim (⊤ : SimpleGraph (Fin 1)) ⊥, mem_hollowSymmPattern_bot_iff],
        rfl⟩)).trans (distinctEigenvalueCount_le_three_of_subset (a := -1) (b := 0) (c := 2)
        fun x hx ↦ by
          rw [symmSpectrum_fromBlocks_zero, hsp3, symmSpectrum_zero] at hx; simp at hx; tauto)
    · let c : ℝ := 2 / ((r : ℝ) - 1); have : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr2
      have hspr : symmSpectrum (c • (⊤ : SimpleGraph (Fin r)).adjMatrix ℝ) =
          Multiset.replicate (r - 1) (-c) + {2} := by
        rw [symmSpectrum_smul (isSymm_adjMatrix _) c, symmSpectrum_adjMatrix_top (by omega)]
        simp [c, div_mul_cancel₀ _ (show (r : ℝ) - 1 ≠ 0 by linarith)]
      refine (minHollowDistinctEigenvalues_le (mem_hollowSymmPattern_sum_iff.mpr ⟨A₃, c • _, hA₃,
        smul_mem_hollowSymmPattern _ ℝ (div_ne_zero (by norm_num) (by linarith))
          (adjMatrix_mem_hollowSymmPattern _ ℝ), rfl⟩)).trans
        (distinctEigenvalueCount_le_three_of_subset (a := -1) (b := -c) (c := 2) fun x hx ↦ by
          rw [symmSpectrum_fromBlocks_zero, hsp3, hspr] at hx
          simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hx
          tauto)
  · obtain ⟨A₃, A_r, hA₃, hA_r, rfl⟩ := mem_hollowSymmPattern_sum_iff.mp hA
    have := (minHollowDistinctEigenvalues_top (by norm_num : 2 ≤ 3)).symm.trans_le
      (minHollowDistinctEigenvalues_le hA₃)
    obtain ⟨_, _, heq⟩ := distinctEigenvalues_fromBlocks_le A₃ A_r
    by_cases hq3 : 3 ≤ distinctEigenvalueCount A₃; · omega
    obtain ⟨m₁, m₂, hm3, _, _, hsum3⟩ := oml_length_two (hollow_isSymm hA₃) (by omega)
    obtain ⟨_, _, _, μ₁, μ₂, hμ₁_n, hμ₂_p, htrace3, hdist3, _⟩ := two_eigenvalues_of_oml hA₃ hm3
    have hmem3 {x : ℝ} (hx : x ∈ distinctEigenvalues A₃) :
        x ∈ symmSpectrum (fromBlocks A₃ 0 0 A_r) := symmSpectrum_fromBlocks_zero A₃ A_r ▸
      Multiset.mem_add.mpr (.inl (mem_distinctEigenvalues_iff.mp hx))
    rcases Nat.eq_or_lt_of_le hr_pos with rfl | hr2
    · have hA1 : A_r = 0 := (mem_hollowSymmPattern_bot_iff ℝ).mp
        (Subsingleton.elim (⊤ : SimpleGraph (Fin 1)) ⊥ ▸ hA_r)
      exact distinctEigenvalueCount_three_of_neg_zero_pos (hmem3 (hdist3 ▸ by simp)) hμ₁_n
        (symmSpectrum_fromBlocks_zero A₃ A_r ▸ Multiset.mem_add.mpr (.inr
          (by simp [hA1, symmSpectrum_zero]))) (hmem3 (hdist3 ▸ by simp)) hμ₂_p
    · have := (minHollowDistinctEigenvalues_top hr2).symm.trans_le
        (minHollowDistinctEigenvalues_le hA_r)
      by_cases hqr : 3 ≤ distinctEigenvalueCount A_r; · omega
      by_contra hnot3
      obtain ⟨k₁, k₂, hmr, _, _, hsumr⟩ := oml_length_two (hollow_isSymm hA_r) (by omega)
      obtain ⟨_, _, _, ν₁, ν₂, _, _, htracer, hdistr, _⟩ := two_eigenvalues_of_oml hA_r hmr
      obtain ⟨rfl, rfl⟩ : μ₁ = ν₁ ∧ μ₂ = ν₂ := by
        simpa [(heq (by omega) (by omega)).trans hdist3] using hdistr
      have hmk : m₁ * k₂ = m₂ * k₁ := Nat.cast_injective (R := ℝ) (by
        have hdet : ((m₁ : ℝ) * k₂ - m₂ * k₁) * μ₂ = 0 := by
          linear_combination (m₁ : ℝ) * htracer - (k₁ : ℝ) * htrace3
        have := (mul_eq_zero.mp hdet).resolve_right hμ₂_p.ne'; push_cast; linarith)
      simp only [Fintype.card_fin] at hsum3 hsumr
      rcases (by omega : m₁ = 1 ∧ m₂ = 2 ∨ m₁ = 2 ∧ m₂ = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact hr ⟨k₁, by omega⟩; exact hr ⟨k₂, by omega⟩]

/-- **Proposition 2.7**: For any finite simple graph `G`,
`minHollowDistinctEigenvalues G ≤ minHollowRank G + 1`. -/
theorem minHollowDistinctEigenvalues_le_minHollowRank_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) : minHollowDistinctEigenvalues G ≤ minHollowRank G + 1 := by
  obtain ⟨A, hA, hrank⟩ := exists_mem_hollowSymmPattern_rank_eq_minHollowRank G
  refine (minHollowDistinctEigenvalues_le hA).trans ?_
  rw [distinctEigenvalueCount_def, ← hrank,
    rank_eq_countP_symmSpectrum_ne_zero (hollow_isSymm hA)]
  refine (card_le_card (t := insert 0 ((symmSpectrum A).filter (· ≠ 0)).toFinset) fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0 <;> simp [*]).trans ?_
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((symmSpectrum A).countP_eq_card_filter (· ≠ 0) ▸ Multiset.toFinset_card_le _) 1)

/-- **Proposition 2.8**: If `G` is a nonempty-edge finite graph (`G ≠ ⊥`) with
`maxHollowRank G < Fintype.card V`, then `3 ≤ minHollowDistinctEigenvalues G`. -/
theorem three_le_minHollowDistinctEigenvalues_of_maxHollowRank_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hne : G ≠ ⊥) (hmr : maxHollowRank G < Fintype.card V) :
    3 ≤ minHollowDistinctEigenvalues G := by
  rw [le_minHollowDistinctEigenvalues_iff]; intro A hA; have hsym := hollow_isSymm hA
  have h0_mem : (0 : ℝ) ∈ symmSpectrum A := by
    have := (rank_le_maxHollowRank hA).trans_lt hmr
    rw [← eigenvalueMultiplicity_pos_iff, eigenvalueMultiplicity_zero hsym]; omega
  have hAne : A ≠ 0 := fun h0 ↦ hne (eq_bot_iff_forall_not_adj.mpr fun i j hadj ↦
    ((hollow_offDiag hA (G.ne_of_adj hadj)).mpr hadj) (by simp [h0]))
  obtain ⟨ν, hν, hν_ne⟩ : ∃ μ ∈ symmSpectrum A, μ ≠ 0 := by
    by_contra h; push Not at h
    exact hAne (eq_zero_of_rank_eq_zero (by rw [rank_eq_countP_symmSpectrum_ne_zero hsym,
      Multiset.countP_eq_zero.mpr fun x hx ↦ not_not.mpr (h x hx)]))
  have hneg_of {M : Matrix V V ℝ} (hMs : M.IsSymm) (hMh : IsHollow M) {x : ℝ}
      (hx : x ∈ symmSpectrum M) (hx0 : x ≠ 0) : ∃ y ∈ symmSpectrum M, y < 0 := by
    by_contra h; push Not at h; obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
    have hsum := sum_symmSpectrum_eq_zero_of_isHollow hMs hMh; rw [ht, Multiset.sum_cons] at hsum
    have := Multiset.sum_nonneg fun z hz ↦ h z (ht ▸ Multiset.mem_cons_of_mem hz)
    have := h x hx; exact hx0 (by linarith)
  obtain ⟨μ₁, hμ₁, hμ₁_n⟩ := hneg_of hsym (hollow_isHollow hA) hν hν_ne
  obtain ⟨μ, hμ, _⟩ := hneg_of hsym.neg (hollow_isHollow hA).neg
    (symmSpectrum_neg hsym ▸ Multiset.mem_map.mpr ⟨ν, hν, rfl⟩) (neg_ne_zero.mpr hν_ne)
  obtain ⟨μ₂, hμ₂, rfl⟩ := Multiset.mem_map.mp (symmSpectrum_neg hsym ▸ hμ)
  exact distinctEigenvalueCount_three_of_neg_zero_pos hμ₁ hμ₁_n h0_mem hμ₂ (by linarith)

/-! ### Proposition 2.9 (Repaired), Counterexample, and Corollary 2.10 -/

private lemma card_subtype_ne_eq {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {u : V | u ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype]; simp [Finset.filter_ne']

private lemma induce_ne_submatrix_symmSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = Fintype.card V)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂)
    (hspec : symmSpectrum A = Multiset.replicate a μ₁ + Multiset.replicate b μ₂) (v : V) :
    let B : Matrix {u : V | u ≠ v} {u : V | u ≠ v} ℝ := A.submatrix Subtype.val Subtype.val
    B ∈ hollowSymmPattern (G.induce {u : V | u ≠ v}) ℝ ∧
      symmSpectrum B = Multiset.replicate (a - 1) μ₁ +
        {-(((a - 1 : ℕ) : ℝ) * μ₁ + ((b - 1 : ℕ) : ℝ) * μ₂)} + Multiset.replicate (b - 1) μ₂ := by
  intro B
  have hB_mem := submatrix_mem_hollowSymmPattern hA {u : V | u ≠ v}
  have hAsym := hollow_isSymm hA; have hBsym := hollow_isSymm hB_mem
  have hA_h := isHermitian_of_isSymm hAsym; have hB_h := isHermitian_of_isSymm hBsym
  let emb : {u : V | u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hinter := Interlaces.submatrix hA_h emb; have := card_subtype_ne_eq v
  obtain ⟨hA_lo, hA_hi⟩ := monotone_fin_eq_of_map_eq_two_replicate hA_h.eigenvaluesInc_mono
    hμ hab (by rw [← symmSpectrum_eq_map_eigenvaluesInc hAsym]; exact hspec)
  have hB_eq (i) := congrFun (IsHermitian.eigenvaluesInc_congr rfl hB_h (hA_h.submatrix emb)) i
  have hB_lo (i) (hi : i.1 < a - 1) : hB_h.eigenvaluesInc i = μ₁ := (hB_eq i) ▸ le_antisymm
    ((hinter.eigenvaluesInc_le i).trans_eq (hA_lo _ (by change i.1 + _ < a; omega)))
    ((hA_lo _ (by simp only [Fin.val_castLE]; omega)).symm.trans_le (hinter.le_eigenvaluesInc i))
  have hB_hi (i) (hi : a ≤ i.1) : hB_h.eigenvaluesInc i = μ₂ := (hB_eq i) ▸ le_antisymm
    ((hinter.eigenvaluesInc_le i).trans_eq (hA_hi _ (by change a ≤ i.1 + _; omega)))
    ((hA_hi _ (by simp only [Fin.val_castLE]; omega)).symm.trans_le (hinter.le_eigenvaluesInc i))
  let e : Fin ((a - 1) + (1 + (b - 1))) ≃ Fin (Fintype.card {u : V | u ≠ v}) :=
    finCongr (by omega)
  let mid := hB_h.eigenvaluesInc (e (Fin.natAdd (a - 1) (Fin.castAdd (b - 1) 0)))
  have hmap_sum (s : Finset (Fin (Fintype.card {u : V | u ≠ v}))) (f : _ → ℝ) :
      s.val.map f = ∑ i ∈ s, ({f i} : Multiset ℝ) := Finset.induction_on s rfl fun x t hx ih ↦
    by rw [Finset.insert_val_of_notMem hx, Multiset.map_cons, Finset.sum_insert hx, ih]; rfl
  have hspec_mid : symmSpectrum B =
      Multiset.replicate (a - 1) μ₁ + {mid} + Multiset.replicate (b - 1) μ₂ := by
    rw [symmSpectrum_eq_map_eigenvaluesInc hBsym, hmap_sum, ← Equiv.sum_comp e, Fin.sum_univ_add,
      Fin.sum_univ_add, Fin.sum_univ_one]
    have h1 (i : Fin (a - 1)) :
        hB_h.eigenvaluesInc (e (Fin.castAdd (1 + (b - 1)) i)) = μ₁ := hB_lo _ (by simp [e])
    have h2 (i : Fin (b - 1)) : hB_h.eigenvaluesInc
        (e (Fin.natAdd (a - 1) (Fin.natAdd 1 i))) = μ₂ := hB_hi _ (by simp [e]; omega)
    simp only [sum_const, card_fin, Multiset.nsmul_singleton, h1, h2, mid]; abel
  have hsum := congrArg Multiset.sum hspec_mid
  rw [sum_symmSpectrum_eq_zero_of_isHollow hBsym (hollow_isHollow hB_mem)] at hsum
  simp only [Multiset.sum_add, Multiset.sum_replicate,
    Multiset.sum_singleton, nsmul_eq_mul] at hsum
  exact ⟨hB_mem, by
    rwa [show mid = -(((a - 1 : ℕ) : ℝ) * μ₁ + ((b - 1 : ℕ) : ℝ) * μ₂) by linarith] at hspec_mid⟩

/-- **Proposition 2.9 (repaired)**: For a graph `G` of order `n ≥ 4` realizing
`[r, n - r] ∈ hollowOrderedMultiplicityLists G` with `2 ≤ r ≤ n - 2`, deleting any vertex `v`
yields a matrix in `hollowSymmPattern (G.induce {u | u ≠ v}) ℝ` with spectrum
`{(-(n - r)/r)^(r-1), -(n - 2r)/r, 1^(n-r-1)}`. -/
theorem exists_mem_hollowSymmPattern_induce_ne_symmSpectrum {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hV : 4 ≤ Fintype.card V) {r : ℕ} (hr2 : 2 ≤ r)
    (hrn : r ≤ Fintype.card V - 2)
    (hm : [r, Fintype.card V - r] ∈ hollowOrderedMultiplicityLists G) (v : V) :
    ∃ B ∈ hollowSymmPattern (G.induce {u : V | u ≠ v}) ℝ,
      symmSpectrum B =
        Multiset.replicate (r - 1) (-((Fintype.card V : ℝ) - (r : ℝ)) / (r : ℝ)) +
          {(-((Fintype.card V : ℝ) - 2 * (r : ℝ)) / (r : ℝ))} +
          Multiset.replicate (Fintype.card V - r - 1) 1 := by
  let n : ℕ := Fintype.card V; let lam : ℝ := -((n : ℝ) - (r : ℝ)) / (r : ℝ)
  have hlam_lt : lam < 1 := (div_neg_of_neg_of_pos (by
    have : (r : ℝ) < n := Nat.cast_lt.mpr (by omega); linarith)
    (Nat.cast_pos.mpr (by omega))).trans zero_lt_one
  obtain ⟨A, hA, hspecA⟩ := (isHollowSpectrallyArbitrary_iff_strictMono.mp
    (isHollowSpectrallyArbitrary_of_length_two (by omega) hm)).2 ![lam, 1]
      (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hlam_lt)
      (by simp [Fin.sum_univ_two, n, lam, Nat.cast_sub (by omega : r ≤ n)]; field_simp; ring)
  obtain ⟨hB_mem, hspecB⟩ := induce_ne_submatrix_symmSpectrum hA (by omega : 1 ≤ r)
    (by omega : 1 ≤ n - r) (by omega : r + (n - r) = Fintype.card V) hlam_lt
    (by simpa [Fin.sum_univ_two, n] using hspecA) v
  exact ⟨_, hB_mem, by rwa [show -(((r - 1 : ℕ) : ℝ) * lam + ((n - r - 1 : ℕ) : ℝ) * 1) =
    -((n : ℝ) - 2 * (r : ℝ)) / (r : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      dsimp [lam]; field_simp; ring] at hspecB⟩

/-- Counterexample to un-repaired Proposition 2.9 on `⊤ : SimpleGraph (Fin 4)`. -/
theorem prop_2_9_counterexample_completeGraph_four :
    [2, 4 - 2] ∈ orderedMultiplicityLists (⊤ : SimpleGraph (Fin 4)) ∧
      ∀ B ∈ hollowSymmPattern ((⊤ : SimpleGraph (Fin 4)).induce {u : Fin 4 | u ≠ 0}) ℝ,
        symmSpectrum B ≠
          Multiset.replicate (2 - 1) (-((4 : ℝ) - (2 : ℝ)) / (2 : ℝ)) +
            {(-((4 : ℝ) - 2 * (2 : ℝ)) / (2 : ℝ))} +
            Multiset.replicate (4 - 2 - 1) 1 := by
  refine ⟨prop_2_1_counterexample_completeGraph_four.1, fun B hB hspec ↦ ?_⟩
  obtain ⟨x, hx_ne, hBx⟩ := (mem_symmSpectrum_iff (hollow_isSymm hB)).mp
    (by rw [hspec]; norm_num : (0 : ℝ) ∈ symmSpectrum B)
  rw [zero_smul] at hBx
  let u₁ : {u : Fin 4 | u ≠ 0} := ⟨1, by decide⟩; let u₂ : {u : Fin 4 | u ≠ 0} := ⟨2, by decide⟩
  let u₃ : {u : Fin 4 | u ≠ 0} := ⟨3, by decide⟩
  have hsym := hollow_isSymm hB; have hhol := isHollow_iff.mp (hollow_isHollow hB)
  have hoff {u w : {u : Fin 4 | u ≠ 0}} (huw : u ≠ w) : B u w ≠ 0 :=
    (hollow_offDiag hB huw).mpr (Subtype.coe_ne_coe.mpr huw)
  have hrow (u) : B u u₁ * x u₁ + (B u u₂ * x u₂ + B u u₃ * x u₃) = 0 := by
    have h := congrFun hBx u
    rwa [mulVec, dotProduct, show (univ : Finset _) = {u₁, u₂, u₃} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  have h1 := hrow u₁; have h2 := hrow u₂; have h3 := hrow u₃
  simp only [hhol u₁, hhol u₂, hhol u₃, zero_mul, zero_add, add_zero, hsym.apply u₁ u₂,
    hsym.apply u₁ u₃, hsym.apply u₂ u₃] at h1 h2 h3
  have hx1 : x u₁ = 0 := (mul_eq_zero.mp (show 2 * B u₁ u₂ * B u₁ u₃ * x u₁ = 0 by
    linear_combination B u₁ u₃ * h2 + B u₁ u₂ * h3 - B u₂ u₃ * h1)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (hoff (by decide))) (hoff (by decide)))
  have hx2 : x u₂ = 0 :=
    (mul_eq_zero.mp (by simpa [hx1] using h3)).resolve_left (hoff (by decide))
  have hx3 : x u₃ = 0 :=
    (mul_eq_zero.mp (by simpa [hx2] using h1)).resolve_left (hoff (by decide))
  exact hx_ne (funext fun ⟨i, hi⟩ ↦ by
    fin_cases i <;> [exact absurd rfl hi; exact hx1; exact hx2; exact hx3])

private lemma exists_induce_ne_two_eigs_of_extremal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hV : 3 ≤ Fintype.card V) {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ)
    (hext : orderedMultiplicityList A = [1, Fintype.card V - 1] ∨
      orderedMultiplicityList A = [Fintype.card V - 1, 1]) (v : V) :
    ∃ B ∈ hollowSymmPattern (G.induce {u : V | u ≠ v}) ℝ,
      distinctEigenvalueCount B = 2 ∧ ∃ μ : ℝ, μ ≠ 0 ∧
        symmSpectrum B = {-(((Fintype.card V - 2 : ℕ) : ℝ) * μ)} +
          Multiset.replicate (Fintype.card V - 2) μ := by
  obtain ⟨A', hA', hm'⟩ : ∃ A' ∈ hollowSymmPattern G ℝ,
      orderedMultiplicityList A' = [1, Fintype.card V - 1] :=
    hext.elim (fun h ↦ ⟨A, hA, h⟩) fun h ↦ ⟨-A, neg_mem_hollowSymmPattern G ℝ hA,
      by rw [orderedMultiplicityList_neg (hollow_isSymm hA), h]; simp⟩
  obtain ⟨_, _, _, μ₁, μ₂, hμ₁_n, hμ₂_p, _, _, hspecA⟩ := two_eigenvalues_of_oml hA' hm'
  obtain ⟨hB_mem, hspecB⟩ := induce_ne_submatrix_symmSpectrum hA' le_rfl
    (by omega : 1 ≤ Fintype.card V - 1) (by omega) (hμ₁_n.trans hμ₂_p) hspecA v
  simp only [Nat.sub_self, Multiset.replicate_zero, Nat.cast_zero, zero_mul, zero_add,
    show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] at hspecB
  have hneq : -(((Fintype.card V - 2 : ℕ) : ℝ) * μ₂) ≠ μ₂ := by
    have : (0 : ℝ) < ((Fintype.card V - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith
  refine ⟨_, hB_mem, ?_, μ₂, hμ₂_p.ne', hspecB⟩
  rw [distinctEigenvalueCount_def, hspecB, Multiset.toFinset_add, Multiset.toFinset_singleton,
    Multiset.toFinset_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  exact card_eq_two.mpr ⟨_, μ₂, hneq, rfl⟩

/-- **Corollary 2.10 (part 1)**: For any graph `G` of order `n ≥ 3` with
`minHollowDistinctEigenvalues G = 2` and any vertex `v`,
`minHollowDistinctEigenvalues (G.induce {u | u ≠ v}) ≤ 3`. -/
theorem minHollowDistinctEigenvalues_induce_ne_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hV : 3 ≤ Fintype.card V)
    (hq : minHollowDistinctEigenvalues G = 2) (v : V) :
    minHollowDistinctEigenvalues (G.induce {u : V | u ≠ v}) ≤ 3 := by
  obtain ⟨A, hA, hAq⟩ := exists_mem_hollowSymmPattern_distinctEigenvalueCount_eq G
  obtain ⟨r, m₂, hm, _, _, _⟩ := oml_length_two (hollow_isSymm hA) (hq ▸ hAq)
  have hm₂ : m₂ = Fintype.card V - r := by omega
  subst hm₂
  by_cases hre : r = 1 ∨ r = Fintype.card V - 1
  · obtain ⟨B, hB, hqB, _⟩ := exists_induce_ne_two_eigs_of_extremal hV hA
      (hre.imp (fun h ↦ by subst h; exact hm) fun h ↦ by rw [hm, h]; simp; omega) v
    exact (minHollowDistinctEigenvalues_le hB).trans (by omega)
  · obtain ⟨B, hB, hspecB⟩ := exists_mem_hollowSymmPattern_induce_ne_symmSpectrum
      (by omega : 4 ≤ Fintype.card V) (by omega : 2 ≤ r) (by omega : r ≤ Fintype.card V - 2)
      (mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, hm⟩) v
    refine (minHollowDistinctEigenvalues_le hB).trans (distinctEigenvalueCount_le_three_of_subset
      (a := -((Fintype.card V : ℝ) - r) / r) (b := -((Fintype.card V : ℝ) - 2 * r) / r)
      (c := 1) fun x hx ↦ ?_)
    rw [hspecB] at hx; simp only [Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_singleton] at hx; tauto

/-- **Corollary 2.10 (part 2)**: If `G` has order `n ≥ 3`, `minHollowDistinctEigenvalues G = 2`,
and `maxHollowMultiplicity G = n - 1`, then for every vertex `v`,
`minHollowDistinctEigenvalues (G.induce {u | u ≠ v}) = 2`. -/
theorem minHollowDistinctEigenvalues_induce_ne_eq_two_of_maxHollowMultiplicity {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hV : 3 ≤ Fintype.card V)
    (hq : minHollowDistinctEigenvalues G = 2)
    (hmax : maxHollowMultiplicity G = Fintype.card V - 1) (v : V) :
    minHollowDistinctEigenvalues (G.induce {u : V | u ≠ v}) = 2 := by
  obtain ⟨A, hA, μ, hmult⟩ := exists_mem_hollowSymmPattern_eigenvalueMultiplicity_eq G
  rw [hmax] at hmult; have hsym := hollow_isSymm hA
  have : 2 ≤ distinctEigenvalueCount A := hq ▸ minHollowDistinctEigenvalues_le hA
  have hsub_le : Multiset.replicate (Fintype.card V - 1) μ ≤ symmSpectrum A :=
    Multiset.le_iff_count.mpr fun x ↦ by
      rcases eq_or_ne x μ with rfl | hx
      · rw [Multiset.count_replicate_self, ← eigenvalueMultiplicity_def, hmult]
      · simp [Multiset.count_replicate, hx.symm]
  obtain ⟨ν, hν_eq⟩ := Multiset.card_eq_one.mp (by
    rw [Multiset.card_sub hsub_le, card_symmSpectrum hsym, Multiset.card_replicate]; omega)
  have hspecA : symmSpectrum A = Multiset.replicate (Fintype.card V - 1) μ + {ν} := by
    rw [← hν_eq, add_comm, Multiset.sub_add_cancel hsub_le]
  have hν_ne : ν ≠ μ := fun h ↦ by
    have hsub : (symmSpectrum A).toFinset ⊆ {μ} := fun x hx ↦ by
      rw [Multiset.mem_toFinset, hspecA, Multiset.mem_add, Multiset.mem_replicate,
        Multiset.mem_singleton] at hx; rcases hx with ⟨_, rfl⟩ | rfl <;> simp [h]
    rw [distinctEigenvalueCount_def] at *
    have := (card_le_card hsub).trans_eq (card_singleton μ); omega
  have hext : orderedMultiplicityList A = [1, Fintype.card V - 1] ∨
      orderedMultiplicityList A = [Fintype.card V - 1, 1] := (lt_or_gt_of_ne hν_ne).imp
    (fun h ↦ oml_eq_two_of_replicate h 1 (Fintype.card V - 1) zero_lt_one (by omega)
      (by rw [hspecA, add_comm, Multiset.replicate_one]))
    (fun h ↦ oml_eq_two_of_replicate h (Fintype.card V - 1) 1 (by omega) zero_lt_one
      (by rw [hspecA, Multiset.replicate_one]))
  obtain ⟨B, hB, hqB, ρ, hρ_ne, hspecB⟩ := exists_induce_ne_two_eigs_of_extremal hV hA hext v
  have : Nonempty {u : V | u ≠ v} := by rw [← Fintype.card_pos_iff, card_subtype_ne_eq]; omega
  exact minHollowDistinctEigenvalues_eq_two (fun hbot ↦ by
    rw [hbot, mem_hollowSymmPattern_bot_iff] at hB
    have hρ := hspecB ▸ Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    rw [hB, symmSpectrum_zero] at hρ; exact hρ_ne (Multiset.mem_replicate.mp hρ).2)
    ((minHollowDistinctEigenvalues_le hB).trans_eq hqB)

/-! ### Lemma 2.11, Corollary 2.12, and Corollary 2.13 -/

/-- Block spectral formula for `Matrix.fromBlocks A 1 1 (-A)` when `A` is real symmetric. -/
theorem symmSpectrum_fromBlocks_one_neg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    symmSpectrum (Matrix.fromBlocks A 1 1 (-A)) =
      (symmSpectrum A).map (fun ν ↦ -Real.sqrt (ν ^ 2 + 1)) +
        (symmSpectrum A).map (fun ν ↦ Real.sqrt (ν ^ 2 + 1)) := by
  let φ : ℝ[X] →+* ℝ[X] := eval₂RingHom C (X ^ 2)
  let X1 : Matrix V V ℝ[X] := (X : ℝ[X]) • 1; let AC := A.map C
  have hcm : (fromBlocks A 1 1 (-A)).charmatrix = fromBlocks (X1 - AC) (-1) (-1) (X1 + AC) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [X1, AC, hij]
  have hmul : (X1 - AC) * (X1 + AC) - (-1 : Matrix V V ℝ[X]) * (-1) =
      φ.mapMatrix (A ^ 2 + 1).charmatrix := by
    rw [neg_mul_neg, one_mul, show (X1 - AC) * (X1 + AC) - 1 = X1 * X1 - (AC * AC + 1) by
        rw [sub_mul, mul_add, mul_add, show X1 * AC = AC * X1 by simp [X1]]; abel,
      show X1 * X1 = (X ^ 2 : ℝ[X]) • 1 by simp [X1, smul_smul, sq],
      show AC * AC + 1 = (A ^ 2 + 1).map C by
        simp [AC, ← Matrix.map_mul, Matrix.map_add, Matrix.map_one, sq]]
    ext i j; by_cases hij : i = j <;> simp [φ, hij]
  have hA2_sym : (A ^ 2 + 1).IsSymm := by simp [Matrix.IsSymm, sq, hA.eq]
  have hmap (g : ℝ → ℝ) : (symmSpectrum A).map (fun ν ↦ X - C (g ν)) =
      ((symmSpectrum A).map g).map (X - C ·) := by rw [Multiset.map_map]; rfl
  have hA2_cp : (A ^ 2 + 1).charpoly = ((symmSpectrum A).map fun ν ↦ X - C (ν ^ 2 + 1)).prod := by
    have hsp := symmSpectrum_aeval hA (X ^ 2 + 1 : ℝ[X])
    simp only [map_add, map_pow, aeval_X, map_one, eval_add, eval_pow, eval_X, eval_one] at hsp
    rw [(isHermitian_of_isSymm hA2_sym).charpoly_eq, prod_eq_multiset_prod, hmap, ← hsp,
      symmSpectrum_eq_map_eigenvalues hA2_sym]; simp [RCLike.ofReal_real_eq_id, Multiset.map_map]
  have hfac (ν : ℝ) : φ (X - C (ν ^ 2 + 1)) =
      (X - C (-Real.sqrt (ν ^ 2 + 1))) * (X - C (Real.sqrt (ν ^ 2 + 1))) := by
    simp only [φ, map_sub, coe_eval₂RingHom, eval₂_X, eval₂_C, map_neg, sub_neg_eq_add]
    rw [← congrArg (X ^ 2 - C ·) (Real.sq_sqrt (by positivity : 0 ≤ ν ^ 2 + 1)), C_pow]; ring
  rw [symmSpectrum_eq_charpoly_roots, Matrix.charpoly, hcm,
    det_fromBlocks_of_commute_bottom (Commute.one_left _).neg_left, hmul, ← RingHom.map_det,
    ← Matrix.charpoly, hA2_cp, map_multiset_prod, Multiset.map_map, show (⇑φ ∘ fun ν ↦
      X - C (ν ^ 2 + 1)) = fun ν ↦ (X - C (-Real.sqrt (ν ^ 2 + 1))) * (X - C (Real.sqrt
      (ν ^ 2 + 1))) from funext hfac, Multiset.prod_map_mul, hmap, hmap, ← Multiset.prod_add,
    ← Multiset.map_add, roots_multiset_prod_X_sub_C]

/-- **Lemma 2.11 (general form)**: Given `A ∈ hollowSymmPattern G ℝ`, the block matrix
`[A, I; I, -A]` (reindexed to `V × Fin 2`) lies in
`hollowSymmPattern (G □ (⊤ : SimpleGraph (Fin 2))) ℝ` with origin-symmetric, zero-free spectrum
`(symmSpectrum A).map (-√(ν² + 1)) + (symmSpectrum A).map (√(ν² + 1))`. -/
theorem exists_mem_hollowSymmPattern_boxProd_top_fin_two_symmSpectrum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ) :
    ∃ B ∈ hollowSymmPattern (G □ (⊤ : SimpleGraph (Fin 2))) ℝ,
      symmSpectrum B =
        (symmSpectrum A).map (fun ν ↦ -Real.sqrt (ν ^ 2 + 1)) +
          (symmSpectrum A).map (fun ν ↦ Real.sqrt (ν ^ 2 + 1)) ∧
        symmSpectrum B = (symmSpectrum B).map Neg.neg ∧ (0 : ℝ) ∉ symmSpectrum B := by
  classical
  have hAsym := hollow_isSymm hA; have hAhol := hollow_isHollow hA
  let e : V ⊕ V ≃ V × Fin 2 := ⟨Sum.elim (·, 0) (·, 1), fun p ↦ if p.2 = 0 then .inl p.1 else
    .inr p.1, fun x ↦ by rcases x with v | v <;> simp, fun ⟨_, i⟩ ↦ by fin_cases i <;> simp⟩
  let B₀ := fromBlocks A 1 1 (-A)
  have hspecB : symmSpectrum (B₀.reindex e e) = (symmSpectrum A).map (fun ν ↦ -Real.sqrt
      (ν ^ 2 + 1)) + (symmSpectrum A).map (fun ν ↦ Real.sqrt (ν ^ 2 + 1)) :=
    (symmSpectrum_reindex e B₀).trans (symmSpectrum_fromBlocks_one_neg hAsym)
  refine ⟨B₀.reindex e e, ?_, hspecB, ?_, fun h ↦ ?_⟩
  · rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff]
    refine ⟨⟨(by ext (i | i) (j | j) <;> simp [B₀, hAsym.apply, Matrix.one_apply, eq_comm] :
      B₀.IsSymm).submatrix e.symm, fun ⟨u, i⟩ ⟨w, j⟩ hxy ↦ ?_⟩,
      (hAhol.fromBlocks 1 1 hAhol.neg).submatrix e.symm⟩
    fin_cases i <;> fin_cases j <;> first
      | simpa [B₀, e, boxProd_adj] using hollow_offDiag hA (fun h ↦ hxy (by subst h; rfl))
      | simp [B₀, e, Matrix.one_apply, boxProd_adj, eq_comm]
  · rw [hspecB, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, neg_neg]; exact add_comm _ _
  · rcases Multiset.mem_add.mp (hspecB ▸ h) with h | h <;> obtain ⟨ν, _, _⟩ :=
      Multiset.mem_map.mp h <;> linarith [Real.sqrt_pos.mpr (by positivity : 0 < ν ^ 2 + 1)]

/-- **Lemma 2.11 (explicit decomposition)**: If `A ∈ hollowSymmPattern G ℝ` has symmetric spectrum
`{-μ_k^(m_k), ..., -μ_1^(m_1), 0^(m_0), μ_1^(m_1), ..., μ_k^(m_k)}` with `0 < μ₁ < ... < μ_k`,
then there exists `B ∈ hollowSymmPattern (G □ (⊤ : SimpleGraph (Fin 2))) ℝ` realizing the
doubled square-root spectrum with `1 < √(μ₁² + 1) < ... < √(μ_k² + 1)`. -/
theorem exists_mem_hollowSymmPattern_boxProd_top_fin_two_of_decomp {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    {k : ℕ} {μ : Fin k → ℝ} (hμ_pos : ∀ i, 0 < μ i) (hμ_mono : StrictMono μ)
    {m₀ : ℕ} {m : Fin k → ℕ}
    (hspec : symmSpectrum A = Multiset.replicate m₀ 0 +
      ∑ i : Fin k, (Multiset.replicate (m i) (-μ i) + Multiset.replicate (m i) (μ i))) :
    ∃ B ∈ hollowSymmPattern (G □ (⊤ : SimpleGraph (Fin 2))) ℝ,
      symmSpectrum B = Multiset.replicate m₀ (-1) + Multiset.replicate m₀ 1 +
        ∑ i : Fin k, (Multiset.replicate (2 * m i) (-Real.sqrt (μ i ^ 2 + 1)) +
          Multiset.replicate (2 * m i) (Real.sqrt (μ i ^ 2 + 1))) ∧
        (∀ i, 1 < Real.sqrt (μ i ^ 2 + 1)) ∧ StrictMono (fun i ↦ Real.sqrt (μ i ^ 2 + 1)) := by
  obtain ⟨B, hB, hspecB, -, -⟩ := exists_mem_hollowSymmPattern_boxProd_top_fin_two_symmSpectrum hA
  have hmap (f : ℝ → ℝ) :
      (∑ i : Fin k, (Multiset.replicate (m i) (-μ i) + Multiset.replicate (m i) (μ i))).map f =
        ∑ i : Fin k, (Multiset.replicate (m i) (f (-μ i)) + Multiset.replicate (m i) (f (μ i))) :=
    by change (Multiset.mapAddMonoidHom f) _ = _; simp [Multiset.map_add, Multiset.map_replicate]
  refine ⟨B, hB, ?_, fun i ↦ Real.lt_sqrt_of_sq_lt (by have := hμ_pos i; nlinarith), fun i j hij ↦
    Real.sqrt_lt_sqrt (by positivity) (by have := hμ_pos i; have := hμ_mono hij; nlinarith)⟩
  rw [hspecB, hspec, Multiset.map_add, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_replicate, hmap, hmap, add_add_add_comm, ← sum_add_distrib]
  simp [two_mul, Multiset.replicate_add, add_add_add_comm]

private lemma distinctEigenvalueCount_boxProd_step {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {B : Matrix (V × Fin 2) (V × Fin 2) ℝ}
    (hsymA : symmSpectrum A = (symmSpectrum A).map Neg.neg)
    (hspecB : symmSpectrum B = (symmSpectrum A).map (fun ν ↦ -Real.sqrt (ν ^ 2 + 1)) +
      (symmSpectrum A).map (fun ν ↦ Real.sqrt (ν ^ 2 + 1))) :
    distinctEigenvalueCount B =
      distinctEigenvalueCount A + (if (0 : ℝ) ∈ symmSpectrum A then 1 else 0) := by
  classical
  let S := (symmSpectrum A).toFinset; let f : ℝ → ℝ := fun ν ↦ Real.sqrt (ν ^ 2 + 1)
  let S_nn := S.filter fun ν : ℝ ↦ 0 ≤ ν
  have hS_sym {ν : ℝ} (hν : ν ∈ S) : -ν ∈ S := Multiset.mem_toFinset.mpr
    (let ⟨_, _, h⟩ := Multiset.mem_map.mp (hsymA ▸ Multiset.mem_toFinset.mp hν)
    by rwa [← h, neg_neg])
  have him : ((symmSpectrum A).map f).toFinset = S_nn.image f := by
    ext y; simp only [Multiset.mem_toFinset, Multiset.mem_map, mem_image, mem_filter, S_nn, S]
    exact ⟨fun ⟨ν, hν, h⟩ ↦ (le_or_gt 0 ν).elim (fun h0 ↦ ⟨ν, ⟨hν, h0⟩, h⟩) fun _ ↦
      ⟨-ν, ⟨Multiset.mem_toFinset.mp (hS_sym (Multiset.mem_toFinset.mpr hν)), by linarith⟩,
        by simpa [f] using h⟩, fun ⟨ν, hν, h⟩ ↦ ⟨ν, hν.1, h⟩⟩
  have hf_pos {z : ℝ} (hz : z ∈ S_nn.image f) : 0 < z :=
    let ⟨_, _, h⟩ := mem_image.mp hz; h ▸ Real.sqrt_pos.mpr (by positivity)
  have hdisj : Disjoint ((S_nn.image f).image Neg.neg) (S_nn.image f) :=
    disjoint_left.mpr fun _ hN hP ↦ by
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hN; linarith [hf_pos hz, hf_pos hP]
  have hf_inj : Set.InjOn f S_nn := fun x hx y hy hxy ↦ by
    have := congrArg (· ^ 2) hxy; dsimp [f] at this
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
    nlinarith [(mem_filter.mp hx).2, (mem_filter.mp hy).2]
  have him' : (S.filter fun ν ↦ ¬ (0 : ℝ) ≤ ν).image Neg.neg = S_nn.erase 0 := by
    ext ν; simp only [mem_image, mem_filter, mem_erase, S_nn]
    exact ⟨fun ⟨x, ⟨hx, _⟩, h⟩ ↦ ⟨by linarith, h ▸ hS_sym hx, by linarith⟩,
      fun ⟨hne, hS, _⟩ ↦ ⟨-ν, ⟨hS_sym hS, fun h ↦ hne (by linarith)⟩, neg_neg ν⟩⟩
  have hS_card : S.card = S_nn.card + (S_nn.erase 0).card := by
    rw [← him', card_image_of_injective _ neg_injective, card_filter_add_card_filter_not]
  rw [distinctEigenvalueCount_def, hspecB, Multiset.toFinset_add, show ((symmSpectrum A).map
      fun ν ↦ -f ν) = ((symmSpectrum A).map f).map Neg.neg from (Multiset.map_map _ _ _).symm,
    Multiset.toFinset_map, him, card_union_of_disjoint hdisj,
    card_image_of_injective _ neg_injective, card_image_of_injOn hf_inj,
    distinctEigenvalueCount_def, hS_card]
  split_ifs with h0
  · have := card_erase_add_one (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h0, le_rfl⟩ : 0 ∈ S_nn)
    dsimp only [S_nn, S] at *; omega
  · rw [erase_eq_of_notMem fun h ↦ h0 (Multiset.mem_toFinset.mp (mem_filter.mp h).1)]
    dsimp only [S_nn, S] at *; omega

/-- **Corollary 2.12**: If `A ∈ hollowSymmPattern G ℝ` has
`distinctEigenvalueCount A = minHollowDistinctEigenvalues G` and origin-symmetric spectrum, then
there exists `B ∈ hollowSymmPattern (G □ (⊤ : SimpleGraph (Fin 2))) ℝ` with origin-symmetric,
zero-free spectrum and `distinctEigenvalueCount B = minHollowDistinctEigenvalues G + a` where
`a = 0` if `0 ∉ symmSpectrum A` and `a = 1` if `0 ∈ symmSpectrum A`. -/
theorem exists_mem_hollowSymmPattern_boxProd_top_fin_two_distinctEigenvalueCount {V : Type*}
    [Fintype V] {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    (hq : distinctEigenvalueCount A = minHollowDistinctEigenvalues G)
    (hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg) :
    ∃ B ∈ hollowSymmPattern (G □ (⊤ : SimpleGraph (Fin 2))) ℝ,
      symmSpectrum B = (symmSpectrum B).map Neg.neg ∧ (0 : ℝ) ∉ symmSpectrum B ∧
        distinctEigenvalueCount B =
          minHollowDistinctEigenvalues G + (if (0 : ℝ) ∈ symmSpectrum A then 1 else 0) :=
  let ⟨B, hB, hspecB, hsymB, h0B⟩ :=
    exists_mem_hollowSymmPattern_boxProd_top_fin_two_symmSpectrum hA
  ⟨B, hB, hsymB, h0B, by rw [distinctEigenvalueCount_boxProd_step hsym hspecB, hq]⟩

private def boxProdIsoCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    G₁ □ H₁ ≃g G₂ □ H₂ := ⟨Equiv.prodCongr e₁.toEquiv e₂.toEquiv, fun {p₁ p₂} ↦ by
  rcases p₁; rcases p₂; simp [boxProd_adj, e₁.map_rel_iff, e₂.map_rel_iff]⟩
private def hypercubeOneIsoTopFinTwo : hypercubeGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) :=
  (uniformHammingGraphTwoIsoHypercubeGraph 1).symm.trans (hammingGraphUniqueIsoTop _ _)
private def boxProdHypercubeZeroIso {V : Type*} (G : SimpleGraph V) : G ≃g G □ hypercubeGraph 0 :=
  ⟨⟨(·, default), Prod.fst, fun _ ↦ rfl, fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩,
    fun {_ _} ↦ by simp [boxProd_adj]⟩

private lemma boxProd_top_fin_two_step {U W : Type*} [Fintype U] [Fintype W]
    {G' : SimpleGraph U} {H' : SimpleGraph W} (e : G' □ (⊤ : SimpleGraph (Fin 2)) ≃g H')
    {M : Matrix U U ℝ} (hM : M ∈ hollowSymmPattern G' ℝ)
    (hM_sym : symmSpectrum M = (symmSpectrum M).map Neg.neg) :
    ∃ B ∈ hollowSymmPattern H' ℝ, symmSpectrum B = (symmSpectrum B).map Neg.neg ∧
      (0 : ℝ) ∉ symmSpectrum B ∧ distinctEigenvalueCount B =
        distinctEigenvalueCount M + (if (0 : ℝ) ∈ symmSpectrum M then 1 else 0) :=
  let ⟨B', hB', hsp', hsy', h0'⟩ :=
    exists_mem_hollowSymmPattern_boxProd_top_fin_two_symmSpectrum hM
  let hsp := symmSpectrum_reindex e.toEquiv B'
  ⟨B'.reindex e e, (reindex_mem_hollowSymmPattern_iff ℝ e).mpr hB', hsp ▸ hsy', hsp ▸ h0',
    by rw [distinctEigenvalueCount_reindex, distinctEigenvalueCount_boxProd_step hM_sym hsp']⟩

private lemma exists_mem_boxProd_hypercubeGraph_succ {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    (hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg) : ∀ k : ℕ,
    ∃ B ∈ hollowSymmPattern (G □ hypercubeGraph (k + 1)) ℝ,
      symmSpectrum B = (symmSpectrum B).map Neg.neg ∧ (0 : ℝ) ∉ symmSpectrum B ∧
        distinctEigenvalueCount B ≤
          distinctEigenvalueCount A + (if (0 : ℝ) ∈ symmSpectrum A then 1 else 0)
  | 0 =>
    let ⟨B, hB, hsymB, h0B, hqB⟩ := boxProd_top_fin_two_step
      (boxProdIsoCongr (Iso.refl (G := G)) hypercubeOneIsoTopFinTwo).symm hA hsym
    ⟨B, hB, hsymB, h0B, hqB.le⟩
  | k + 1 =>
    let ⟨Bk, hBk, hsym_Bk, h0_Bk, hq_Bk⟩ := exists_mem_boxProd_hypercubeGraph_succ hA hsym k
    let ⟨B, hB, hsymB, h0B, hqB⟩ := boxProd_top_fin_two_step
      (((boxProdIsoCongr Iso.refl hypercubeOneIsoTopFinTwo.symm).trans (boxProdAssoc G _ _)).trans
        (boxProdIsoCongr Iso.refl (hypercubeGraphAddIsoBoxProd (k + 1) 1).symm)) hBk hsym_Bk
    ⟨B, hB, hsymB, h0B, by
      simp only [h0_Bk, ite_false, add_zero] at hqB; exact hqB.trans_le hq_Bk⟩

private lemma minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_ite {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    (hq : distinctEigenvalueCount A = minHollowDistinctEigenvalues G)
    (hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg) : ∀ k : ℕ,
    minHollowDistinctEigenvalues (G □ hypercubeGraph k) ≤
      minHollowDistinctEigenvalues G + (if (0 : ℝ) ∈ symmSpectrum A then 1 else 0)
  | 0 => by rw [← minHollowDistinctEigenvalues_iso_eq (boxProdHypercubeZeroIso G)]; omega
  | k + 1 =>
    let ⟨B, hB, _, _, hle⟩ := exists_mem_boxProd_hypercubeGraph_succ hA hsym k
    (minHollowDistinctEigenvalues_le hB).trans (hq ▸ hle)

/-- **Corollary 2.13 (part 1)**: Iterating Cartesian products with `K_2`
(`G □ SimpleGraph.hypercubeGraph k`) from an optimal origin-symmetric hollow realization increases
`minHollowDistinctEigenvalues` by at most `1`. -/
theorem minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    (hq : distinctEigenvalueCount A = minHollowDistinctEigenvalues G)
    (hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg) (k : ℕ) :
    minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) ≤
      minHollowDistinctEigenvalues G + 1 :=
  (minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_ite hA hq hsym k).trans
    (by split_ifs <;> omega)

/-- **Corollary 2.13 (part 2)**: If additionally `0 ∉ symmSpectrum A`, then
`minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) ≤`
`minHollowDistinctEigenvalues G`. -/
theorem minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_of_zero_notMem {V : Type*}
    [Fintype V] {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A ∈ hollowSymmPattern G ℝ)
    (hq : distinctEigenvalueCount A = minHollowDistinctEigenvalues G)
    (hsym : symmSpectrum A = (symmSpectrum A).map Neg.neg) (h0 : (0 : ℝ) ∉ symmSpectrum A)
    (k : ℕ) :
    minHollowDistinctEigenvalues (G □ SimpleGraph.hypercubeGraph k) ≤
      minHollowDistinctEigenvalues G := by
  simpa [h0] using minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_ite hA hq hsym k

/-- **Corollary 2.13 (hypercubes)**: For every `d ≥ 1`,
`minHollowDistinctEigenvalues (SimpleGraph.hypercubeGraph d) = 2`. -/
theorem minHollowDistinctEigenvalues_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    minHollowDistinctEigenvalues (SimpleGraph.hypercubeGraph d) = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hspec₀ : symmSpectrum ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) = {(-1 : ℝ)} + {1} := by
    have h := symmSpectrum_adjMatrix_top (n := 2) (by norm_num)
    norm_num at h; simpa [Multiset.singleton_add] using h
  have hq₀ : distinctEigenvalueCount ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) =
      minHollowDistinctEigenvalues (⊤ : SimpleGraph (Fin 2)) := by
    rw [minHollowDistinctEigenvalues_top (by norm_num), distinctEigenvalueCount_def, hspec₀]
    simp [card_pair (by norm_num : (-1 : ℝ) ≠ 1)]
  have hle := (minHollowDistinctEigenvalues_boxProd_hypercubeGraph_le_of_zero_notMem
    (adjMatrix_mem_hollowSymmPattern _ ℝ) hq₀
    (by rw [hspec₀, Multiset.map_add]; simp [add_comm])
    (by rw [hspec₀, Multiset.mem_add]; norm_num) k).trans_eq
    (minHollowDistinctEigenvalues_top (by norm_num))
  have hc : hypercubeGraph (k + 1) ≃g hypercubeGraph (1 + k) := by
    rw [hypercubeGraph_eq_hammingGraph, hypercubeGraph_eq_hammingGraph]
    exact hammingGraphCongr (finCongr (by omega)) (Equiv.refl Bool)
  exact minHollowDistinctEigenvalues_eq_two (hypercubeGraph_eq_bot_iff.not.mpr (by omega))
    ((minHollowDistinctEigenvalues_iso_eq ((hc.trans (hypercubeGraphAddIsoBoxProd 1 k)).trans
      (boxProdIsoCongr hypercubeOneIsoTopFinTwo Iso.refl))).trans_le hle)

end Papers.arxiv_2202_02633

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Scott Dahlgren, Zachary Gershkoff,
   Leslie Hogben, Sara Motlaghian, Derek Young, "Inverse eigenvalue and related problems for
   hollow matrices described by graphs", arXiv:2202.02633 (v1),
   https://arxiv.org/abs/2202.02633, DOI: https://doi.org/10.13001/ela.2022.6941. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_02633.GeneralizedCycles
public import Papers.arxiv_2202_02633.BasicResults

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Tactic.FinCases

/-!
# Hollow Symmetric Matrices on Cycle Graphs

This module formalizes the cycles subsection of Section 4.1 of `arXiv:2202.02633v1`
(`main.tex`, lines 754--761) on `SimpleGraph.cycleGraph n` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Rank and nullity bounds (`n ≥ 3`)**: `sub_two_le_rank_sub_smul_one_cycleGraph`,
  `sub_two_le_rank_of_mem_hollowSymmPattern_cycleGraph`, `cycleGraph_rank_eq_of_odd`,
  `cycleGraph_minHollowRank_of_odd`, `cycleGraph_maxHollowNullity_of_odd`, and
  `zero_notMem_symmSpectrum_cycleGraph_of_odd` ($\mathrm{mr}_0(C_n) = n$, $\mathrm{M}_0(C_n) = 0$
  for odd $n \ge 3$).
- **All-ones multiplicity list (`n ≥ 3`)**:
  `replicate_one_mem_hollowOrderedMultiplicityLists_cycleGraph`
  ($(1, \dots, 1) \in \mathbf{m}_0(C_n)$).
- **Flipped adjacency matrix $F_n$**: `flippedCycleAdj`, `flippedCycleAdj_mem_hollowSymmPattern`,
  `symmSpectrum_flippedCycleAdj`, `orderedMultiplicityList_flippedCycleAdj_of_even`,
  `orderedMultiplicityList_flippedCycleAdj_of_odd`, and
  `exists_flippedCycleAdj_eigenvector_cos_pi_div_all_ne_zero`.
- **Even-cycle and general cycle invariants (`main.tex:757--760`)**:
  `cycleGraph_minHollowRank_of_even` ($\mathrm{mr}_0(C_n) = n - 2$),
  `cycleGraph_minRank_of_even` ($\mathrm{mr}(C_n) = n - 2$), `cycleGraph_maxHollowNullity_of_even`
  ($\mathrm{M}_0(C_n) = 2$), `cycleGraph_maxHollowMultiplicity` ($\mathrm{MM}_0(C_n) = 2$),
  `cycleGraph_maxMultiplicity` ($\mathrm{M}(C_n) = 2$), `cycleGraph_minHollowDistinctEigenvalues`
  ($q_0(C_n) = \lceil n / 2 \rceil$), `cycleGraph_minDistinctEigenvalues`
  ($q(C_n) = \lceil n / 2 \rceil$), and `not_isHollowSpectrallyArbitrary_cycleGraph_of_odd`
  (no hollow ordered multiplicity list is hollow spectrally arbitrary for odd $n \ge 5$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02633v1`), Section 4.1
(`Cycles`, lines 754--761).
-/

public section

namespace Papers.arxiv_2202_02633

open Finset Matrix Polynomial SimpleGraph

/-! ### 0. Shared Spectral & Trigonometric Helpers -/

private lemma hollow_isSymm {V : Type*} {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : A ∈ hollowSymmPattern G ℝ) : A.IsSymm := (mem_hollowSymmPattern_iff.mp hA).1.1

/-- Computes `symmSpectrum A` from a full family of pairwise orthogonal eigenvectors. -/
theorem symmSpectrum_of_orthogonal_eigenvectors {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (e : ι ≃ V) {A : Matrix V V ℝ} (hA : A.IsSymm) (v : ι → (V → ℝ))
    (μ d : ι → ℝ) (hd : ∀ k, 0 < d k)
    (hv_orth : ∀ j k, v j ⬝ᵥ v k = if j = k then d j else 0)
    (hv_eig : ∀ k, A *ᵥ v k = μ k • v k) :
    symmSpectrum A = Finset.univ.val.map μ := by
  classical
  let s : ι → ℝ := fun k ↦ (Real.sqrt (d k))⁻¹
  let U : Matrix V V ℝ := Matrix.of fun x y ↦ s (e.symm y) * v (e.symm y) x
  have hsq (k : ι) : s k * s k * d k = 1 := by
    have hpos := Real.sqrt_pos.mpr (hd k)
    dsimp [s]; field_simp [hpos.ne']; exact (Real.sq_sqrt (hd k).le).symm
  have hU_orth : Uᵀ * U = 1 := by
    ext y₁ y₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ x : V, Uᵀ y₁ x * U x y₂) =
        s (e.symm y₁) * s (e.symm y₂) * (v (e.symm y₁) ⬝ᵥ v (e.symm y₂)) := by
      simp only [U, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hv_orth (e.symm y₁) (e.symm y₂)]
    by_cases hy : y₁ = y₂
    · subst hy; simp only [↓reduceIte]; exact hsq (e.symm y₁)
    · simp [hy]
  have hU_diag : Uᵀ * A * U = Matrix.diagonal (μ ∘ e.symm) := by
    ext y₁ y₂
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
    have hcol (x : V) : (A * U) x y₂ = s (e.symm y₂) * (μ (e.symm y₂) * v (e.symm y₂) x) := by
      rw [Matrix.mul_apply]
      have hmul : (∑ z : V, A x z * U z y₂) = s (e.symm y₂) * (A *ᵥ v (e.symm y₂)) x := by
        simp only [U, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, hv_eig (e.symm y₂), Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ x : V, Uᵀ y₁ x * (A * U) x y₂) =
        s (e.symm y₁) * s (e.symm y₂) * μ (e.symm y₂) * (v (e.symm y₁) ⬝ᵥ v (e.symm y₂)) := by
      simp_rw [hcol, U, Matrix.transpose_apply, Matrix.of_apply, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hv_orth (e.symm y₁) (e.symm y₂)]
    by_cases hy : y₁ = y₂
    · subst hy; simp only [↓reduceIte, Function.comp_apply]
      calc s (e.symm y₁) * s (e.symm y₁) * μ (e.symm y₁) * d (e.symm y₁)
          = μ (e.symm y₁) * (s (e.symm y₁) * s (e.symm y₁) * d (e.symm y₁)) := by ring
        _ = μ (e.symm y₁) := by rw [hsq (e.symm y₁), mul_one]
    · simp [hy]
  have hconj := symmSpectrum_conj_of_orthogonal hA hU_orth
  rw [hU_diag, symmSpectrum_diagonal] at hconj
  have hperm : Finset.univ.val.map e.symm = (Finset.univ : Finset ι).val :=
    congrArg Finset.val (Finset.map_univ_equiv e.symm)
  calc symmSpectrum A
      = Finset.univ.val.map (μ ∘ e.symm) := hconj.symm
    _ = (Finset.univ.val.map e.symm).map μ := (Multiset.map_map _ _ _).symm
    _ = Finset.univ.val.map μ := by rw [hperm]

/-- If `f a = y = f b` for distinct `a ≠ b`, then `y` appears at least twice in `univ.val.map f`. -/
theorem two_le_count_map_of_ne {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} {y : β} {a b : α} (hab : a ≠ b) (ha : f a = y) (hb : f b = y) :
    2 ≤ (Finset.univ.val.map f).count y := by
  classical
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  change 2 ≤ #(Finset.univ.filter fun x ↦ y = f x)
  have hm {x : α} (hx : f x = y) : x ∈ Finset.univ.filter fun x ↦ y = f x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.symm⟩
  exact (Finset.card_pair hab).symm.trans_le
    (Finset.card_le_card (Finset.insert_subset (hm ha) (Finset.singleton_subset_iff.mpr (hm hb))))

private lemma sum_cos_sin_root_of_unity {m : ℕ} (hm : 0 < m) (r : ℤ) :
    (∑ x ∈ Finset.range m, Real.cos (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ r then (m : ℝ) else 0) ∧
    (∑ x ∈ Finset.range m, Real.sin (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) = 0) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hdvd : (m : ℤ) ∣ r
  · obtain ⟨q, rfl⟩ := hdvd
    have harg : ∀ x : ℕ, 2 * Real.pi * (((m : ℤ) * q : ℤ) : ℝ) * (x : ℝ) / (m : ℝ) =
        ((q * (x : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := fun x ↦ by push_cast; field_simp [hm_ne]
    simp only [dvd_mul_right, ↓reduceIte]
    refine ⟨?_, Finset.sum_eq_zero fun x _ ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun x _ ↦ by rw [harg x, Real.cos_int_mul_two_pi]]; simp
    · rw [harg x, show ((q * (x : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
        ((2 * (q * (x : ℤ)) : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  · simp only [hdvd, ↓reduceIte]
    set θ : ℝ := 2 * Real.pi * (r : ℝ) / (m : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hre : θ = (q : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hq; simp at him; linarith
      have hθ' : 2 * Real.pi * (r : ℝ) = 2 * Real.pi * ((m : ℝ) * (q : ℝ)) := by
        have := congrArg (· * (m : ℝ)) hre
        dsimp [θ] at this; rw [div_mul_cancel₀ _ hm_ne] at this; linarith
      exact hdvd ⟨q, by exact_mod_cast
        mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hθ'⟩
    have hsum0 : ∑ x ∈ Finset.range m, ζ ^ x = 0 := by
      have hpowm : ζ ^ m = 1 := by
        rw [← Complex.exp_nat_mul, show (m : ℂ) * ((θ : ℂ) * Complex.I) =
            (r : ℂ) * (2 * Real.pi * Complex.I) by
          have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          dsimp [θ]; push_cast; field_simp [hmC], Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hζ_ne, hpowm, sub_self, zero_div]
    have hpow : ∀ x : ℕ,
        (ζ ^ x).re = Real.cos (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) ∧
        (ζ ^ x).im = Real.sin (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) := fun x ↦ by
      rw [← Complex.exp_nat_mul, show (x : ℂ) * ((θ : ℂ) * Complex.I) =
          ((2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I by
        dsimp [θ]; push_cast; ring, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im]
      exact ⟨by ring, by ring⟩
    exact ⟨(by simpa [Complex.re_sum] using congrArg Complex.re hsum0) ▸
        Finset.sum_congr rfl fun x _ ↦ (hpow x).1.symm,
      (by simpa [Complex.im_sum] using congrArg Complex.im hsum0) ▸
        Finset.sum_congr rfl fun x _ ↦ (hpow x).2.symm⟩

/-! ### 1. Universal Rank Bounds and Odd Cycles -/

section CycleRanks

/-- For every `n ≥ 3`, `A ∈ (cycleGraph n).symmPattern ℝ`, and `μ : ℝ`, the shifted matrix
`A - μ • 1` has rank at least `n - 2`. -/
theorem sub_two_le_rank_sub_smul_one_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ (cycleGraph n).symmPattern ℝ) (μ : ℝ) :
    n - 2 ≤ (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank := by
  let f : Fin (n - 2) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
  let g : Fin (n - 2) → Fin n := fun j ↦ ⟨j.1, by omega⟩
  let B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ :=
    (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix f g
  have htri : B.IsUpperTriangular := fun i j hji ↦ by
    have hij_lt : j.1 < i.1 := hji
    have hi_lt : i.1 < n - 2 := i.isLt
    have hne : f i ≠ g j := fun heq ↦ by have := congrArg Fin.val heq; dsimp [f, g] at this; omega
    have hnadj : ¬ (cycleGraph n).Adj (f i) (g j) := by
      rw [cycleGraph_adj']
      have h1 : (f i - g j).val = i.1 + 1 - j.1 := by
        rw [Fin.val_sub]; dsimp [f, g]
        rw [show n - j.1 + (i.1 + 1) = (i.1 + 1 - j.1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (g j - f i).val = n - (i.1 + 1 - j.1) := by
        rw [Fin.val_sub]; dsimp [f, g]
        rw [show n - (i.1 + 1) + j.1 = n - (i.1 + 1 - j.1) by omega, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
    have hA0 : A (f i) (g j) = 0 := not_ne_iff.mp ((hA.2 (f i) (g j) hne).not.mpr hnadj)
    simp [B, hA0, Matrix.one_apply_ne hne]
  have hdiag : ∀ i : Fin (n - 2), B i i ≠ 0 := fun i ↦ by
    have hi_lt : i.1 < n - 2 := i.isLt
    have hne : f i ≠ g i := fun heq ↦ by have := congrArg Fin.val heq; dsimp [f, g] at this; omega
    have hadj : (cycleGraph n).Adj (f i) (g i) := by
      rw [cycleGraph_adj']; left; rw [Fin.val_sub]; dsimp [f, g]
      rw [show n - i.1 + (i.1 + 1) = 1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simpa [B, Matrix.one_apply_ne hne] using (hA.2 (f i) (g i) hne).mpr hadj
  have hdet : B.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hdiag i
  have hBrank : B.rank = n - 2 := by simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  exact hBrank ▸ Matrix.rank_submatrix_le _ f g

/-- Every hollow symmetric matrix described by `cycleGraph n` (`n ≥ 3`) has rank at least
`n - 2`. -/
theorem sub_two_le_rank_of_mem_hollowSymmPattern_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hollowSymmPattern (cycleGraph n) ℝ) :
    n - 2 ≤ A.rank := by
  simpa using sub_two_le_rank_sub_smul_one_cycleGraph hn (mem_hollowSymmPattern_iff.mp hA).1 0

private lemma cycleGraph_neighborSet_ncard' {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((cycleGraph n).neighborSet v).ncard = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [SimpleGraph.cycleGraph_degree_three_le]

private lemma eq_top_of_isGeneralizedCycle_cycleGraph_odd' {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {C : (cycleGraph n).Subgraph} (hC : IsGeneralizedCycle (cycleGraph n) C)
    (hCord : generalizedCycleOrder C = n) : C = ⊤ := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hverts : C.verts = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, ← generalizedCycleOrder_def,
      hCord]) Set.finite_univ
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n, (C.neighborSet v₀).ncard = 2 := by
    by_contra hnone; push Not at hnone
    let _ := Fintype.ofFinite C.verts
    have hsum : ∑ _ : C.verts, 1 = 2 * C.coe.edgeFinset.card := by
      refine Eq.trans (Finset.sum_congr rfl fun v _ ↦ ?_) C.coe.sum_degrees_eq_twice_card_edges
      have hd (inst : Fintype (C.coe.neighborSet v)) :
          @SimpleGraph.degree _ C.coe v inst = 1 := by
        rw [← @SimpleGraph.card_neighborSet_eq_degree _ C.coe v inst, ← Nat.card_eq_fintype_card,
          Nat.card_congr (C.coeNeighborSetEquiv v), Nat.card_coe_set_eq,
          (hC.ncard_eq_one_or_two v.2).resolve_right (hnone v.1)]
      exact (hd _).symm
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, ← generalizedCycleOrder_def, hCord] at hsum
    exact absurd (hsum ▸ even_two_mul _) (Nat.not_even_iff_odd.mpr hodd)
  have hstep : ∀ v : Fin n, (C.neighborSet v).ncard = 2 →
      C.neighborSet v = (cycleGraph n).neighborSet v ∧
        ∀ w, (cycleGraph n).Adj v w → (C.neighborSet w).ncard = 2 := fun v hv ↦ by
    have heq : C.neighborSet v = (cycleGraph n).neighborSet v := Set.eq_of_subset_of_ncard_le
      (fun _ hw ↦ C.adj_sub hw) (by rw [hv, cycleGraph_neighborSet_ncard' hn v]) (Set.toFinite _)
    exact ⟨heq, fun w hw ↦ by
      rw [← hC.ncard_eq_of_adj (show C.Adj v w by rw [← C.mem_neighborSet, heq]; exact hw), hv]⟩
  have hwalk : ∀ t : ℕ, (C.neighborSet (v₀ + ⟨t % n, Nat.mod_lt _ (by omega)⟩)).ncard = 2 := by
    intro t
    induction t with
    | zero => simpa using hv₀
    | succ t ih =>
      refine (hstep _ ih).2 _ ((cycleGraph_adj' (n := n)).mpr (Or.inr ?_))
      rw [show (⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨t % n, Nat.mod_lt _ (by omega)⟩ + 1 from Fin.ext (by simp [Fin.val_add, Nat.add_mod]),
        ← add_assoc, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  ext u w
  · simp [hverts]
  · have hu : (C.neighborSet u).ncard = 2 := by
      simpa [show (⟨(u - v₀).1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u - v₀ from
        Fin.ext (Nat.mod_eq_of_lt (u - v₀).2)] using hwalk (u - v₀).1
    exact ⟨fun h ↦ C.adj_sub h, fun h ↦ by rw [← C.mem_neighborSet, (hstep u hu).1]; exact h⟩

/-- Every `A ∈ hollowSymmPattern (cycleGraph n) ℝ` for odd `n ≥ 3` is nonsingular
(`A.rank = n`). -/
theorem cycleGraph_rank_eq_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hollowSymmPattern (cycleGraph n) ℝ) :
    A.rank = n := by
  have hd : ∀ v : Fin n, ((⊤ : (cycleGraph n).Subgraph).neighborSet v).ncard = 2 := fun v ↦ by
    rw [show (⊤ : (cycleGraph n).Subgraph).neighborSet v = (cycleGraph n).neighborSet v by
      ext; simp]
    exact cycleGraph_neighborSet_ncard' hn v
  have hge := rank_ge_of_unique_generalizedCycle (⊤ : (cycleGraph n).Subgraph)
    (isGeneralizedCycle_iff_of_finite.mpr ⟨fun v _ ↦ Or.inr (hd v),
      fun x y _ ↦ (hd x).trans (hd y).symm⟩) (by rw [generalizedCycleOrder_def]; simp)
    (fun C hC hCord ↦ eq_top_of_isGeneralizedCycle_cycleGraph_odd' hn hodd hC hCord) hA
  exact le_antisymm (by simpa using A.rank_le_card_width) hge

/-- For odd `n ≥ 3`, $\mathrm{mr}_0(C_n) = n$. -/
theorem cycleGraph_minHollowRank_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    minHollowRank (cycleGraph n) = n :=
  le_antisymm (by simpa using minHollowRank_le_card (cycleGraph n))
    (le_minHollowRank_iff.mpr fun _ hA ↦ (cycleGraph_rank_eq_of_odd hn hodd hA).ge)

/-- For odd `n ≥ 3`, $\mathrm{M}_0(C_n) = 0$. -/
theorem cycleGraph_maxHollowNullity_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    maxHollowNullity (cycleGraph n) = 0 := by
  have h := minHollowRank_add_maxHollowNullity (cycleGraph n)
  rw [cycleGraph_minHollowRank_of_odd hn hodd, Fintype.card_fin] at h; omega

/-- For odd `n ≥ 3`, `0` cannot be an eigenvalue of any `A ∈ hollowSymmPattern (cycleGraph n) ℝ`. -/
theorem zero_notMem_symmSpectrum_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hollowSymmPattern (cycleGraph n) ℝ) :
    (0 : ℝ) ∉ symmSpectrum A := by
  rw [← eigenvalueMultiplicity_eq_zero_iff, eigenvalueMultiplicity_zero (hollow_isSymm hA),
    Fintype.card_fin, cycleGraph_rank_eq_of_odd hn hodd hA, Nat.sub_self]

/-- For every `n ≥ 3`, `(1, 1, ..., 1) ∈ hollowOrderedMultiplicityLists (cycleGraph n)`. -/
theorem replicate_one_mem_hollowOrderedMultiplicityLists_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    List.replicate n 1 ∈ hollowOrderedMultiplicityLists (cycleGraph n) := by
  obtain ⟨A, hA, hm, _⟩ := exists_hollowSymmPattern_cycleGraph_simple_nonzero hn
  exact mem_hollowOrderedMultiplicityLists_iff.mpr ⟨A, hA, hm⟩

end CycleRanks

/-! ### 2. Flipped Adjacency Matrix `flippedCycleAdj` and Fourier Spectrum -/

section FlippedCycle

/-- The **flipped adjacency matrix** $F_n$ of $C_n$, obtained from `(cycleGraph n).adjMatrix ℝ`
by negating the symmetric pair `(0, n - 1)` and `(n - 1, 0)`. -/
noncomputable def flippedCycleAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = 0) then
      -((cycleGraph n).adjMatrix ℝ i j)
    else (cycleGraph n).adjMatrix ℝ i j

theorem flippedCycleAdj_def (n : ℕ) :
    flippedCycleAdj n = Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = 0) then
        -((cycleGraph n).adjMatrix ℝ i j)
      else (cycleGraph n).adjMatrix ℝ i j := by rfl

@[simp, grind =]
theorem flippedCycleAdj_apply (n : ℕ) (i j : Fin n) :
    flippedCycleAdj n i j =
      if (i.1 = 0 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = 0) then
        -((cycleGraph n).adjMatrix ℝ i j)
      else (cycleGraph n).adjMatrix ℝ i j := by rfl

theorem flippedCycleAdj_isSymm (n : ℕ) : (flippedCycleAdj n).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, flippedCycleAdj_apply, flippedCycleAdj_apply,
    (cycleGraph n).isSymm_adjMatrix.apply j i]
  by_cases h1 : (i.1 = 0 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = 0)
  · have h2 : (j.1 = 0 ∧ i.1 = n - 1) ∨ (j.1 = n - 1 ∧ i.1 = 0) := by tauto
    simp [h1, h2]
  · have h2 : ¬ ((j.1 = 0 ∧ i.1 = n - 1) ∨ (j.1 = n - 1 ∧ i.1 = 0)) := by tauto
    simp [h1, h2]

theorem flippedCycleAdj_isHollow (n : ℕ) : IsHollow (flippedCycleAdj n) := by
  rw [isHollow_iff]; intro i; rw [flippedCycleAdj_apply]; split_ifs <;> simp

theorem flippedCycleAdj_mem_hollowSymmPattern (n : ℕ) :
    flippedCycleAdj n ∈ hollowSymmPattern (cycleGraph n) ℝ := by
  rw [mem_hollowSymmPattern_iff, mem_symmPattern_iff]
  refine ⟨⟨flippedCycleAdj_isSymm n, fun i j _ ↦ ?_⟩, flippedCycleAdj_isHollow n⟩
  rw [flippedCycleAdj_apply]; split_ifs <;> simp [SimpleGraph.adjMatrix_apply]

private lemma flippedCycleAdj_mulVec_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n → ℝ)
    (v : Fin n) :
    (flippedCycleAdj n *ᵥ u) v =
      (if v.1 = 0 then -1 else (1 : ℝ)) * u (v - 1) +
        (if v.1 = n - 1 then -1 else (1 : ℝ)) * u (v + 1) := by
  have hadj0 : (cycleGraph n).Adj (0 : Fin n) ⟨n - 1, by omega⟩ := by
    rw [cycleGraph_adj']; left; rw [Fin.val_sub, Fin.val_zero]
    simp [show n - (n - 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hdiff (w : Fin n) : flippedCycleAdj n v w * u w =
      (cycleGraph n).adjMatrix ℝ v w * u w +
        (if (v.1 = 0 ∧ w.1 = n - 1) ∨ (v.1 = n - 1 ∧ w.1 = 0) then -2 * u w else 0) := by
    rw [flippedCycleAdj_apply]
    split_ifs with h
    · rcases h with ⟨h0, hl⟩ | ⟨hl, h0⟩
      · have hv : v = 0 := Fin.ext h0
        have hw : w = ⟨n - 1, by omega⟩ := Fin.ext hl
        rw [hv, hw, SimpleGraph.adjMatrix_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hadj0 h]; ring
      · have hv : v = ⟨n - 1, by omega⟩ := Fin.ext hl
        have hw : w = 0 := Fin.ext h0
        rw [hv, hw, SimpleGraph.adjMatrix_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hadj0.symm h]; ring
    · ring
  have hsum : (flippedCycleAdj n *ᵥ u) v = ((cycleGraph n).adjMatrix ℝ *ᵥ u) v +
      ∑ w : Fin n, if (v.1 = 0 ∧ w.1 = n - 1) ∨ (v.1 = n - 1 ∧ w.1 = 0) then -2 * u w else 0 := by
    simp_rw [Matrix.mulVec, dotProduct, hdiff, Finset.sum_add_distrib]
  rw [hsum, adjMatrix_mulVec_cycleGraph_apply hn]
  have h1 : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  by_cases hv0 : v.1 = 0
  · have hvl : v.1 ≠ n - 1 := by omega
    have hvsub : v - 1 = ⟨n - 1, by omega⟩ := Fin.ext (by
      rw [Fin.val_sub, h1, hv0, show n - 1 + 0 = n - 1 by omega,
        Nat.mod_eq_of_lt (by omega : n - 1 < n)])
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩
      (fun w _ hw ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (h.elim (fun p ↦ p.2) fun h' ↦ absurd h'.1 hvl)) hw)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hv0, rfl⟩) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hv0 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hvl, ← hvsub]; ring
  · by_cases hvl : v.1 = n - 1
    · have hvadd : v + 1 = ⟨0, by omega⟩ := Fin.ext (by
        rw [Fin.val_add, h1, hvl, show n - 1 + 1 = n by omega, Nat.mod_self])
      rw [Finset.sum_eq_single ⟨0, by omega⟩
        (fun w _ hw ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (Fin.ext (h.elim (fun h' ↦ absurd h'.1 hv0) (fun p ↦ p.2))) hw)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hvl, rfl⟩) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hv0,
        ite_eq_left_iff.mpr fun h ↦ absurd hvl h, ← hvadd]; ring
    · rw [Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by
        rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hv0 h'; exact hvl h'])]
      rw [add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hv0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hvl]; ring

private noncomputable def flipCosVec (n j : ℕ) (v : Fin n) : ℝ :=
  Real.cos (Real.pi * (2 * (j : ℝ) + 1) * (v.1 : ℝ) / (n : ℝ))

private noncomputable def flipSinVec (n j : ℕ) (v : Fin n) : ℝ :=
  Real.sin (Real.pi * (2 * (j : ℝ) + 1) * (v.1 : ℝ) / (n : ℝ))

private lemma cos_sin_add_odd_pi (x : ℝ) (j : ℕ) :
    Real.cos (x + ((2 * j + 1 : ℕ) : ℝ) * Real.pi) = -Real.cos x ∧
    Real.sin (x + ((2 * j + 1 : ℕ) : ℝ) * Real.pi) = -Real.sin x := by
  have h1 : x + ((2 * j + 1 : ℕ) : ℝ) * Real.pi = (x + Real.pi) + (j : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi,
    Real.sin_add_pi]
  exact ⟨rfl, rfl⟩

private lemma flip_cos_sin_shift {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : ℕ) (x : Fin n) :
    let α : ℝ := Real.pi * (2 * (j : ℝ) + 1) / (n : ℝ)
    (if x.1 = 0 then -1 else (1 : ℝ)) * Real.cos (α * ((x - 1 : Fin n).1 : ℝ)) =
      Real.cos (α * (x.1 : ℝ) - α) ∧
    (if x.1 = n - 1 then -1 else (1 : ℝ)) * Real.cos (α * ((x + 1 : Fin n).1 : ℝ)) =
      Real.cos (α * (x.1 : ℝ) + α) ∧
    (if x.1 = 0 then -1 else (1 : ℝ)) * Real.sin (α * ((x - 1 : Fin n).1 : ℝ)) =
      Real.sin (α * (x.1 : ℝ) - α) ∧
    (if x.1 = n - 1 then -1 else (1 : ℝ)) * Real.sin (α * ((x + 1 : Fin n).1 : ℝ)) =
      Real.sin (α * (x.1 : ℝ) + α) := by
  intro α
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hαn : α * (n : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp [α]; push_cast; field_simp [hn_ne]
  have h1 : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hxlt := x.isLt
  have hsub : Real.cos (α * ((x - 1 : Fin n).1 : ℝ)) =
      (if x.1 = 0 then -1 else (1 : ℝ)) * Real.cos (α * (x.1 : ℝ) - α) ∧
      Real.sin (α * ((x - 1 : Fin n).1 : ℝ)) =
      (if x.1 = 0 then -1 else (1 : ℝ)) * Real.sin (α * (x.1 : ℝ) - α) := by
    rw [Fin.val_sub, h1]
    by_cases hx0 : x.1 = 0
    · have hxarg : α * (((n - 1 + 0) % n : ℕ) : ℝ) =
          (α * ((0 : ℕ) : ℝ) - α) + ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by
        rw [add_zero, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.cast_sub (by omega),
          Nat.cast_one, Nat.cast_zero, mul_zero, zero_sub, ← hαn]; ring
      simp only [hx0, ↓reduceIte, neg_one_mul, hxarg]
      exact cos_sin_add_odd_pi (α * ((0 : ℕ) : ℝ) - α) j
    · rw [show n - 1 + x.1 = (x.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      simp [hx0, mul_sub]
  have hadd : Real.cos (α * ((x + 1 : Fin n).1 : ℝ)) =
      (if x.1 = n - 1 then -1 else (1 : ℝ)) * Real.cos (α * (x.1 : ℝ) + α) ∧
      Real.sin (α * ((x + 1 : Fin n).1 : ℝ)) =
      (if x.1 = n - 1 then -1 else (1 : ℝ)) * Real.sin (α * (x.1 : ℝ) + α) := by
    rw [Fin.val_add, h1]
    by_cases hxl : x.1 = n - 1
    · have hxarg : (α * ((n - 1 : ℕ) : ℝ) + α) =
          α * (((n - 1 + 1) % n : ℕ) : ℝ) + ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by
        rw [show n - 1 + 1 = n by omega, Nat.mod_self, Nat.cast_zero, mul_zero, zero_add,
          Nat.cast_sub (by omega), Nat.cast_one, ← hαn]; ring
      obtain ⟨hc, hs⟩ := cos_sin_add_odd_pi (α * (((n - 1 + 1) % n : ℕ) : ℝ)) j
      rw [← hxarg] at hc hs
      simp only [hxl, ↓reduceIte, neg_one_mul]
      exact ⟨by linarith, by linarith⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [hxl, mul_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsub.1]; by_cases hx0 : x.1 = 0 <;> simp [hx0]
  · rw [hadd.1]; by_cases hxl : x.1 = n - 1 <;> simp [hxl]
  · rw [hsub.2]; by_cases hx0 : x.1 = 0 <;> simp [hx0]
  · rw [hadd.2]; by_cases hxl : x.1 = n - 1 <;> simp [hxl]

private lemma flippedCycleAdj_mulVec_flipCosVec {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    flippedCycleAdj n *ᵥ flipCosVec n j =
      (2 * Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (n : ℝ))) • flipCosVec n j := by
  have : NeZero n := ⟨by omega⟩
  ext v; rw [flippedCycleAdj_mulVec_apply hn, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hc1, hc2, -, -⟩ := flip_cos_sin_shift hn j v
  simp only [flipCosVec, ← div_mul_eq_mul_div (Real.pi * (2 * (j : ℝ) + 1))]
  rw [hc1, hc2, Real.cos_sub, Real.cos_add]; ring

private lemma flippedCycleAdj_mulVec_flipSinVec {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    flippedCycleAdj n *ᵥ flipSinVec n j =
      (2 * Real.cos (Real.pi * (2 * (j : ℝ) + 1) / (n : ℝ))) • flipSinVec n j := by
  have : NeZero n := ⟨by omega⟩
  ext v; rw [flippedCycleAdj_mulVec_apply hn, Pi.smul_apply, smul_eq_mul]
  obtain ⟨-, -, hs1, hs2⟩ := flip_cos_sin_shift hn j v
  simp only [flipSinVec, ← div_mul_eq_mul_div (Real.pi * (2 * (j : ℝ) + 1))]
  rw [hs1, hs2, Real.sin_sub, Real.sin_add]; ring

private lemma sum_flip_trig_prod {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    (flipCosVec n j ⬝ᵥ flipCosVec n k = (1 / 2 : ℝ) *
      ((if (n : ℤ) ∣ ((j : ℤ) - (k : ℤ)) then (n : ℝ) else 0) +
       (if (n : ℤ) ∣ ((j : ℤ) + (k : ℤ) + 1) then (n : ℝ) else 0))) ∧
    (flipSinVec n j ⬝ᵥ flipSinVec n k = (1 / 2 : ℝ) *
      ((if (n : ℤ) ∣ ((j : ℤ) - (k : ℤ)) then (n : ℝ) else 0) -
       (if (n : ℤ) ∣ ((j : ℤ) + (k : ℤ) + 1) then (n : ℝ) else 0))) ∧
    (flipCosVec n j ⬝ᵥ flipSinVec n k = 0) := by
  let α : ℕ → ℝ := fun i ↦ Real.pi * (2 * (i : ℝ) + 1) / (n : ℝ)
  let g : ℤ → ℕ → ℝ := fun r x ↦ 2 * Real.pi * (r : ℝ) * (x : ℝ) / (n : ℝ)
  have hdiff : ∀ x : ℕ, α j * (x : ℝ) - α k * (x : ℝ) = g ((j : ℤ) - k) x := fun x ↦ by
    dsimp [α, g]; push_cast; ring
  have hdiff' : ∀ x : ℕ, α k * (x : ℝ) - α j * (x : ℝ) = g ((k : ℤ) - j) x := fun x ↦ by
    dsimp [α, g]; push_cast; ring
  have hsum : ∀ x : ℕ, α j * (x : ℝ) + α k * (x : ℝ) = g ((j : ℤ) + k + 1) x := fun x ↦ by
    dsimp [α, g]; push_cast; ring
  have hmul_arg : ∀ (i x : ℕ), Real.pi * (2 * (i : ℝ) + 1) * (x : ℝ) / (n : ℝ) = α i * (x : ℝ) :=
    fun i x ↦ by dsimp [α]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotProduct, flipCosVec, hmul_arg]
    rw [Fin.sum_univ_eq_sum_range fun x ↦ Real.cos (α j * (x : ℝ)) * Real.cos (α k * (x : ℝ))]
    simp_rw [show ∀ x : ℕ, Real.cos (α j * (x : ℝ)) * Real.cos (α k * (x : ℝ)) =
        (1 / 2 : ℝ) * (Real.cos (g ((j : ℤ) - k) x) + Real.cos (g ((j : ℤ) + k + 1) x)) from
      fun x ↦ by rw [← hdiff x, ← hsum x, Real.cos_sub, Real.cos_add]; ring,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    dsimp [g]
    exact congrArg ((1 / 2 : ℝ) * ·) (congrArg₂ (· + ·)
      (sum_cos_sin_root_of_unity hn _).1 (sum_cos_sin_root_of_unity hn _).1)
  · simp only [dotProduct, flipSinVec, hmul_arg]
    rw [Fin.sum_univ_eq_sum_range fun x ↦ Real.sin (α j * (x : ℝ)) * Real.sin (α k * (x : ℝ))]
    simp_rw [show ∀ x : ℕ, Real.sin (α j * (x : ℝ)) * Real.sin (α k * (x : ℝ)) =
        (1 / 2 : ℝ) * (Real.cos (g ((j : ℤ) - k) x) - Real.cos (g ((j : ℤ) + k + 1) x)) from
      fun x ↦ by rw [← hdiff x, ← hsum x, Real.cos_sub, Real.cos_add]; ring,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    dsimp [g]
    exact congrArg ((1 / 2 : ℝ) * ·) (congrArg₂ (· - ·)
      (sum_cos_sin_root_of_unity hn _).1 (sum_cos_sin_root_of_unity hn _).1)
  · simp only [dotProduct, flipCosVec, flipSinVec, hmul_arg]
    rw [Fin.sum_univ_eq_sum_range fun x ↦ Real.cos (α j * (x : ℝ)) * Real.sin (α k * (x : ℝ))]
    simp_rw [show ∀ x : ℕ, Real.cos (α j * (x : ℝ)) * Real.sin (α k * (x : ℝ)) =
        (1 / 2 : ℝ) * (Real.sin (g ((j : ℤ) + k + 1) x) + Real.sin (g ((k : ℤ) - j) x)) from
      fun x ↦ by rw [← hsum x, ← hdiff' x, Real.sin_add, Real.sin_sub]; ring,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    dsimp [g]; simp_rw [(sum_cos_sin_root_of_unity hn _).2]; ring

private lemma int_dvd_sub_flip {n j k : ℕ} (hn : 0 < n) (hj : 2 * j + 1 ≤ n)
    (hk : 2 * k + 1 ≤ n) : ((n : ℤ) ∣ ((j : ℤ) - (k : ℤ))) ↔ j = k := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  subst hq0; omega

private noncomputable def flipFourierVec (n : ℕ) (k : Fin n) (v : Fin n) : ℝ :=
  if k.1 < (n + 1) / 2 then flipCosVec n k.1 v else flipSinVec n (n - 1 - k.1) v

private lemma dotProduct_flipFourierVec {n : ℕ} (j k : Fin n) :
    flipFourierVec n j ⬝ᵥ flipFourierVec n k =
      if j = k then (if 2 * j.1 + 1 = n then (n : ℝ) else (n : ℝ) / 2) else 0 := by
  have hn : 0 < n := j.pos
  have hj_lt := j.isLt; have hk_lt := k.isLt
  have hdiv : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
  have hdiv2 : n ≤ 2 * ((n + 1) / 2) := by omega
  have hcos : ∀ i : Fin n, i.1 < (n + 1) / 2 → flipFourierVec n i = flipCosVec n i.1 :=
    fun i hi ↦ funext fun _ ↦ by simp [flipFourierVec, hi]
  have hsin : ∀ i : Fin n, ¬ i.1 < (n + 1) / 2 →
      flipFourierVec n i = flipSinVec n (n - 1 - i.1) :=
    fun i hi ↦ funext fun _ ↦ by simp [flipFourierVec, hi]
  by_cases hj : j.1 < (n + 1) / 2 <;> by_cases hk : k.1 < (n + 1) / 2
  · have hj_le : 2 * j.1 + 1 ≤ n := by omega
    have hk_le : 2 * k.1 + 1 ≤ n := by omega
    rw [hcos j hj, hcos k hk, (sum_flip_trig_prod hn j.1 k.1).1]
    have hdvd : ((n : ℤ) ∣ ((j.1 : ℤ) + k.1 + 1)) ↔ 2 * j.1 + 1 = n ∧ 2 * k.1 + 1 = n := by
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨1, by omega⟩⟩
      have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      have hq1 : q = 1 := by
        have : 1 ≤ q := by by_contra h; push Not at h; nlinarith
        have : q ≤ 1 := by by_contra h; push Not at h; nlinarith
        omega
      subst hq1; omega
    simp_rw [int_dvd_sub_flip hn hj_le hk_le, hdvd]
    by_cases hjk : j = k
    · subst hjk
      have hs : (2 * j.1 + 1 = n ∧ 2 * j.1 + 1 = n) ↔ 2 * j.1 + 1 = n := by omega
      simp only [↓reduceIte, hs]; split_ifs <;> ring
    · have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
      have hnot : ¬ (2 * j.1 + 1 = n ∧ 2 * k.1 + 1 = n) := fun ⟨h1, h2⟩ ↦ hne (by omega)
      simp [hjk, hne, hnot]
  · rw [hcos j hj, hsin k hk, (sum_flip_trig_prod hn j.1 (n - 1 - k.1)).2.2]
    simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]
  · rw [hsin j hj, hcos k hk, dotProduct_comm, (sum_flip_trig_prod hn k.1 (n - 1 - j.1)).2.2]
    simp [show j ≠ k from fun h ↦ hj (h.symm ▸ hk)]
  · have hji_lt : 2 * (n - 1 - j.1) + 1 < n := by omega
    have hki_lt : 2 * (n - 1 - k.1) + 1 < n := by omega
    rw [hsin j hj, hsin k hk, (sum_flip_trig_prod hn (n - 1 - j.1) (n - 1 - k.1)).2.1]
    have hndvd : ¬ ((n : ℤ) ∣ (((n - 1 - j.1 : ℕ) : ℤ) + (n - 1 - k.1 : ℕ) + 1)) := by
      rintro ⟨q, hq⟩
      have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      have hsum_lt : (n - 1 - j.1) + (n - 1 - k.1) + 1 < n := by omega
      have h1 : 1 ≤ q := by by_contra h; push Not at h; nlinarith
      have h2 : q < 1 := by by_contra h; push Not at h; nlinarith
      omega
    have hiff : ((n : ℤ) ∣ (((n - 1 - j.1 : ℕ) : ℤ) + (n - 1 - k.1 : ℕ) + 1)) ↔ False :=
      iff_false_intro hndvd
    simp_rw [int_dvd_sub_flip hn hji_lt.le hki_lt.le, hiff, ite_false]
    have heq_iff : n - 1 - j.1 = n - 1 - k.1 ↔ j = k := by rw [Fin.ext_iff]; omega
    have hnot : 2 * j.1 + 1 ≠ n := by omega
    by_cases hjk : j = k
    · subst hjk; simp [hnot]; ring
    · simp [heq_iff, hjk]

/-- Exact spectrum of the flipped adjacency matrix `flippedCycleAdj n` for `n ≥ 3`. -/
theorem symmSpectrum_flippedCycleAdj {n : ℕ} (hn : 3 ≤ n) :
    symmSpectrum (flippedCycleAdj n) = Finset.univ.val.map fun k : Fin n ↦
      2 * Real.cos (Real.pi * (2 * ((if k.1 < (n + 1) / 2 then k.1 else n - 1 - k.1 : ℕ) : ℝ) +
        1) / (n : ℝ)) := by
  refine symmSpectrum_of_orthogonal_eigenvectors (Equiv.refl (Fin n)) (flippedCycleAdj_isSymm n)
    (flipFourierVec n)
    (fun k ↦ 2 * Real.cos (Real.pi * (2 * ((if k.1 < (n + 1) / 2 then k.1 else
      n - 1 - k.1 : ℕ) : ℝ) + 1) / (n : ℝ)))
    (fun k ↦ if 2 * k.1 + 1 = n then (n : ℝ) else (n : ℝ) / 2)
    (fun k ↦ by have : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos; split_ifs <;> positivity)
    dotProduct_flipFourierVec fun k ↦ ?_
  by_cases hk : k.1 < (n + 1) / 2
  · have hfv : flipFourierVec n k = flipCosVec n k.1 := funext fun _ ↦ by simp [flipFourierVec, hk]
    rw [hfv, flippedCycleAdj_mulVec_flipCosVec hn, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  · have hfv : flipFourierVec n k = flipSinVec n (n - 1 - k.1) :=
      funext fun _ ↦ by simp [flipFourierVec, hk]
    rw [hfv, flippedCycleAdj_mulVec_flipSinVec hn, ite_eq_right_iff.mpr fun h ↦ absurd h hk]

private lemma val_map_eq_sum_singleton {α β : Type*} (s : Finset α) (f : α → β) :
    s.val.map f = ∑ x ∈ s, ({f x} : Multiset β) := by
  classical
  exact Finset.induction_on s rfl fun x t hx ih ↦ by
    rw [Finset.insert_val_of_notMem hx, Multiset.map_cons, Finset.sum_insert hx, ih]; rfl

private lemma orderedMultiplicityList_flippedCycleAdj_aux {n : ℕ} (hn : 3 ≤ n) :
    orderedMultiplicityList (flippedCycleAdj n) =
      List.ofFn fun i : Fin ((n + 1) / 2) ↦ if Odd n ∧ i.1 = 0 then 1 else 2 := by
  let q := (n + 1) / 2
  have hq_val : q = (n + 1) / 2 := rfl
  let μ : Fin q → ℝ := fun i ↦
    2 * Real.cos (Real.pi * (2 * ((q - 1 - i.1 : ℕ) : ℝ) + 1) / (n : ℝ))
  let m : Fin q → ℕ := fun i ↦ if Odd n ∧ i.1 = 0 then 1 else 2
  have hm_le2 : ∀ i : Fin q, m i ≤ 2 := fun i ↦ by dsimp [m]; split_ifs <;> omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hμ : StrictMono μ := fun i₁ i₂ hlt ↦ by
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    have hmem : ∀ i : Fin q,
        Real.pi * (2 * ((q - 1 - i.1 : ℕ) : ℝ) + 1) / (n : ℝ) ∈ Set.Icc 0 Real.pi := fun i ↦ by
      have hi := i.isLt
      have hle : 2 * (q - 1 - i.1) + 1 ≤ n := by omega
      refine ⟨by positivity, (div_le_iff₀ hn_pos).mpr ?_⟩
      have : 2 * ((q - 1 - i.1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    have hlt_arg : Real.pi * (2 * ((q - 1 - i₂.1 : ℕ) : ℝ) + 1) / (n : ℝ) <
        Real.pi * (2 * ((q - 1 - i₁.1 : ℕ) : ℝ) + 1) / (n : ℝ) := by
      apply div_lt_div_of_pos_right _ hn_pos
      have : ((q - 1 - i₂.1 : ℕ) : ℝ) < ((q - 1 - i₁.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : q - 1 - i₂.1 < q - 1 - i₁.1)
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos (hmem i₂) (hmem i₁) hlt_arg
    dsimp [μ]; linarith
  have hm_pos : ∀ i : Fin q, 0 < m i := fun i ↦ by dsimp [m]; split_ifs <;> omega
  have hcard_eq : Fintype.card (Σ i : Fin q, Fin (m i)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp_rw [Fintype.card_fin]
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hq : q = r := by omega
      have hne_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
      have hm2 : ∀ i : Fin q, m i = 2 := fun i ↦ by simp [m, hne_odd]
      simp_rw [hm2, Finset.sum_const, Finset.card_fin, smul_eq_mul]; omega
    · have hq : q = r + 1 := by omega
      rw [← Equiv.sum_comp (finCongr hq.symm), Fin.sum_univ_succ]
      have h0 : m (finCongr hq.symm 0) = 1 := by simp [m, show Odd n from ⟨r, hr⟩]
      have hs (j : Fin r) : m (finCongr hq.symm j.succ) = 2 := by simp [m]
      simp_rw [h0, hs, Finset.sum_const, Finset.card_fin, smul_eq_mul]; omega
  let g : (Σ i : Fin q, Fin (m i)) → Fin n := fun p ↦
    if p.2.1 = 0 then ⟨q - 1 - p.1.1, by have := p.1.isLt; omega⟩
    else ⟨n - 1 - (q - 1 - p.1.1), by have := p.1.isLt; omega⟩
  have hlt_n_aux {i : Fin q} {a : Fin (m i)} (ha : a.1 ≠ 0) :
      2 * (q - 1 - i.1) + 1 < n := by
    have ha_lt2 : a.1 < 2 := a.isLt.trans_le (hm_le2 i)
    have hnot : ¬ (Odd n ∧ i.1 = 0) := fun hc ↦ by
      have hlt1 : a.1 < 1 := by simpa [m, hc] using a.isLt
      omega
    have hi_lt := i.isLt
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · omega
    · have hi0 : i.1 ≠ 0 := fun h0 ↦ hnot ⟨⟨r, hr⟩, h0⟩
      omega
  have hg_inj : Function.Injective g := by
    rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
    have hv := congrArg Fin.val heq
    dsimp only [g] at hv
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    have ha1 : a₁.1 < 2 := a₁.isLt.trans_le (hm_le2 i₁)
    have ha2 : a₂.1 < 2 := a₂.isLt.trans_le (hm_le2 i₂)
    by_cases h1 : a₁.1 = 0 <;> by_cases h2 : a₂.1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hv
      have hieq : i₁ = i₂ := Fin.ext (by dsimp at hv; omega)
      have haeq : a₁.1 = a₂.1 := by omega
      rcases hieq with rfl
      exact Sigma.ext rfl (heq_of_eq (Fin.ext haeq))
    · have := hlt_n_aux h2
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hv
      dsimp at hv; omega
    · have := hlt_n_aux h1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hv
      dsimp at hv; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hv
      have hieq : i₁ = i₂ := Fin.ext (by dsimp at hv; omega)
      have haeq : a₁.1 = a₂.1 := by omega
      rcases hieq with rfl
      exact Sigma.ext rfl (heq_of_eq (Fin.ext haeq))
  let e : (Σ i : Fin q, Fin (m i)) ≃ Fin n :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩)
  let freq : Fin n → ℕ := fun k ↦ if k.1 < (n + 1) / 2 then k.1 else n - 1 - k.1
  have hfreq : ∀ p : Σ i : Fin q, Fin (m i), freq (e p) = q - 1 - p.1.1 := fun ⟨i, a⟩ ↦ by
    have hi := i.isLt
    by_cases ha0 : a.1 = 0
    · have hge_eq : (g ⟨i, a⟩).1 = q - 1 - i.1 := by
        dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ha0 h]
      have hlt : (g ⟨i, a⟩).1 < (n + 1) / 2 := by rw [hge_eq]; omega
      dsimp only [e, freq]
      rw [Equiv.ofBijective_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hge_eq]
    · have hlt_even : 2 * (q - 1 - i.1) + 1 < n := hlt_n_aux ha0
      have hge_eq : (g ⟨i, a⟩).1 = n - 1 - (q - 1 - i.1) := by
        dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      have hge : ¬ (g ⟨i, a⟩).1 < (n + 1) / 2 := by rw [hge_eq]; omega
      dsimp only [e, freq]
      rw [Equiv.ofBijective_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hge, hge_eq]; omega
  let f : Fin n → ℝ := fun k ↦ 2 * Real.cos (Real.pi * (2 * (freq k : ℝ) + 1) / (n : ℝ))
  have hmap_sum : Finset.univ.val.map f = ∑ i : Fin q, Multiset.replicate (m i) (μ i) := by
    have hev : Finset.univ.val.map e = (Finset.univ : Finset (Fin n)).val :=
      congrArg Finset.val (Finset.map_univ_equiv e)
    rw [← hev, Multiset.map_map]
    have hcomp : f ∘ e = fun p : Σ i : Fin q, Fin (m i) ↦ μ p.1 := by
      ext p; dsimp [f, μ]; rw [hfreq p]
    rw [hcomp, val_map_eq_sum_singleton, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_fin, Multiset.nsmul_singleton]
  exact (orderedMultiplicityList_eq_of_symmSpectrum_eq hμ hm_pos
    ((symmSpectrum_flippedCycleAdj hn).trans hmap_sum)).2

/-- For even `n ≥ 3`, `orderedMultiplicityList (flippedCycleAdj n) = List.replicate (n / 2) 2`. -/
theorem orderedMultiplicityList_flippedCycleAdj_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    orderedMultiplicityList (flippedCycleAdj n) = List.replicate (n / 2) 2 := by
  rw [orderedMultiplicityList_flippedCycleAdj_aux hn]
  have hodd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
  have hdiv : (n + 1) / 2 = n / 2 := by obtain ⟨k, rfl⟩ := heven; omega
  exact List.ext_getElem (by simp [hdiv]) fun i hi _ ↦ by simp [hodd]

/-- For odd `n ≥ 3`,
`orderedMultiplicityList (flippedCycleAdj n) = 1 :: List.replicate (n / 2) 2`. -/
theorem orderedMultiplicityList_flippedCycleAdj_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    orderedMultiplicityList (flippedCycleAdj n) = 1 :: List.replicate (n / 2) 2 := by
  rw [orderedMultiplicityList_flippedCycleAdj_aux hn]
  have hdiv : (n + 1) / 2 = n / 2 + 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  refine List.ext_getElem (by simp [hdiv]) fun i hi _ ↦ ?_
  cases i with
  | zero => simp [hodd]
  | succ j => simp [List.getElem_cons_succ]

/-- For even `n ≥ 3` not divisible by `4`, `0` has multiplicity at least `2` in
`flippedCycleAdj n`. -/
theorem two_le_eigenvalueMultiplicity_zero_flippedCycleAdj {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) (hndvd : ¬ 4 ∣ n) :
    2 ≤ eigenvalueMultiplicity (flippedCycleAdj n) 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 2 := by
    obtain ⟨k, hk⟩ := heven
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact absurd ⟨m, by omega⟩ hndvd
    · exact ⟨m, by omega⟩
  have hcos0 : 2 * Real.cos (Real.pi * (2 * (m : ℝ) + 1) / ((4 * m + 2 : ℕ) : ℝ)) = 0 := by
    have hm_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have harg : Real.pi * (2 * (m : ℝ) + 1) / ((4 * m + 2 : ℕ) : ℝ) = Real.pi / 2 := by
      push_cast; field_simp [hm_ne]; ring
    rw [harg, Real.cos_pi_div_two, mul_zero]
  have hdiv : (4 * m + 2 + 1) / 2 = 2 * m + 1 := by omega
  have hm_lt : m < 2 * m + 1 := by omega
  have h3m_nlt : ¬ 3 * m + 1 < 2 * m + 1 := by omega
  rw [eigenvalueMultiplicity_def, symmSpectrum_flippedCycleAdj hn]
  exact two_le_count_map_of_ne (a := (⟨m, by omega⟩ : Fin (4 * m + 2)))
    (b := ⟨3 * m + 1, by omega⟩) (by simp [Fin.ext_iff]; omega)
    (by dsimp only; rw [hdiv, ite_eq_left_iff.mpr fun h ↦ absurd hm_lt h]; exact hcos0)
    (by dsimp only
        rw [hdiv, ite_eq_right_iff.mpr fun h ↦ absurd h h3m_nlt,
          show 4 * m + 2 - 1 - (3 * m + 1) = m by omega]
        exact hcos0)

private lemma exists_add_smul_all_ne_zero {m : ℕ} (f g : Fin m → ℝ)
    (hfg : ∀ v : Fin m, f v ^ 2 + g v ^ 2 = 1) :
    ∃ t : ℝ, ∀ v : Fin m, (f + t • g) v ≠ 0 := by
  let bad : Finset ℝ :=
    Finset.univ.image fun v : Fin m ↦ if g v = 0 then 0 else -f v / g v
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun v hv ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
  by_cases hgv : g v = 0
  · rw [hgv, mul_zero, add_zero] at hv; have h1 := hfg v; rw [hv, hgv] at h1; norm_num at h1
  · have hteq : t = -f v / g v := by
      have : t * g v = -f v := by linarith
      field_simp [hgv]; linarith
    exact ht (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, by simp [hgv, hteq]⟩)

/-- For `m ≥ 3`, `flippedCycleAdj m` has an everywhere-nonzero eigenvector for the eigenvalue
`2 * cos (π / m)`. -/
theorem exists_flippedCycleAdj_eigenvector_cos_pi_div_all_ne_zero {m : ℕ} (hm : 3 ≤ m) :
    ∃ w : Fin m → ℝ,
      flippedCycleAdj m *ᵥ w = (2 * Real.cos (Real.pi / (m : ℝ))) • w ∧ ∀ i, w i ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_add_smul_all_ne_zero (flipCosVec m 0) (flipSinVec m 0) fun v ↦ by
    simp [flipCosVec, flipSinVec, Real.cos_sq_add_sin_sq]
  refine ⟨flipCosVec m 0 + t • flipSinVec m 0, ?_, ht⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, flippedCycleAdj_mulVec_flipCosVec hm 0,
    flippedCycleAdj_mulVec_flipSinVec hm 0]
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one, smul_add, smul_comm t]

end FlippedCycle

/-! ### 3. Cycle Adjacency Spectrum and Even/General Cycle Invariants -/

section CycleInvariants

/-- Exact spectrum of `(cycleGraph n).adjMatrix ℝ` for `n ≥ 3`. -/
theorem symmSpectrum_adjMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    symmSpectrum ((cycleGraph n).adjMatrix ℝ) = Finset.univ.val.map fun k : Fin n ↦
      2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) :=
  symmSpectrum_of_orthogonal_eigenvectors (Equiv.refl (Fin n))
    ((cycleGraph n).isSymm_adjMatrix) (fun k ↦ ⇑(cycleFourierVec n k))
    (fun k ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)))
    (fun k ↦ if k.1 = 0 ∨ 2 * k.1 = n then (n : ℝ) else (n : ℝ) / 2)
    (fun k ↦ by have : (0 : ℝ) < n := Nat.cast_pos.mpr k.pos; split_ifs <;> positivity)
    (fun j k ↦ dotProduct_cycleFourierVec j k)
    (fun k ↦ adjMatrix_mulVec_cycleFourierVec hn k)

/-- When `4 ∣ n` and `n ≥ 3`, `0` has multiplicity at least `2` in `(cycleGraph n).adjMatrix ℝ`. -/
theorem two_le_eigenvalueMultiplicity_zero_adjMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (hdvd : 4 ∣ n) :
    2 ≤ eigenvalueMultiplicity ((cycleGraph n).adjMatrix ℝ) 0 := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos0 : 2 * Real.cos (2 * Real.pi * (m : ℝ) / ((4 * m : ℕ) : ℝ)) = 0 := by
    have harg : 2 * Real.pi * (m : ℝ) / ((4 * m : ℕ) : ℝ) = Real.pi / 2 := by
      push_cast; field_simp [hm_ne]; ring
    rw [harg, Real.cos_pi_div_two, mul_zero]
  have hm_pos : 0 < m := by omega
  have hm_le : 2 * m ≤ 4 * m := by omega
  have h3m_nle : ¬ 2 * (3 * m) ≤ 4 * m := by omega
  rw [eigenvalueMultiplicity_def, symmSpectrum_adjMatrix_cycleGraph hn]
  exact two_le_count_map_of_ne (a := (⟨m, by omega⟩ : Fin (4 * m)))
    (b := ⟨3 * m, by omega⟩) (by simp [Fin.ext_iff]; omega)
    (by rw [cycleFourierFreq_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm_le h]
        exact hcos0)
    (by rw [cycleFourierFreq_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h3m_nle,
          show 4 * m - 3 * m = m by omega]
        exact hcos0)

/-- For even `n ≥ 3`, $\mathrm{mr}_0(C_n) = n - 2$. -/
theorem cycleGraph_minHollowRank_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    minHollowRank (cycleGraph n) = n - 2 := by
  refine le_antisymm ?_ (le_minHollowRank_iff.mpr fun _ hA ↦
    sub_two_le_rank_of_mem_hollowSymmPattern_cycleGraph hn hA)
  by_cases hdvd : 4 ∣ n
  · have hmem := adjMatrix_mem_hollowSymmPattern (cycleGraph n) ℝ
    have hmul := two_le_eigenvalueMultiplicity_zero_adjMatrix_cycleGraph hn hdvd
    rw [eigenvalueMultiplicity_zero (hollow_isSymm hmem), Fintype.card_fin] at hmul
    have hr := ((cycleGraph n).adjMatrix ℝ).rank_le_card_width
    simp only [Fintype.card_fin] at hr
    exact (minHollowRank_le hmem).trans (by omega)
  · have hmem := flippedCycleAdj_mem_hollowSymmPattern n
    have hmul := two_le_eigenvalueMultiplicity_zero_flippedCycleAdj hn heven hdvd
    rw [eigenvalueMultiplicity_zero (hollow_isSymm hmem), Fintype.card_fin] at hmul
    have hr := (flippedCycleAdj n).rank_le_card_width
    simp only [Fintype.card_fin] at hr
    exact (minHollowRank_le hmem).trans (by omega)

/-- For even `n ≥ 3`, $\mathrm{mr}(C_n) = n - 2$ (`main.tex:757`). -/
theorem cycleGraph_minRank_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    (cycleGraph n).minRank ℝ = n - 2 :=
  le_antisymm
    ((minRank_le_minHollowRank (cycleGraph n)).trans_eq (cycleGraph_minHollowRank_of_even hn heven))
    (le_minRank_iff.mpr fun _ hA ↦ by
      simpa using sub_two_le_rank_sub_smul_one_cycleGraph hn hA 0)

/-- For even `n ≥ 3`, $\mathrm{M}_0(C_n) = 2$. -/
theorem cycleGraph_maxHollowNullity_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    maxHollowNullity (cycleGraph n) = 2 := by
  have h := minHollowRank_add_maxHollowNullity (cycleGraph n)
  rw [cycleGraph_minHollowRank_of_even hn heven, Fintype.card_fin] at h; omega

/-- For every `n ≥ 3`, $\mathrm{MM}_0(C_n) = 2$. -/
theorem cycleGraph_maxHollowMultiplicity {n : ℕ} (hn : 3 ≤ n) :
    maxHollowMultiplicity (cycleGraph n) = 2 := by
  refine le_antisymm (maxHollowMultiplicity_le_iff.mpr fun A hA μ ↦ ?_) ?_
  · rw [eigenvalueMultiplicity_eq_sub_rank (hollow_isSymm hA) μ, Fintype.card_fin]
    have hr := sub_two_le_rank_sub_smul_one_cycleGraph hn (mem_hollowSymmPattern_iff.mp hA).1 μ
    omega
  · have hmem := flippedCycleAdj_mem_hollowSymmPattern n
    have h2_mem : (2 : ℕ) ∈ orderedMultiplicityList (flippedCycleAdj n) := by
      rcases Nat.even_or_odd n with hev | hod
      · rw [orderedMultiplicityList_flippedCycleAdj_of_even hn hev, List.mem_replicate]
        exact ⟨by omega, rfl⟩
      · rw [orderedMultiplicityList_flippedCycleAdj_of_odd hn hod, List.mem_cons,
          List.mem_replicate]
        exact Or.inr ⟨by omega, rfl⟩
    rw [orderedMultiplicityList_def, List.mem_map] at h2_mem
    obtain ⟨μ, _, hμ⟩ := h2_mem
    exact hμ ▸ eigenvalueMultiplicity_le_maxHollowMultiplicity hmem μ

/-- For every `n ≥ 3`, $\mathrm{M}(C_n) = 2$ (`main.tex:757, 759`). -/
theorem cycleGraph_maxMultiplicity {n : ℕ} (hn : 3 ≤ n) :
    maxMultiplicity (cycleGraph n) = 2 :=
  le_antisymm
    (maxMultiplicity_le_iff.mpr fun _ hA μ ↦ by
      rw [eigenvalueMultiplicity_eq_sub_rank hA.1 μ, Fintype.card_fin]
      have hr := sub_two_le_rank_sub_smul_one_cycleGraph hn hA μ
      omega)
    ((cycleGraph_maxHollowMultiplicity hn).symm.trans_le
      (maxHollowMultiplicity_le_maxMultiplicity (cycleGraph n)))

/-- For every `n ≥ 3`, $q_0(C_n) = \lceil n / 2 \rceil = (n + 1) / 2$. -/
theorem cycleGraph_minHollowDistinctEigenvalues {n : ℕ} (hn : 3 ≤ n) :
    minHollowDistinctEigenvalues (cycleGraph n) = (n + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · have hle := minHollowDistinctEigenvalues_le (flippedCycleAdj_mem_hollowSymmPattern n)
    rw [← length_orderedMultiplicityList] at hle
    rcases Nat.even_or_odd n with hev | hod
    · rw [orderedMultiplicityList_flippedCycleAdj_of_even hn hev, List.length_replicate] at hle
      obtain ⟨k, rfl⟩ := hev; omega
    · rw [orderedMultiplicityList_flippedCycleAdj_of_odd hn hod, List.length_cons,
        List.length_replicate] at hle
      obtain ⟨k, rfl⟩ := hod; omega
  · have hobs := card_le_minHollowDistinctEigenvalues_mul_maxHollowMultiplicity (cycleGraph n)
    rw [Fintype.card_fin, cycleGraph_maxHollowMultiplicity hn] at hobs
    omega

/-- For every `n ≥ 3`, $q(C_n) = \lceil n / 2 \rceil = (n + 1) / 2$ (`main.tex:759`). -/
theorem cycleGraph_minDistinctEigenvalues {n : ℕ} (hn : 3 ≤ n) :
    minDistinctEigenvalues (cycleGraph n) = (n + 1) / 2 := by
  refine le_antisymm
    ((minDistinctEigenvalues_le_minHollowDistinctEigenvalues (cycleGraph n)).trans_eq
      (cycleGraph_minHollowDistinctEigenvalues hn))
    (le_minDistinctEigenvalues_iff.mpr fun A hA ↦ ?_)
  have hsum : (orderedMultiplicityList A).sum ≤
      (orderedMultiplicityList A).length * maxMultiplicity (cycleGraph n) := by
    have hle : ∀ l : List ℕ, (∀ k ∈ l, k ≤ maxMultiplicity (cycleGraph n)) →
        l.sum ≤ l.length * maxMultiplicity (cycleGraph n) := List.rec (by simp) fun x xs ih hl ↦ by
      have := hl x (by simp); have := ih fun y hy ↦ hl y (by simp [hy]); simp [Nat.add_mul]; omega
    exact hle (orderedMultiplicityList A) fun k hk ↦ by
      obtain ⟨μ, _, rfl⟩ := List.mem_map.mp (orderedMultiplicityList_def A ▸ hk)
      exact eigenvalueMultiplicity_le_maxMultiplicity hA μ
  rw [sum_orderedMultiplicityList hA.1, Fintype.card_fin, length_orderedMultiplicityList,
    cycleGraph_maxMultiplicity hn] at hsum
  omega

private def posTailEigs : ℕ → ℕ → List ℝ
  | _, 0 => []
  | d, k + 1 => (d : ℝ) :: posTailEigs (d + 1) k

private lemma posTailEigs_spec (d k : ℕ) :
    (posTailEigs d k).length = k ∧ (posTailEigs d k).Pairwise (· < ·) ∧
      ∀ x ∈ posTailEigs d k, (d : ℝ) ≤ x := by
  induction k generalizing d with
  | zero => simp [posTailEigs]
  | succ k ih =>
    obtain ⟨hlen, hpw, hge⟩ := ih (d + 1)
    refine ⟨by simp [posTailEigs, hlen], List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hpw⟩,
      fun x hx ↦ ?_⟩
    · have : ((d + 1 : ℕ) : ℝ) ≤ x := hge x hx
      push_cast at this; linarith
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · have : ((d + 1 : ℕ) : ℝ) ≤ x := hge x hx
        push_cast at this; linarith

private lemma nonneg_zipWith_posTailEigs (d : ℕ) (t : List ℕ) :
    0 ≤ (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) t (posTailEigs d t.length)).sum := by
  induction t generalizing d with
  | nil => simp [posTailEigs]
  | cons a t ih =>
    simp only [List.length_cons, posTailEigs, List.zipWith_cons_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg d)) (ih (d + 1))

private lemma pos_zipWith_posTailEigs {t : List ℕ} (ht : t ≠ []) (ht_pos : ∀ x ∈ t, 0 < x) :
    0 < (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) t (posTailEigs 1 t.length)).sum := by
  rcases t with _ | ⟨c, rest⟩
  · exact absurd rfl ht
  · have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (ht_pos c (by simp))
    have hsum_nn := nonneg_zipWith_posTailEigs 2 rest
    simp only [List.length_cons, posTailEigs, List.zipWith_cons_cons, List.sum_cons, Nat.cast_one,
      mul_one]
    linarith

/-- For odd `n ≥ 5`, no ordered multiplicity list of `cycleGraph n` is hollow spectrally
arbitrary. -/
theorem not_isHollowSpectrallyArbitrary_cycleGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n)
    {m : List ℕ} (hm : m ∈ hollowOrderedMultiplicityLists (cycleGraph n)) :
    ¬ IsHollowSpectrallyArbitrary (cycleGraph n) m := by
  intro harb
  obtain ⟨A₀, hA₀, rfl⟩ := mem_hollowOrderedMultiplicityLists_iff.mp hm
  have hlen : 3 ≤ (orderedMultiplicityList A₀).length := by
    rw [length_orderedMultiplicityList]
    have h1 := minHollowDistinctEigenvalues_le hA₀
    rw [cycleGraph_minHollowDistinctEigenvalues (by omega)] at h1; omega
  rcases hm_eq : orderedMultiplicityList A₀ with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp [hm_eq] at hlen
  · simp [hm_eq] at hlen
  · have ht_ne : t ≠ [] := fun h0 ↦ by subst h0; simp [hm_eq] at hlen
    have hm_pos : ∀ x ∈ a :: b :: t, 0 < x := fun x hx ↦
      pos_of_mem_orderedMultiplicityList (hm_eq ▸ hx)
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (hm_pos a (by simp))
    let μtail := posTailEigs 1 t.length
    let s : ℝ := (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) t μtail).sum
    have hs_pos : 0 < s := pos_zipWith_posTailEigs ht_ne fun x hx ↦ hm_pos x (by simp [hx])
    let μ : List ℝ := [-s / (a : ℝ), 0] ++ μtail
    have hspec_tail := posTailEigs_spec 1 t.length
    have hμ_len : μ.length = (a :: b :: t).length := by simp [μ, μtail, hspec_tail.1]
    have hμ_pw : μ.Pairwise (· < ·) := by
      rw [show μ = (-s / (a : ℝ)) :: 0 :: μtail from rfl, List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, hspec_tail.2.1⟩
      · have hneg : -s / (a : ℝ) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hs_pos) ha_pos
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hneg
        · have : (1 : ℝ) ≤ x := by simpa using hspec_tail.2.2 x hx
          linarith
      · have : (1 : ℝ) ≤ x := by simpa using hspec_tail.2.2 x hx
        linarith
    have hμ_sum : (List.zipWith (fun (k : ℕ) (x : ℝ) ↦ (k : ℝ) * x) (a :: b :: t) μ).sum = 0 := by
      simp [μ, μtail, s, List.zipWith_cons_cons, mul_div_cancel₀ _ ha_pos.ne']
    obtain ⟨A, hA, hspec⟩ := (isHollowSpectrallyArbitrary_iff.mp harb).2 μ
      (by rw [hm_eq]; exact hμ_len) hμ_pw (by rw [hm_eq]; exact hμ_sum)
    have h0_mem : (0 : ℝ) ∈ symmSpectrum A := by
      rw [hspec, hm_eq]
      refine Multiset.mem_coe.mpr (List.mem_flatMap.mpr ⟨(b, 0), ?_, ?_⟩)
      · simp [μ, List.zip_cons_cons]
      · exact List.mem_replicate.mpr ⟨(hm_pos b (by simp)).ne', rfl⟩
    exact zero_notMem_symmSpectrum_cycleGraph_of_odd (by omega) hodd hA h0_mem

end CycleInvariants

end Papers.arxiv_2202_02633

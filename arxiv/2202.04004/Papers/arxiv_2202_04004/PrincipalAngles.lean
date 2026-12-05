module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Bianchi, Richard J. Gardner, Paolo
   Gronchi, "Full rotational symmetry from reflections or rotational symmetries in finitely many
   subspaces", arXiv:2202.04004, https://arxiv.org/abs/2202.04004, DOI:
   https://doi.org/10.1512/iumj.2022.71.9818. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04004.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.List.Sort

/-!
# Principal Angles, Reflections, and Irrationally Independent Angles (`arXiv:2202.04004`)

Existence and uniqueness of Jordan principal-angle orthonormal bases (`\eqref{angles}`),
principal-angle decompositions (`\eqref{representation_x}`), Lemma 3.4 (`pr_two_i_reflections`),
and existence of strictly increasing $\mathbb{Q}$-linearly independent angle tuples in
$(0, \pi / 2)$ for Section 3 of Bianchi–Gardner–Gronchi (`arXiv:2202.04004`).

## Main declarations

- `Papers.arxiv_2202_04004.exists_strictMono_linearIndependent_pi`,
  `Papers.arxiv_2202_04004.kronecker_hyp_of_linearIndependent_pi`: existence of strictly
  increasing angles $\alpha_1 < \dots < \alpha_i$ in $(0, \pi / 2)$ such that
  $\pi, \alpha_1, \dots, \alpha_i$ are linearly independent over $\mathbb{Q}$, and reduction to
  Kronecker's approximation hypothesis.
- `Papers.arxiv_2202_04004.exists_principal_angles_basis_general`,
  `Papers.arxiv_2202_04004.exists_principal_angles_basis`: existence and uniqueness of the
  increasing principal angles $\alpha_1 \le \dots \le \alpha_i$ in $[0, \pi / 2]$ and orthonormal
  basis $e_1, \dots, e_n$ in `\eqref{angles}` (for general $i \le k \le n$ with the first
  $i + k - n$ angles zero, and specialized to $i + k \le n$).
- `Papers.arxiv_2202_04004.exists_principal_angles_representation`: representation of arbitrary
  vectors $x \in \mathbb{R}^n$ in the principal-angle frame (`\eqref{representation_x}`).
- `Papers.arxiv_2202_04004.pr_two_i_reflections_H₁`,
  `Papers.arxiv_2202_04004.pr_two_i_reflections_H₂`,
  `Papers.arxiv_2202_04004.pr_two_i_reflections_pow`,
  `Papers.arxiv_2202_04004.pr_two_i_reflections`,
  `Papers.arxiv_2202_04004.pr_two_i_reflections_pow_basis`: Lemma 3.4 explicit formulas for
  $R_{H_1} x$, $R_{H_2} x$, and $(R_{H_2} R_{H_1})^m x$.

## Source correspondence

- Section 3 (`Reflections9.tex`, lines 229–281): `\eqref{angles}`, `\eqref{representation_x}`,
  and Lemma 3.4.
- Section 3 (`Reflections9.tex`, lines 290–346, 449–452): `exists_strictMono_linearIndependent_pi`
  and `kronecker_hyp_of_linearIndependent_pi` (used in `pr_kronecker`, `pr_sh1sh2sh3`, and
  `cor21June`).
-/

public section

namespace Papers.arxiv_2202_04004

open scoped RealInnerProductSpace
open Module Submodule

/-! ### Increasing `ℚ`-linearly independent angles with `π` -/

section LinearIndependentAngles

private theorem exists_strictMono_linearIndependent_avoid (m : ℕ) :
    ∀ (U : Submodule ℚ ℝ), (U : Set ℝ).Countable → ∀ a b : ℝ, a < b →
      ∃ α : Fin m → ℝ, StrictMono α ∧ (∀ j, α j ∈ Set.Ioo a b) ∧
        ∀ c : Fin m → ℚ, (∑ j, c j • α j) ∈ U → c = 0 := by
  induction m with
  | zero =>
    intro U _ a b _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, fun _ _ ↦ funext fun j ↦ j.elim0⟩
  | succ m ih =>
    intro U hU_cnt a b hab
    have hdiff_ne : (Set.Ioo a b \ (U : Set ℝ)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      have hcnt : (Set.Ioo a b).Countable := hU_cnt.mono h
      rw [Cardinal.Real.Ioo_countable_iff] at hcnt
      exact hab.not_ge hcnt
    obtain ⟨x, hx_mem, hx_not⟩ := hdiff_ne
    let U' : Submodule ℚ ℝ := U ⊔ Submodule.span ℚ {x}
    have hU'_cnt : (U' : Set ℝ).Countable := by
      have hsub : (U' : Set ℝ) ⊆ Set.range (fun p : ↥U × ℚ ↦ (p.1 : ℝ) + p.2 • x) := by
        intro z hz
        obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨⟨⟨u, hu⟩, q⟩, rfl⟩
      have : Countable ↥U := Set.countable_coe_iff.mpr hU_cnt
      exact (Set.countable_range _).mono hsub
    obtain ⟨α', hα'_mono, hα'_mem, hα'_indep⟩ := ih U' hU'_cnt x b hx_mem.2
    refine ⟨Fin.cons x α', ?_, ?_, ?_⟩
    · intro p q
      refine Fin.cases ?_ (fun j ↦ ?_) p <;> refine Fin.cases ?_ (fun l ↦ ?_) q <;> intro hpq
      · exact (lt_irrefl _ hpq).elim
      · exact (hα'_mem l).1
      · exact (Fin.not_lt_zero _ hpq).elim
      · exact hα'_mono (Fin.succ_lt_succ_iff.mp hpq)
    · intro j
      refine Fin.cases hx_mem (fun k ↦ ?_) j
      exact ⟨hx_mem.1.trans (hα'_mem k).1, (hα'_mem k).2⟩
    · intro c hc
      rw [Fin.sum_univ_succ] at hc
      simp only [Fin.cons_zero, Fin.cons_succ] at hc
      have hs_mem : (∑ j : Fin m, c j.succ • α' j) ∈ U' := by
        have hneg : (-c 0) • x ∈ Submodule.span ℚ ({x} : Set ℝ) :=
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
        have heq : ∑ j : Fin m, c j.succ • α' j =
            (c 0 • x + ∑ j : Fin m, c j.succ • α' j) + (-c 0) • x := by
          rw [neg_smul]
          abel
        rw [heq]
        exact Submodule.add_mem_sup hc hneg
      have hsucc0 : (fun j : Fin m ↦ c j.succ) = 0 := hα'_indep _ hs_mem
      have hc0_mem : c 0 • x ∈ U := by
        have hs0 : ∑ j : Fin m, c j.succ • α' j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [congrFun hsucc0 j, Pi.zero_apply, zero_smul]
        simpa [hs0] using hc
      have hc0 : c 0 = 0 := by
        by_contra hne
        have hx_in : x ∈ U := by
          have := U.smul_mem (c 0)⁻¹ hc0_mem
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
        exact hx_not hx_in
      ext j
      refine Fin.cases hc0 (fun k ↦ ?_) j
      exact congrFun hsucc0 k

/-- For every `i : ℕ`, there exists a strictly increasing sequence `α : Fin i → ℝ` in
`(0, π / 2)` such that `π, α₀, ..., α_{i-1}` are linearly independent over `ℚ`. -/
theorem exists_strictMono_linearIndependent_pi (i : ℕ) :
    ∃ α : Fin i → ℝ, StrictMono α ∧ (∀ j, α j ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      LinearIndependent ℚ (Fin.cons Real.pi α) := by
  let U : Submodule ℚ ℝ := Submodule.span ℚ {Real.pi}
  have hU_cnt : (U : Set ℝ).Countable := by
    have hsub : (U : Set ℝ) ⊆ Set.range (fun q : ℚ ↦ q • Real.pi) := by
      intro z hz
      exact Submodule.mem_span_singleton.mp hz
    exact (Set.countable_range _).mono hsub
  obtain ⟨α, hα_mono, hα_mem, hα_indep⟩ :=
    exists_strictMono_linearIndependent_avoid i U hU_cnt 0 (Real.pi / 2) (half_pos Real.pi_pos)
  refine ⟨α, hα_mono, hα_mem, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have hmem : (∑ j : Fin i, c j.succ • α j) ∈ U := by
    have heq : ∑ j : Fin i, c j.succ • α j = (-c 0) • Real.pi := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hc
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton Real.pi))
  have hsucc0 := hα_indep _ hmem
  have hc0 : c 0 = 0 := by
    have hs0 : ∑ j : Fin i, c j.succ • α j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [congrFun hsucc0 j, Pi.zero_apply, zero_smul]
    rw [hs0, add_zero] at hc
    rcases smul_eq_zero.mp hc with h | h
    · exact h
    · exact absurd h Real.pi_ne_zero
  intro k
  refine Fin.cases hc0 (fun j ↦ ?_) k
  exact congrFun hsucc0 j

/-- Converts `ℚ`-linear independence of `π, α₀, ..., α_{i-1}` into the integer-relation hypothesis
required by `TauCeti.kronecker_approximation_nat` for the frequencies `j ↦ α j / π`. -/
theorem kronecker_hyp_of_linearIndependent_pi {i : ℕ} {α : Fin i → ℝ}
    (hα : LinearIndependent ℚ (Fin.cons Real.pi α)) :
    ∀ x : ℤ × (Fin i → ℤ), (x.1 : ℝ) + ∑ j : Fin i, (x.2 j : ℝ) * (α j / Real.pi) = 0 →
      x = 0 := by
  rintro ⟨x₀, x⟩ hx
  let g : Fin (i + 1) → ℚ := Fin.cons (x₀ : ℚ) (fun j ↦ (x j : ℚ))
  have hsum : ∑ k : Fin (i + 1), g k • (Fin.cons Real.pi α : Fin (i + 1) → ℝ) k = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [g, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, Rat.cast_intCast]
    have hx' : ((x₀ : ℝ) + ∑ j : Fin i, (x j : ℝ) * (α j / Real.pi)) * Real.pi = 0 := by
      rw [hx, zero_mul]
    rw [add_mul, Finset.sum_mul] at hx'
    have hrew : ∑ j : Fin i, (x j : ℝ) * (α j / Real.pi) * Real.pi =
        ∑ j : Fin i, (x j : ℝ) * α j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [Real.pi_ne_zero]
    rwa [hrew] at hx'
  have hg0 := Fintype.linearIndependent_iff.mp hα g hsum
  have hx0 : x₀ = 0 := by
    have := hg0 0
    simpa [g] using this
  have hx_eq : x = 0 := by
    ext j
    have := hg0 j.succ
    simpa [g] using this
  exact Prod.ext hx0 hx_eq

end LinearIndependentAngles

/-! ### Principal angles (`\eqref{angles}`, `\eqref{representation_x}`) and Lemma 3.4 -/

section PrincipalAngles

variable {n : ℕ}

private theorem starProjection_span_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (v : ι → E) (hv : Orthonormal ℝ v) (x : E) :
    (Submodule.span ℝ (Set.range v)).starProjection x = ∑ i : ι, ⟪v i, x⟫ • v i := by
  classical
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right, inner_sub_left]
    have hdot : ⟪∑ i : ι, ⟪v i, x⟫ • v i, v j⟫ = ⟪x, v j⟫ := by
      rw [sum_inner]
      simp only [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp hv, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact real_inner_comm _ _
    rw [hdot, sub_self, mul_zero]

private theorem inner_starProjection_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Submodule ℝ E} [K.HasOrthogonalProjection]
    (x : E) {y : E} (hy : y ∈ K) : ⟪K.starProjection x, y⟫ = ⟪x, y⟫ := by
  have h0 : ⟪x - K.starProjection x, y⟫ = 0 := K.starProjection_inner_eq_zero x y hy
  rw [inner_sub_left] at h0
  linarith

private theorem reflection_eq_neg_of_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Submodule ℝ E} [K.HasOrthogonalProjection]
    {x : E} (hx : x ∈ Kᗮ) : K.reflection x = -x := by
  rw [Submodule.reflection_apply, K.starProjection_apply_eq_zero_iff.mpr hx, smul_zero, zero_sub]

private theorem orthonormal_principal_pair_general {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : OrthonormalBasis (Fin n) ℝ E) {i k : ℕ}
    (hik : i ≤ k) (hkn : k ≤ n) (α : Fin i → ℝ) :
    Orthonormal ℝ (fun j : Fin i ↦
      if h : i + k - 1 - j.1 < n then
        Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, h⟩
      else e ⟨j.1, by omega⟩) := by
  have horth := e.orthonormal
  refine ⟨fun j ↦ ?_, fun j l hjl ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · have hdisj : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨i + k - 1 - j.1, h⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      have h0 : ⟪e ⟨j.1, by omega⟩, e ⟨i + k - 1 - j.1, h⟩⟫ = 0 := horth.2 hdisj
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_sq_real,
        inner_smul_left, inner_smul_right, h0, mul_zero, mul_zero, mul_zero, add_zero,
        norm_smul, norm_smul, horth.1, horth.1, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    · exact horth.1 _
  · have h1 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨l.1, by omega⟩ := fun heq ↦
      hjl (Fin.ext (by simpa using congrArg Fin.val heq))
    dsimp only
    split_ifs with hj hl hl
    · have h2 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨i + k - 1 - l.1, hl⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have h3 : (⟨i + k - 1 - j.1, hj⟩ : Fin n) ≠ ⟨l.1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have h4 : (⟨i + k - 1 - j.1, hj⟩ : Fin n) ≠ ⟨i + k - 1 - l.1, hl⟩ := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; exact hjl (Fin.ext (by omega))
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        horth.2 h1, horth.2 h2, horth.2 h3, horth.2 h4, mul_zero, add_zero]
    · have h3 : (⟨i + k - 1 - j.1, hj⟩ : Fin n) ≠ ⟨l.1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp only [inner_add_left, inner_smul_left, horth.2 h1, horth.2 h3, mul_zero, add_zero]
    · have h2 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨i + k - 1 - l.1, hl⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp only [inner_add_right, inner_smul_right, horth.2 h1, horth.2 h2, mul_zero, add_zero]
    · exact horth.2 h1

private theorem orthonormal_principal_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : OrthonormalBasis (Fin n) ℝ E) {i k : ℕ}
    (hik : i ≤ k) (hikn : i + k ≤ n) (α : Fin i → ℝ) :
    Orthonormal ℝ (fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩) := by
  have h := orthonormal_principal_pair_general e hik (by omega : k ≤ n) α
  have heq : (fun j : Fin i ↦
      if hlt : i + k - 1 - j.1 < n then
        Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, hlt⟩
      else e ⟨j.1, by omega⟩) =
      (fun j : Fin i ↦
        Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩) := by
    ext j
    have hlt : i + k - 1 - j.1 < n := by omega
    simp only [hlt, ↓reduceDIte]
  rwa [heq] at h

private theorem multiset_finRange_eq_univ (i : ℕ) :
    ((List.finRange i : List (Fin i)) : Multiset (Fin i)) = Finset.univ.val :=
  congrArg Finset.val (Fin.univ_def i).symm

private theorem roots_prod_X_sub_C {i : ℕ} (f : Fin i → ℝ) :
    (∏ j : Fin i, (Polynomial.X - Polynomial.C (f j))).roots = (List.ofFn f : Multiset ℝ) := by
  have hne : (∏ j : Fin i, (Polynomial.X - Polynomial.C (f j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero (f j)
  rw [Polynomial.roots_prod _ _ hne]
  have hbind : (Finset.univ.val.bind fun j ↦ (Polynomial.X - Polynomial.C (f j)).roots) =
      Finset.univ.val.map f := by
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton Finset.univ.val f
  rw [hbind, ← multiset_finRange_eq_univ i, Multiset.map_coe, ← List.ofFn_eq_map]

private theorem eq_of_prod_X_sub_C_eq_of_antitone {i : ℕ} {f g : Fin i → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hprod : ∏ j : Fin i, (Polynomial.X - Polynomial.C (f j)) =
      ∏ j : Fin i, (Polynomial.X - Polynomial.C (g j))) : f = g := by
  have hroots := congrArg Polynomial.roots hprod
  rw [roots_prod_X_sub_C f, roots_prod_X_sub_C g] at hroots
  have hperm : (List.ofFn f).Perm (List.ofFn g) := Multiset.coe_eq_coe.mp hroots
  have hpair (u : Fin i → ℝ) (hu : Antitone u) : List.Pairwise (· ≥ ·) (List.ofFn u) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn]
    exact hu (Fin.mk_le_mk.mpr (le_of_lt hab))
  have hlist : List.ofFn f = List.ofFn g :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (hpair f hf) (hpair g hg)
  ext j
  have hget := congrArg (fun l : List ℝ ↦ l[j.1]?) hlist
  simpa [List.getElem?_ofFn, j.2] using hget

/-- Given subspaces `H₁, H₂ ≤ ℝⁿ` of dimensions `k` and `i` with `i ≤ k ≤ n`, there exists a
unique increasing sequence `α₀ ≤ ⋯ ≤ α_{i-1}` in `[0, π / 2]` whose first `i + k - n` entries
vanish, together with an orthonormal basis `e` of `ℝⁿ` placing `H₁` and `H₂` in Jordan
principal-angle normal form. -/
theorem exists_principal_angles_basis_general {i k : ℕ} (hik : i ≤ k) (hkn : k ≤ n)
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₁ : Module.finrank ℝ H₁ = k) (hH₂ : Module.finrank ℝ H₂ = i) :
    ∃! α : Fin i → ℝ, Monotone α ∧ (∀ j, α j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ j : Fin i, n ≤ i + k - 1 - j.1 → α j = 0) ∧
      ∃ e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        H₁ = Submodule.span ℝ (Set.range fun r : Fin k ↦ e ⟨r.1, lt_of_lt_of_le r.2 hkn⟩) ∧
        H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
          if h : i + k - 1 - j.1 < n then
            Real.cos (α j) • e ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩ +
              Real.sin (α j) • e ⟨i + k - 1 - j.1, h⟩
          else e ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : H₂ →ₗ[ℝ] H₂ :=
    H₂.orthogonalProjectionOnto.toLinearMap ∘ₗ H₁.starProjection.toLinearMap ∘ₗ H₂.subtype
  have hT_symm : T.IsSymmetric := by
    intro u v
    change ⟪(H₂.orthogonalProjectionOnto (H₁.starProjection (u : E)) : E), (v : E)⟫ =
      ⟪(u : E), (H₂.orthogonalProjectionOnto (H₁.starProjection (v : E)) : E)⟫
    rw [← H₂.starProjection_apply, ← H₂.starProjection_apply,
      inner_starProjection_eq_of_mem _ v.2,
      real_inner_comm (H₂.starProjection (H₁.starProjection (v : E))) (u : E),
      inner_starProjection_eq_of_mem _ u.2,
      real_inner_comm (v : E) (H₁.starProjection (u : E)),
      ← inner_starProjection_eq_of_mem (v : E) (H₁.starProjection_apply_mem (u : E)),
      real_inner_comm (H₁.starProjection (u : E)) (H₁.starProjection (v : E)),
      inner_starProjection_eq_of_mem (u : E) (H₁.starProjection_apply_mem (v : E)),
      real_inner_comm]
  let b : OrthonormalBasis (Fin i) ℝ H₂ := hT_symm.eigenvectorBasis hH₂
  let μ : Fin i → ℝ := hT_symm.eigenvalues hH₂
  have hT_apply (j : Fin i) : T (b j) = μ j • b j := hT_symm.apply_eigenvectorBasis hH₂ j
  have hμ_anti : Antitone μ := hT_symm.eigenvalues_antitone hH₂
  have hdot_proj (j l : Fin i) :
      ⟪H₁.starProjection (b j : E), H₁.starProjection (b l : E)⟫ =
        if j = l then μ j else 0 := by
    have h1 : ⟪H₁.starProjection (b j : E), H₁.starProjection (b l : E)⟫ = ⟪T (b j), b l⟫ := by
      change _ = ⟪(H₂.orthogonalProjectionOnto (H₁.starProjection (b j : E)) : E), (b l : E)⟫
      rw [← H₂.starProjection_apply, inner_starProjection_eq_of_mem _ (b l).2,
        real_inner_comm (H₁.starProjection (b l : E)) (H₁.starProjection (b j : E)),
        inner_starProjection_eq_of_mem (b l : E) (H₁.starProjection_apply_mem (b j : E)),
        real_inner_comm]
    rw [h1, hT_apply]
    change ⟪μ j • (b j : E), (b l : E)⟫ = _
    have hb : ⟪(b j : E), (b l : E)⟫ = if j = l then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal j l
    rw [real_inner_smul_left, hb, mul_ite, mul_one, mul_zero]
  have hμ_nonneg (j : Fin i) : 0 ≤ μ j := by
    have hsq := hdot_proj j j
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
    rw [← hsq]
    exact sq_nonneg _
  have hμ_le_one (j : Fin i) : μ j ≤ 1 := by
    have hsq := hdot_proj j j
    simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (H₁.starProjection (b j : E)) (H₁ᗮ.starProjection (b j : E))
      (Submodule.inner_right_of_mem_orthogonal (H₁.starProjection_apply_mem _)
        (H₁ᗮ.starProjection_apply_mem _))
    have hbn : ‖(b j : E)‖ = 1 := b.orthonormal.1 j
    rw [H₁.starProjection_add_starProjection_orthogonal, hbn, one_mul] at hpyth
    have h2 : ‖H₁.starProjection (b j : E)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (H₁ᗮ.starProjection (b j : E))]
    linarith
  have hfin_perp : Module.finrank ℝ H₁ᗮ = n - k := by
    have hsum := H₁.finrank_add_finrank_orthogonal
    have hfn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    omega
  have hdot_perp (j l : Fin i) :
      ⟪(b j : E) - H₁.starProjection (b j : E), (b l : E) - H₁.starProjection (b l : E)⟫ =
        if j = l then 1 - μ j else 0 := by
    have hsub (a c : Fin i) : ⟪(b a : E), H₁.starProjection (b c : E)⟫ =
        ⟪H₁.starProjection (b a : E), H₁.starProjection (b c : E)⟫ := by
      rw [real_inner_comm, inner_starProjection_eq_of_mem _ (H₁.starProjection_apply_mem _),
        real_inner_comm]
    have hb_dot : ⟪(b j : E), (b l : E)⟫ = if j = l then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal j l
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hsub j l,
      real_inner_comm (b l : E) (H₁.starProjection (b j : E)), hsub l j,
      real_inner_comm (H₁.starProjection (b j : E)) (H₁.starProjection (b l : E)),
      hb_dot, hdot_proj j l]
    by_cases hjl : j = l
    · subst hjl; simp
    · simp [hjl]
  have hμ_eq_one_of_ge (j : Fin i) (hj : n ≤ i + k - 1 - j.1) : μ j = 1 := by
    by_contra hne
    have hlt : μ j < 1 := lt_of_le_of_ne (hμ_le_one j) hne
    let tail := {l : Fin i // j ≤ l}
    let w : tail → H₁ᗮ := fun l ↦
      (Real.sqrt (1 - μ l.1))⁻¹ • ⟨(b l.1 : E) - H₁.starProjection (b l.1 : E),
        H₁.sub_starProjection_mem_orthogonal _⟩
    have hw_orth : Orthonormal ℝ w := by
      refine ⟨fun l ↦ ?_, fun l₁ l₂ hl₁₂ ↦ ?_⟩
      · have hltl : μ l.1 < 1 := (hμ_anti l.2).trans_lt hlt
        have hrt : 0 < Real.sqrt (1 - μ l.1) := Real.sqrt_pos.mpr (sub_pos.mpr hltl)
        simp only [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt.le)]
        have hnp : ‖(⟨(b l.1 : E) - H₁.starProjection (b l.1 : E),
            H₁.sub_starProjection_mem_orthogonal _⟩ : H₁ᗮ)‖ = Real.sqrt (1 - μ l.1) := by
          change ‖(b l.1 : E) - H₁.starProjection (b l.1 : E)‖ = _
          have hsq := hdot_perp l.1 l.1
          simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
          exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hsq)
        rw [hnp, inv_mul_cancel₀ hrt.ne']
      · have hne_l : l₁.1 ≠ l₂.1 := fun h ↦ hl₁₂ (Subtype.ext h)
        simp only [w, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        change _ * (_ * ⟪(b l₁.1 : E) - H₁.starProjection (b l₁.1 : E),
          (b l₂.1 : E) - H₁.starProjection (b l₂.1 : E)⟫) = 0
        rw [hdot_perp, ite_eq_right_iff.mpr fun h ↦ (hne_l h).elim, mul_zero, mul_zero]
    have hcard_le : Fintype.card tail ≤ Module.finrank ℝ H₁ᗮ :=
      hw_orth.linearIndependent.fintype_card_le_finrank
    have hcard_tail : Fintype.card tail = i - j.1 := by
      have heq : Fintype.card tail = (Finset.univ.filter fun l : Fin i ↦ j ≤ l).card :=
        Fintype.card_subtype _
      rw [heq]
      have hbij : (Finset.univ.filter fun l : Fin i ↦ j ≤ l).card =
          (Finset.univ : Finset (Fin (i - j.1))).card := by
        refine Finset.card_bij (fun l hl ↦ ⟨l.1 - j.1, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hab
          have ha' : j.1 ≤ a.1 := (Finset.mem_filter.mp ha).2
          have hb' : j.1 ≤ b.1 := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val hab
          dsimp at hv
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨j.1 + r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · exact Fin.mk_le_mk.mpr (Nat.le_add_right _ _)
          · exact Fin.ext (by dsimp; omega)
      rw [hbij, Finset.card_fin]
    omega
  let α : Fin i → ℝ := fun j ↦ Real.arccos (Real.sqrt (μ j))
  have hα_mono : Monotone α := fun j l hjl ↦
    Real.antitone_arccos (Real.sqrt_le_sqrt (hμ_anti hjl))
  have hα_mem (j : Fin i) : α j ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)⟩
  have hα_zero (j : Fin i) (hj : n ≤ i + k - 1 - j.1) : α j = 0 := by
    simp [α, hμ_eq_one_of_ge j hj]
  have hcos_α (j : Fin i) : Real.cos (α j) = Real.sqrt (μ j) := by
    refine Real.cos_arccos ?_ ?_
    · exact le_trans (by norm_num) (Real.sqrt_nonneg _)
    · exact Real.sqrt_le_one.mpr (hμ_le_one j)
  have hsin_α (j : Fin i) : Real.sin (α j) = Real.sqrt (1 - μ j) := by
    dsimp [α]
    rw [Real.sin_arccos, Real.sq_sqrt (hμ_nonneg j)]
  let s₁ : Set (Fin k) := {r : Fin k | ∃ h : r.1 < i, 0 < μ ⟨r.1, h⟩}
  let v₁ : Fin k → H₁ := fun r ↦
    if h : r.1 < i then
      (Real.sqrt (μ ⟨r.1, h⟩))⁻¹ • H₁.orthogonalProjectionOnto (b ⟨r.1, h⟩ : E)
    else 0
  have hv₁_orth : Orthonormal ℝ (s₁.domRestrict v₁) := by
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hr₁₂ ↦ ?_⟩
    · rcases r with ⟨r, hr, hμr⟩
      simp only [Set.domRestrict_apply, v₁, hr, ↓reduceDIte]
      have hrt : 0 < Real.sqrt (μ ⟨r.1, hr⟩) := Real.sqrt_pos.mpr hμr
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt.le)]
      have hnp : ‖(H₁.orthogonalProjectionOnto (b ⟨r.1, hr⟩ : E) : H₁)‖ =
          Real.sqrt (μ ⟨r.1, hr⟩) := by
        change ‖H₁.starProjection (b ⟨r.1, hr⟩ : E)‖ = _
        have hsq := hdot_proj ⟨r.1, hr⟩ ⟨r.1, hr⟩
        simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hsq)
      rw [hnp, inv_mul_cancel₀ hrt.ne']
    · rcases r₁ with ⟨r₁, hr₁, _⟩
      rcases r₂ with ⟨r₂, hr₂, _⟩
      have hne_val : r₁.1 ≠ r₂.1 := fun h ↦ hr₁₂ (Subtype.ext (Fin.ext h))
      have hne_i : (⟨r₁.1, hr₁⟩ : Fin i) ≠ ⟨r₂.1, hr₂⟩ := fun h ↦
        hne_val (congrArg (Fin.val : Fin i → ℕ) h)
      simp only [Set.domRestrict_apply, v₁, hr₁, hr₂, ↓reduceDIte]
      change ⟪(Real.sqrt (μ ⟨r₁.1, hr₁⟩))⁻¹ • H₁.starProjection (b ⟨r₁.1, hr₁⟩ : E),
        (Real.sqrt (μ ⟨r₂.1, hr₂⟩))⁻¹ • H₁.starProjection (b ⟨r₂.1, hr₂⟩ : E)⟫ = 0
      rw [real_inner_smul_left, real_inner_smul_right, hdot_proj _ _,
        ite_eq_right_iff.mpr fun h ↦ (hne_i h).elim, mul_zero, mul_zero]
  obtain ⟨b₁, hb₁⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (hH₁.trans (Fintype.card_fin k).symm) hv₁_orth
  let s₂ : Set (Fin (n - k)) :=
    {r : Fin (n - k) | ∃ h : r.1 < i, μ ⟨i - 1 - r.1, by omega⟩ < 1}
  let v₂ : Fin (n - k) → H₁ᗮ := fun r ↦
    if h : r.1 < i then
      let j : Fin i := ⟨i - 1 - r.1, by omega⟩
      (Real.sqrt (1 - μ j))⁻¹ • ⟨(b j : E) - H₁.starProjection (b j : E),
        H₁.sub_starProjection_mem_orthogonal _⟩
    else 0
  have hv₂_orth : Orthonormal ℝ (s₂.domRestrict v₂) := by
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hr₁₂ ↦ ?_⟩
    · rcases r with ⟨r, hr, hμr⟩
      simp only [Set.domRestrict_apply, v₂, hr, ↓reduceDIte]
      have hrt : 0 < Real.sqrt (1 - μ ⟨i - 1 - r.1, by omega⟩) :=
        Real.sqrt_pos.mpr (sub_pos.mpr hμr)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrt.le)]
      have hnp : ‖(⟨(b ⟨i - 1 - r.1, by omega⟩ : E) -
          H₁.starProjection (b ⟨i - 1 - r.1, by omega⟩ : E),
          H₁.sub_starProjection_mem_orthogonal _⟩ : H₁ᗮ)‖ =
          Real.sqrt (1 - μ ⟨i - 1 - r.1, by omega⟩) := by
        change ‖(b ⟨i - 1 - r.1, by omega⟩ : E) -
            H₁.starProjection (b ⟨i - 1 - r.1, by omega⟩ : E)‖ = _
        have hsq := hdot_perp ⟨i - 1 - r.1, by omega⟩ ⟨i - 1 - r.1, by omega⟩
        simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hsq)
      rw [hnp, inv_mul_cancel₀ hrt.ne']
    · rcases r₁ with ⟨r₁, hr₁, _⟩
      rcases r₂ with ⟨r₂, hr₂, _⟩
      have hne_val : r₁.1 ≠ r₂.1 := fun h ↦ hr₁₂ (Subtype.ext (Fin.ext h))
      have hne_i : (⟨i - 1 - r₁.1, by omega⟩ : Fin i) ≠ ⟨i - 1 - r₂.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      simp only [Set.domRestrict_apply, v₂, hr₁, hr₂, ↓reduceDIte]
      change ⟪(Real.sqrt (1 - μ ⟨i - 1 - r₁.1, by omega⟩))⁻¹ •
          ((b ⟨i - 1 - r₁.1, by omega⟩ : E) - H₁.starProjection (b ⟨i - 1 - r₁.1, by omega⟩ : E)),
        (Real.sqrt (1 - μ ⟨i - 1 - r₂.1, by omega⟩))⁻¹ •
          ((b ⟨i - 1 - r₂.1, by omega⟩ : E) - H₁.starProjection (b ⟨i - 1 - r₂.1, by omega⟩ : E))⟫
        = 0
      rw [real_inner_smul_left, real_inner_smul_right, hdot_perp _ _,
        ite_eq_right_iff.mpr fun h ↦ (hne_i h).elim, mul_zero, mul_zero]
  obtain ⟨b₂, hb₂⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (hfin_perp.trans (Fintype.card_fin (n - k)).symm) hv₂_orth
  let eVec : Fin n → E := fun r ↦
    if h : r.1 < k then (b₁ ⟨r.1, h⟩ : E) else (b₂ ⟨r.1 - k, by omega⟩ : E)
  have he_orth : Orthonormal ℝ eVec := by
    refine ⟨fun r ↦ ?_, fun r₁ r₂ hr₁₂ ↦ ?_⟩
    · dsimp [eVec]
      split_ifs with h
      · exact b₁.orthonormal.1 _
      · exact b₂.orthonormal.1 _
    · dsimp [eVec]
      split_ifs with h1 h2 h2
      · refine b₁.orthonormal.2 fun heq ↦ hr₁₂ (Fin.ext ?_)
        simpa using congrArg Fin.val heq
      · exact Submodule.inner_right_of_mem_orthogonal (b₁ _).2 (b₂ _).2
      · exact Submodule.inner_left_of_mem_orthogonal (b₁ _).2 (b₂ _).2
      · refine b₂.orthonormal.2 fun heq ↦ hr₁₂ (Fin.ext ?_)
        have hv := congrArg Fin.val heq; dsimp at hv; omega
  have he_span : ⊤ ≤ Submodule.span ℝ (Set.range eVec) := by
    intro x _
    rw [← H₁.starProjection_add_starProjection_orthogonal x]
    refine Submodule.add_mem _ ?_ ?_
    · have hx1 : H₁.orthogonalProjectionOnto x =
          ∑ r : Fin k, (b₁.repr (H₁.orthogonalProjectionOnto x)).ofLp r • b₁ r :=
        (b₁.sum_repr (H₁.orthogonalProjectionOnto x)).symm
      have hcoe := congrArg H₁.subtype hx1
      rw [map_sum] at hcoe
      change H₁.starProjection x = ∑ r : Fin k,
        (b₁.repr (H₁.orthogonalProjectionOnto x)).ofLp r • (b₁ r : E) at hcoe
      rw [hcoe]
      refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨r.1, lt_of_lt_of_le r.2 hkn⟩, ?_⟩
      simp [eVec, r.2]
    · have hx2 : H₁ᗮ.orthogonalProjectionOnto x =
          ∑ r : Fin (n - k), (b₂.repr (H₁ᗮ.orthogonalProjectionOnto x)).ofLp r • b₂ r :=
        (b₂.sum_repr (H₁ᗮ.orthogonalProjectionOnto x)).symm
      have hcoe := congrArg H₁ᗮ.subtype hx2
      rw [map_sum] at hcoe
      change H₁ᗮ.starProjection x = ∑ r : Fin (n - k),
        (b₂.repr (H₁ᗮ.orthogonalProjectionOnto x)).ofLp r • (b₂ r : E) at hcoe
      rw [hcoe]
      refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨k + r.1, by omega⟩, ?_⟩
      have hnot : ¬ (k + r.1 < k) := by omega
      simp [eVec, hnot]
  let e : OrthonormalBasis (Fin n) ℝ E := OrthonormalBasis.mk he_orth he_span
  have he_apply (r : Fin n) : e r = eVec r := congrFun (OrthonormalBasis.coe_mk he_orth he_span) r
  have hH₁_eq :
      H₁ = Submodule.span ℝ (Set.range fun r : Fin k ↦ e ⟨r.1, lt_of_lt_of_le r.2 hkn⟩) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro x hx
      have hx1 : (⟨x, hx⟩ : H₁) = ∑ r : Fin k, (b₁.repr ⟨x, hx⟩).ofLp r • b₁ r :=
        (b₁.sum_repr ⟨x, hx⟩).symm
      have hcoe := congrArg H₁.subtype hx1
      rw [map_sum] at hcoe
      change x = ∑ r : Fin k, (b₁.repr ⟨x, hx⟩).ofLp r • (b₁ r : E) at hcoe
      rw [hcoe]
      refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨r, ?_⟩
      dsimp only
      rw [he_apply]
      simp [eVec, r.2]
    · rintro _ ⟨r, rfl⟩
      change e ⟨r.1, lt_of_lt_of_le r.2 hkn⟩ ∈ H₁
      rw [he_apply]
      simp [eVec, r.2, (b₁ r).2]
  have hpart1 (j : Fin i) :
      Real.sqrt (μ j) • (b₁ ⟨j.1, lt_of_lt_of_le j.2 hik⟩ : E) = H₁.starProjection (b j : E) := by
    by_cases hμ0 : μ j = 0
    · have hnorm0 : ‖H₁.starProjection (b j : E)‖ ^ 2 = 0 := by
        have hsq := hdot_proj j j
        simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
        rwa [hμ0] at hsq
      have hp0 : H₁.starProjection (b j : E) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      rw [hμ0, Real.sqrt_zero, zero_smul, hp0]
    · have hpos : 0 < μ j := lt_of_le_of_ne (hμ_nonneg j) (Ne.symm hμ0)
      have hmem : (⟨j.1, lt_of_lt_of_le j.2 hik⟩ : Fin k) ∈ s₁ := ⟨j.2, hpos⟩
      rw [hb₁ _ hmem]
      simp only [v₁, j.2, ↓reduceDIte, SetLike.val_smul, H₁.coe_orthogonalProjectionOnto_apply]
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]
  have hgen (j : Fin i) :
      (if h : i + k - 1 - j.1 < n then
        Real.cos (α j) • e ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩ +
          Real.sin (α j) • e ⟨i + k - 1 - j.1, h⟩
      else e ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩) = (b j : E) := by
    have hlt1 : j.1 < k := lt_of_lt_of_le j.2 hik
    split_ifs with hlt_n
    · rw [he_apply, he_apply, hcos_α j, hsin_α j]
      have hnot2 : ¬ (i + k - 1 - j.1 < k) := by omega
      simp only [eVec, hlt1, hnot2, ↓reduceDIte]
      have hidx2 : (⟨i + k - 1 - j.1 - k, by omega⟩ : Fin (n - k)) =
          ⟨i - 1 - j.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx2]
      have hpart2 : Real.sqrt (1 - μ j) • (b₂ ⟨i - 1 - j.1, by omega⟩ : E) =
          (b j : E) - H₁.starProjection (b j : E) := by
        by_cases hμ1 : μ j = 1
        · have hnorm0 : ‖(b j : E) - H₁.starProjection (b j : E)‖ ^ 2 = 0 := by
            have hsq := hdot_perp j j
            simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
            rw [hμ1, sub_self] at hsq
            exact hsq
          have hp0 : (b j : E) - H₁.starProjection (b j : E) = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
          rw [hμ1, sub_self, Real.sqrt_zero, zero_smul, hp0]
        · have hlt : μ j < 1 := lt_of_le_of_ne (hμ_le_one j) hμ1
          have hmem : (⟨i - 1 - j.1, by omega⟩ : Fin (n - k)) ∈ s₂ := by
            refine ⟨by dsimp; omega, ?_⟩
            have heq_j : (⟨i - 1 - (i - 1 - j.1), by omega⟩ : Fin i) = j :=
              Fin.ext (by dsimp; omega)
            rwa [heq_j]
          rw [hb₂ _ hmem]
          have hlt_i : i - 1 - j.1 < i := by omega
          simp only [v₂, hlt_i, ↓reduceDIte, SetLike.val_smul]
          have heq_j : (⟨i - 1 - (i - 1 - j.1), by omega⟩ : Fin i) = j :=
            Fin.ext (by dsimp; omega)
          have hinv : Real.sqrt (1 - μ j) *
              (Real.sqrt (1 - μ ⟨i - 1 - (i - 1 - j.1), by omega⟩))⁻¹ = 1 := by
            rw [heq_j]
            exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
          rw [smul_smul, hinv, one_smul, heq_j]
      rw [hpart1 j, hpart2, add_sub_cancel]
    · have hμ1 : μ j = 1 := hμ_eq_one_of_ge j (not_lt.mp hlt_n)
      have hnorm0 : ‖(b j : E) - H₁.starProjection (b j : E)‖ ^ 2 = 0 := by
        have hsq := hdot_perp j j
        simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hsq
        rw [hμ1, sub_self] at hsq
        exact hsq
      have hp_eq : H₁.starProjection (b j : E) = (b j : E) :=
        (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm
      rw [he_apply]
      simp only [eVec, hlt1, ↓reduceDIte]
      have hp1 := hpart1 j
      rw [hμ1, Real.sqrt_one, one_smul, hp_eq] at hp1
      exact hp1
  have hH₂_eq : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      if h : i + k - 1 - j.1 < n then
        Real.cos (α j) • e ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩ +
          Real.sin (α j) • e ⟨i + k - 1 - j.1, h⟩
      else e ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩) := by
    simp_rw [hgen]
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro x hx
      have hx2 : (⟨x, hx⟩ : H₂) = ∑ j : Fin i, (b.repr ⟨x, hx⟩).ofLp j • b j :=
        (b.sum_repr ⟨x, hx⟩).symm
      have hcoe := congrArg H₂.subtype hx2
      rw [map_sum] at hcoe
      change x = ∑ j : Fin i, (b.repr ⟨x, hx⟩).ofLp j • (b j : E) at hcoe
      rw [hcoe]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      exact (b j).2
  refine ⟨α, ⟨hα_mono, hα_mem, hα_zero, e, hH₁_eq, hH₂_eq⟩, ?_⟩
  rintro α' ⟨hα'_mono, hα'_mem, hα'_zero, e', hH₁', hH₂'⟩
  let w'Vec : Fin i → E := fun j ↦
    if h : i + k - 1 - j.1 < n then
      Real.cos (α' j) • e' ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩ +
        Real.sin (α' j) • e' ⟨i + k - 1 - j.1, h⟩
    else e' ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩
  have hw'Vec_orth : Orthonormal ℝ w'Vec := orthonormal_principal_pair_general e' hik hkn α'
  have hw'_mem (j : Fin i) : w'Vec j ∈ H₂ := hH₂'.symm ▸ Submodule.subset_span ⟨j, rfl⟩
  let w'Sub : Fin i → H₂ := fun j ↦ ⟨w'Vec j, hw'_mem j⟩
  have hw'_orth : Orthonormal ℝ w'Sub := hw'Vec_orth
  have hw'_span : ⊤ ≤ Submodule.span ℝ (Set.range w'Sub) := by
    intro v _
    have hv_mem : (v : E) ∈ Submodule.span ℝ (Set.range w'Vec) := hH₂' ▸ v.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    obtain ⟨c, hc⟩ := hv_mem
    have hsum : ∑ j : Fin i, c j • w'Sub j = v := by
      apply Subtype.ext
      change H₂.subtype (∑ j : Fin i, c j • w'Sub j) = (v : E)
      rw [map_sum]
      exact hc
    rw [← hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let w' : OrthonormalBasis (Fin i) ℝ H₂ := OrthonormalBasis.mk hw'_orth hw'_span
  have hw'_apply (j : Fin i) : (w' j : E) = w'Vec j :=
    congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk hw'_orth hw'_span) j)
  have hTw' (j : Fin i) : T (w' j) = (Real.cos (α' j) ^ 2) • w' j := by
    have he1 (r : Fin k) : e' ⟨r.1, lt_of_lt_of_le r.2 hkn⟩ ∈ H₁ :=
      hH₁'.symm ▸ Submodule.subset_span ⟨r, rfl⟩
    have he2 (l : Fin i) (hl : i + k - 1 - l.1 < n) : e' ⟨i + k - 1 - l.1, hl⟩ ∈ H₁ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      have hz' : z ∈ Submodule.span ℝ
          (Set.range fun r : Fin k ↦ e' ⟨r.1, lt_of_lt_of_le r.2 hkn⟩) := hH₁' ▸ hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hz'
      obtain ⟨d, rfl⟩ := hz'
      rw [sum_inner]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [inner_smul_left]
      have hne : (⟨r.1, lt_of_lt_of_le r.2 hkn⟩ : Fin n) ≠ ⟨i + k - 1 - l.1, hl⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [e'.orthonormal.2 hne, mul_zero]
    have hP1 : H₁.starProjection (w' j : E) =
        Real.cos (α' j) • e' ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩ := by
      rw [hw'_apply]
      dsimp [w'Vec]
      split_ifs with hj
      · rw [map_add, map_smul, map_smul,
          H₁.starProjection_eq_self_iff.mpr (he1 ⟨j.1, lt_of_lt_of_le j.2 hik⟩),
          H₁.starProjection_apply_eq_zero_iff.mpr (he2 j hj), smul_zero, add_zero]
      · rw [hα'_zero j (not_lt.mp hj), Real.cos_zero, one_smul,
          H₁.starProjection_eq_self_iff.mpr (he1 ⟨j.1, lt_of_lt_of_le j.2 hik⟩)]
    apply w'.repr.injective
    ext l
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp w'.orthonormal, mul_ite, mul_one,
      mul_zero]
    have hdot_w : ⟪w' l, T (w' j)⟫ = ⟪(w' l : E), H₁.starProjection (w' j : E)⟫ := by
      change ⟪(w' l : E), (H₂.orthogonalProjectionOnto (H₁.starProjection (w' j : E)) : E)⟫ = _
      rw [← H₂.starProjection_apply, real_inner_comm,
        inner_starProjection_eq_of_mem _ (w' l).2, real_inner_comm]
    rw [hdot_w, hP1, hw'_apply]
    dsimp [w'Vec]
    have hfin_eq : ((⟨l.1, lt_of_lt_of_le (lt_of_lt_of_le l.2 hik) hkn⟩ : Fin n) =
        ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩) ↔ l = j :=
      ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ h ▸ rfl⟩
    by_cases hl : i + k - 1 - l.1 < n
    · simp only [hl, ↓reduceDIte]
      rw [inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      have hdisj : (⟨i + k - 1 - l.1, hl⟩ : Fin n) ≠
          ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le j.2 hik) hkn⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [e'.orthonormal.2 hdisj, mul_zero, add_zero, orthonormal_iff_ite.mp e'.orthonormal]
      simp only [hfin_eq]
      by_cases hlj : l = j
      · subst hlj; simp [sq]
      · simp [hlj]
    · simp only [hl, ↓reduceDIte]
      rw [inner_smul_right, orthonormal_iff_ite.mp e'.orthonormal]
      simp only [hfin_eq]
      by_cases hlj : l = j
      · subst hlj; simp [hα'_zero l (not_lt.mp hl)]
      · simp [hlj]
  have hchar_diag (u : OrthonormalBasis (Fin i) ℝ H₂) (d : Fin i → ℝ)
      (hu : ∀ j, T (u j) = d j • u j) :
      T.charpoly = ∏ j : Fin i, (Polynomial.X - Polynomial.C (d j)) := by
    have hmat : LinearMap.toMatrix u.toBasis u.toBasis T = Matrix.diagonal d := by
      ext l j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hu j, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, ← OrthonormalBasis.coe_toBasis, u.toBasis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.diagonal_apply]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj, Ne.symm hlj]
    rw [← T.charpoly_toMatrix u.toBasis, hmat, Matrix.charpoly_diagonal]
  have hchar1 : T.charpoly = ∏ j : Fin i, (Polynomial.X - Polynomial.C (Real.cos (α' j) ^ 2)) :=
    hchar_diag w' (fun j ↦ Real.cos (α' j) ^ 2) hTw'
  have hchar2 : T.charpoly = ∏ j : Fin i, (Polynomial.X - Polynomial.C (Real.cos (α j) ^ 2)) := by
    have hμ_eq (j : Fin i) : μ j = Real.cos (α j) ^ 2 := by
      rw [hcos_α j, Real.sq_sqrt (hμ_nonneg j)]
    exact hchar_diag b (fun j ↦ Real.cos (α j) ^ 2) fun j ↦ by rw [← hμ_eq j, hT_apply j]
  have hcos_sq_anti (β : Fin i → ℝ) (hβm : Monotone β) (hβI : ∀ j, β j ∈ Set.Icc 0 (Real.pi / 2)) :
      Antitone (fun j ↦ Real.cos (β j) ^ 2) := by
    intro a b hab
    have hca : 0 ≤ Real.cos (β a) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hβI a).1, Real.pi_pos], (hβI a).2⟩
    have hcb : 0 ≤ Real.cos (β b) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hβI b).1, Real.pi_pos], (hβI b).2⟩
    have hle : Real.cos (β b) ≤ Real.cos (β a) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨(hβI a).1, (hβI a).2.trans (by linarith [Real.pi_pos])⟩
        ⟨(hβI b).1, (hβI b).2.trans (by linarith [Real.pi_pos])⟩ (hβm hab)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hcb, abs_of_nonneg hca]; exact hle)
  have hsq_eq := eq_of_prod_X_sub_C_eq_of_antitone
    (hcos_sq_anti α' hα'_mono hα'_mem) (hcos_sq_anti α hα_mono hα_mem) (hchar1.symm.trans hchar2)
  ext j
  have hsq_j : Real.cos (α' j) ^ 2 = Real.cos (α j) ^ 2 := congrFun hsq_eq j
  have hc1 : 0 ≤ Real.cos (α' j) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hα'_mem j).1, Real.pi_pos], (hα'_mem j).2⟩
  have hc2 : 0 ≤ Real.cos (α j) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hα_mem j).1, Real.pi_pos], (hα_mem j).2⟩
  have hcos_eq : Real.cos (α' j) = Real.cos (α j) := (sq_eq_sq₀ hc1 hc2).mp hsq_j
  exact Real.strictAntiOn_cos.injOn
    ⟨(hα'_mem j).1, (hα'_mem j).2.trans (by linarith [Real.pi_pos])⟩
    ⟨(hα_mem j).1, (hα_mem j).2.trans (by linarith [Real.pi_pos])⟩ hcos_eq

/-- Given subspaces `H₁, H₂ ≤ ℝⁿ` of dimensions `k` and `i ≤ k` with `i + k ≤ n`, there exists a
unique increasing sequence `α₀ ≤ ⋯ ≤ α_{i-1}` in `[0, π / 2]` and an orthonormal basis `e` of
`ℝⁿ` expressing `H₁` and `H₂` in Jordan principal-angle normal form. -/
theorem exists_principal_angles_basis {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n)
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₁ : Module.finrank ℝ H₁ = k) (hH₂ : Module.finrank ℝ H₂ = i) :
    ∃! α : Fin i → ℝ, Monotone α ∧ (∀ j, α j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      ∃ e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        H₁ = Submodule.span ℝ (Set.range fun r : Fin k ↦ e ⟨r.1, by omega⟩) ∧
        H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
          Real.cos (α j) • e ⟨j.1, by omega⟩ +
            Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩) := by
  have hkn : k ≤ n := by omega
  obtain ⟨α, ⟨hα_mono, hα_mem, _, e, hH₁_eq, hH₂_eq⟩, huniq⟩ :=
    exists_principal_angles_basis_general hik hkn H₁ H₂ hH₁ hH₂
  have hH₂_eq' : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩) := by
    refine hH₂_eq.trans ?_
    congr 2
    ext j
    have hlt : i + k - 1 - j.1 < n := by omega
    simp only [hlt, ↓reduceDIte]
  refine ⟨α, ⟨hα_mono, hα_mem, e, hH₁_eq, hH₂_eq'⟩, ?_⟩
  rintro α' ⟨hα'_mono, hα'_mem, e', hH₁', hH₂'⟩
  refine huniq α' ⟨hα'_mono, hα'_mem, fun j hj ↦ (by omega : False).elim, e', hH₁', ?_⟩
  refine hH₂'.trans ?_
  congr 2
  ext j
  have hlt : i + k - 1 - j.1 < n := by omega
  simp only [hlt, ↓reduceDIte]

/-- In a principal-angle orthonormal basis `e` (`i ≤ k`, `i + k ≤ n`), any `x ∈ ℝⁿ` decomposes
with `ρ j ∈ ℝ`, `θ j ∈ [0, 2π)`, `y₁ ∈ span{e_i, ..., e_{k-1}}`, and `y₂ ∈ (H₁ ⊔ H₂)ᗮ`. -/
theorem exists_principal_angles_representation
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n) (α : Fin i → ℝ)
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₁ : H₁ = Submodule.span ℝ (Set.range fun r : Fin k ↦ e ⟨r.1, by omega⟩))
    (hH₂ : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (ρ θ : Fin i → ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin n)),
      (∀ j, θ j ∈ Set.Ico 0 (2 * Real.pi)) ∧
      y₁ ∈ Submodule.span ℝ (Set.range fun r : Fin (k - i) ↦ e ⟨i + r.1, by omega⟩) ∧
      y₂ ∈ (H₁ ⊔ H₂)ᗮ ∧
      x = (∑ j : Fin i, ρ j • (Real.cos (θ j) • e ⟨j.1, by omega⟩ +
        Real.sin (θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) + y₁ + y₂ := by
  let a : Fin i → ℝ := fun j ↦ (e.repr x).ofLp ⟨j.1, by omega⟩
  let b : Fin i → ℝ := fun j ↦ (e.repr x).ofLp ⟨i + k - 1 - j.1, by omega⟩
  let ρ : Fin i → ℝ := fun j ↦ Real.sqrt (a j ^ 2 + b j ^ 2)
  let θ : Fin i → ℝ := fun j ↦
    if a j = 0 ∧ b j = 0 then 0
    else if 0 ≤ b j then Real.arccos (a j / ρ j)
    else 2 * Real.pi - Real.arccos (a j / ρ j)
  let y₁ : EuclideanSpace ℝ (Fin n) :=
    ∑ r : Fin (k - i), (e.repr x).ofLp ⟨i + r.1, by omega⟩ • e ⟨i + r.1, by omega⟩
  let y₂ : EuclideanSpace ℝ (Fin n) :=
    ∑ r : Fin (n - (i + k)), (e.repr x).ofLp ⟨i + k + r.1, by omega⟩ • e ⟨i + k + r.1, by omega⟩
  refine ⟨ρ, θ, y₁, y₂, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp [θ]
    split_ifs with h0 hb
    · exact ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩
    · exact ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
    · have hbn : b j < 0 := lt_of_not_ge hb
      have hρ : 0 < ρ j := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (a j)])
      have hdiv : |a j / ρ j| < 1 := by
        rw [abs_div, abs_of_pos hρ, div_lt_one hρ]
        have hlt : a j ^ 2 < ρ j ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          linarith [sq_pos_of_ne_zero hbn.ne]
        nlinarith [abs_nonneg (a j), sq_abs (a j), hρ]
      have harc_pos : 0 < Real.arccos (a j / ρ j) :=
        Real.arccos_pos.mpr (abs_lt.mp hdiv).2
      have harc_lt : Real.arccos (a j / ρ j) < Real.pi :=
        Real.arccos_lt_pi.mpr (abs_lt.mp hdiv).1
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
  · exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rw [Submodule.mem_orthogonal]
    intro w hw
    have hw_sub : w ∈ Submodule.span ℝ (Set.range fun m : Fin (i + k) ↦ e ⟨m.1, by omega⟩) := by
      have hH₁_sub : H₁ ≤
          Submodule.span ℝ (Set.range fun m : Fin (i + k) ↦ e ⟨m.1, by omega⟩) := by
        rw [hH₁]
        refine Submodule.span_mono ?_
        rintro _ ⟨r, rfl⟩
        exact ⟨⟨r.1, by omega⟩, rfl⟩
      have hH₂_sub : H₂ ≤
          Submodule.span ℝ (Set.range fun m : Fin (i + k) ↦ e ⟨m.1, by omega⟩) := by
        rw [hH₂, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i + k - 1 - j.1, by omega⟩, rfl⟩))
      exact (sup_le hH₁_sub hH₂_sub) hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_sub
    obtain ⟨c, rfl⟩ := hw_sub
    simp only [y₂, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
    have hne : (⟨m.1, by omega⟩ : Fin n) ≠ ⟨i + k + r.1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [e.orthonormal.2 hne, mul_zero]
  · have hcos_sin (j : Fin i) :
        ρ j * Real.cos (θ j) = a j ∧ ρ j * Real.sin (θ j) = b j := by
      dsimp [θ]
      split_ifs with h0 hb
      · simp [ρ, h0.1, h0.2]
      · have hρ : 0 < ρ j := by
          apply Real.sqrt_pos.mpr
          by_contra hle
          push Not at hle
          have hsq : a j ^ 2 + b j ^ 2 = 0 := le_antisymm hle (by positivity)
          exact h0 ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg (a j), sq_nonneg (b j)]),
            sq_eq_zero_iff.mp (by linarith [sq_nonneg (a j), sq_nonneg (b j)])⟩
        have hle : |a j / ρ j| ≤ 1 := by
          rw [abs_div, abs_of_pos hρ, div_le_one hρ]
          have hsq : a j ^ 2 ≤ ρ j ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
            linarith [sq_nonneg (b j)]
          nlinarith [abs_nonneg (a j), sq_abs (a j), hρ]
        have hca : Real.cos (Real.arccos (a j / ρ j)) = a j / ρ j :=
          Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2
        have hsa : Real.sin (Real.arccos (a j / ρ j)) = b j / ρ j := by
          rw [Real.sin_arccos, div_pow, one_sub_div (pow_ne_zero 2 hρ.ne')]
          have hnum : ρ j ^ 2 - a j ^ 2 = b j ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; ring
          rw [hnum, ← div_pow, Real.sqrt_sq (div_nonneg hb hρ.le)]
        exact ⟨by rw [hca, mul_div_cancel₀ _ hρ.ne'], by rw [hsa, mul_div_cancel₀ _ hρ.ne']⟩
      · have hbn : b j < 0 := lt_of_not_ge hb
        have hρ : 0 < ρ j := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (a j)])
        have hle : |a j / ρ j| ≤ 1 := by
          rw [abs_div, abs_of_pos hρ, div_le_one hρ]
          have hsq : a j ^ 2 ≤ ρ j ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
            linarith [sq_nonneg (b j)]
          nlinarith [abs_nonneg (a j), sq_abs (a j), hρ]
        have hca : Real.cos (2 * Real.pi - Real.arccos (a j / ρ j)) = a j / ρ j := by
          rw [Real.cos_two_pi_sub, Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2]
        have hsa : Real.sin (2 * Real.pi - Real.arccos (a j / ρ j)) = b j / ρ j := by
          rw [Real.sin_two_pi_sub, Real.sin_arccos, div_pow, one_sub_div (pow_ne_zero 2 hρ.ne')]
          have hnum : ρ j ^ 2 - a j ^ 2 = b j ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; ring
          rw [hnum, ← div_pow, Real.sqrt_sq_eq_abs, abs_of_neg (div_neg_of_neg_of_pos hbn hρ),
            neg_neg]
        exact ⟨by rw [hca, mul_div_cancel₀ _ hρ.ne'], by rw [hsa, mul_div_cancel₀ _ hρ.ne']⟩
    apply e.repr.injective
    ext m
    rw [e.repr_apply_apply ((∑ j : Fin i, ρ j • (Real.cos (θ j) • e ⟨j.1, by omega⟩ +
      Real.sin (θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) + y₁ + y₂) m,
      inner_add_right, inner_add_right, inner_sum]
    have hterm1 : ∀ j : Fin i,
        ⟪e m, ρ j • (Real.cos (θ j) • e ⟨j.1, by omega⟩ +
          Real.sin (θ j) • e ⟨i + k - 1 - j.1, by omega⟩)⟫ =
        (if m.1 = j.1 then a j else 0) + (if m.1 = i + k - 1 - j.1 then b j else 0) := fun j ↦ by
      rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
        orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp e.orthonormal,
        mul_add, ← mul_assoc, ← mul_assoc, (hcos_sin j).1, (hcos_sin j).2]
      simp [Fin.ext_iff]
    have hterm2 : ⟪e m, y₁⟫ =
        ∑ r : Fin (k - i), if m.1 = i + r.1 then (e.repr x).ofLp ⟨i + r.1, by omega⟩ else 0 := by
      dsimp [y₁]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      simp [Fin.ext_iff]
    have hterm3 : ⟪e m, y₂⟫ =
        ∑ r : Fin (n - (i + k)),
          if m.1 = i + k + r.1 then (e.repr x).ofLp ⟨i + k + r.1, by omega⟩ else 0 := by
      dsimp [y₂]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
      simp [Fin.ext_iff]
    simp_rw [hterm1]
    rw [Finset.sum_add_distrib, hterm2, hterm3]
    by_cases hm1 : m.1 < i
    · have hs1a : (∑ j : Fin i, if m.1 = j.1 then a j else 0) = (e.repr x).ofLp m := by
        rw [Finset.sum_eq_single ⟨m.1, hm1⟩]
        · simp [a]
        · intro j _ hne
          exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext h.symm)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs1b : (∑ j : Fin i, if m.1 = i + k - 1 - j.1 then b j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      have hs2 : (∑ r : Fin (k - i),
          if m.1 = i + r.1 then (e.repr x).ofLp ⟨i + r.1, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      have hs3 : (∑ r : Fin (n - (i + k)),
          if m.1 = i + k + r.1 then (e.repr x).ofLp ⟨i + k + r.1, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hs1a, hs1b, hs2, hs3]; ring
    · by_cases hm2 : m.1 < k
      · have hs1a : (∑ j : Fin i, if m.1 = j.1 then a j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have hs1b : (∑ j : Fin i, if m.1 = i + k - 1 - j.1 then b j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        have hs2 : (∑ r : Fin (k - i),
            if m.1 = i + r.1 then (e.repr x).ofLp ⟨i + r.1, by omega⟩ else 0) =
            (e.repr x).ofLp m := by
          rw [Finset.sum_eq_single ⟨m.1 - i, by omega⟩]
          · have heq : (⟨i + (m.1 - i), by omega⟩ : Fin n) = m := Fin.ext (by dsimp; omega)
            rw [ite_eq_left_iff.mpr fun h ↦ (h (by dsimp; omega)).elim, heq]
          · intro r _ hne
            exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext (by dsimp; omega))).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hs3 : (∑ r : Fin (n - (i + k)),
            if m.1 = i + k + r.1 then (e.repr x).ofLp ⟨i + k + r.1, by omega⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        rw [hs1a, hs1b, hs2, hs3]; ring
      · by_cases hm3 : m.1 < i + k
        · have hs1a : (∑ j : Fin i, if m.1 = j.1 then a j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
          have hs1b : (∑ j : Fin i, if m.1 = i + k - 1 - j.1 then b j else 0) =
              (e.repr x).ofLp m := by
            rw [Finset.sum_eq_single ⟨i + k - 1 - m.1, by omega⟩]
            · have heq : (⟨i + k - 1 - (i + k - 1 - m.1), by omega⟩ : Fin n) = m :=
                Fin.ext (by dsimp; omega)
              rw [ite_eq_left_iff.mpr fun h ↦ (h (by dsimp; omega)).elim]
              simpa [b] using congrArg (e.repr x).ofLp heq
            · intro j _ hne
              exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext (by dsimp; omega))).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hs2 : (∑ r : Fin (k - i),
              if m.1 = i + r.1 then (e.repr x).ofLp ⟨i + r.1, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
          have hs3 : (∑ r : Fin (n - (i + k)),
              if m.1 = i + k + r.1 then (e.repr x).ofLp ⟨i + k + r.1, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
          rw [hs1a, hs1b, hs2, hs3]; ring
        · have hs1a : (∑ j : Fin i, if m.1 = j.1 then a j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
          have hs1b : (∑ j : Fin i, if m.1 = i + k - 1 - j.1 then b j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
          have hs2 : (∑ r : Fin (k - i),
              if m.1 = i + r.1 then (e.repr x).ofLp ⟨i + r.1, by omega⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
          have hs3 : (∑ r : Fin (n - (i + k)),
              if m.1 = i + k + r.1 then (e.repr x).ofLp ⟨i + k + r.1, by omega⟩ else 0) =
              (e.repr x).ofLp m := by
            rw [Finset.sum_eq_single ⟨m.1 - (i + k), by omega⟩]
            · have heq : (⟨i + k + (m.1 - (i + k)), by omega⟩ : Fin n) = m :=
                Fin.ext (by dsimp; omega)
              rw [ite_eq_left_iff.mpr fun h ↦ (h (by dsimp; omega)).elim, heq]
            · intro r _ hne
              exact ite_eq_right_iff.mpr fun h ↦ (hne (Fin.ext (by dsimp; omega))).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs1a, hs1b, hs2, hs3]; ring

private theorem two_cos_sub_mul_cos_sub_cos (a t : ℝ) :
    2 * Real.cos (a - t) * Real.cos a - Real.cos t = Real.cos (2 * a - t) := by
  rw [Real.cos_sub, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
  ring

private theorem two_cos_sub_mul_sin_sub_sin (a t : ℝ) :
    2 * Real.cos (a - t) * Real.sin a - Real.sin t = Real.sin (2 * a - t) := by
  rw [Real.cos_sub, Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul']
  linear_combination Real.sin t * Real.cos_sq_add_sin_sq a

/-- Action of the reflection `R_{H₁}` on a vector expressed in the principal-angle frame. -/
theorem pr_two_i_reflections_H₁
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n) (ρ θ : Fin i → ℝ)
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₁ : H₁ = Submodule.span ℝ (Set.range fun r : Fin k ↦ e ⟨r.1, by omega⟩))
    {y₁ y₂ x : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ Submodule.span ℝ (Set.range fun r : Fin (k - i) ↦ e ⟨i + r.1, by omega⟩))
    (hy₂ : y₂ ∈ (H₁ ⊔ H₂)ᗮ)
    (hx : x = (∑ j : Fin i, ρ j • (Real.cos (θ j) • e ⟨j.1, by omega⟩ +
      Real.sin (θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) + y₁ + y₂) :
    H₁.reflection x =
      (∑ j : Fin i, ρ j • (Real.cos (-θ j) • e ⟨j.1, by omega⟩ +
        Real.sin (-θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) + y₁ - y₂ := by
  have he_mem (r : Fin k) : e ⟨r.1, by omega⟩ ∈ H₁ :=
    hH₁.symm ▸ Submodule.subset_span ⟨r, rfl⟩
  have he_orth (j : Fin i) : e ⟨i + k - 1 - j.1, by omega⟩ ∈ H₁ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hz' : z ∈ Submodule.span ℝ (Set.range fun r : Fin k ↦ e ⟨r.1, by omega⟩) := hH₁ ▸ hz
    rw [Submodule.mem_span_range_iff_exists_fun] at hz'
    obtain ⟨c, rfl⟩ := hz'
    rw [sum_inner]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [inner_smul_left]
    have hne : (⟨r.1, by omega⟩ : Fin n) ≠ ⟨i + k - 1 - j.1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [e.orthonormal.2 hne, mul_zero]
  have hy₁_mem : y₁ ∈ H₁ := by
    have hsub : Submodule.span ℝ (Set.range fun r : Fin (k - i) ↦ e ⟨i + r.1, by omega⟩) ≤ H₁ := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact he_mem ⟨i + r.1, by omega⟩
    exact hsub hy₁
  have hy₂_orth : y₂ ∈ H₁ᗮ := Submodule.orthogonal_le le_sup_left hy₂
  rw [hx, map_add, map_add, map_sum, Submodule.reflection_mem_subspace_eq_self hy₁_mem,
    reflection_eq_neg_of_mem_orthogonal hy₂_orth, ← sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_add, map_smul, map_smul,
    Submodule.reflection_mem_subspace_eq_self (he_mem ⟨j.1, by omega⟩),
    reflection_eq_neg_of_mem_orthogonal (he_orth j),
    Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]

/-- Action of the reflection `R_{H₂}` on a vector expressed in the principal-angle frame. -/
theorem pr_two_i_reflections_H₂
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n) (α ρ θ : Fin i → ℝ)
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₂ : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩))
    {y₁ y₂ x : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ Submodule.span ℝ (Set.range fun r : Fin (k - i) ↦ e ⟨i + r.1, by omega⟩))
    (hy₂ : y₂ ∈ (H₁ ⊔ H₂)ᗮ)
    (hx : x = (∑ j : Fin i, ρ j • (Real.cos (θ j) • e ⟨j.1, by omega⟩ +
      Real.sin (θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) + y₁ + y₂) :
    H₂.reflection x =
      (∑ j : Fin i, ρ j • (Real.cos (2 * α j - θ j) • e ⟨j.1, by omega⟩ +
        Real.sin (2 * α j - θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) - y₁ - y₂ := by
  let u : Fin i → EuclideanSpace ℝ (Fin n) := fun j ↦
    Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩
  have hu_orth : Orthonormal ℝ u := orthonormal_principal_pair e hik hikn α
  have hproj : H₂.starProjection x = ∑ j : Fin i, ⟪u j, x⟫ • u j := by
    rw [hH₂]
    exact starProjection_span_orthonormal u hu_orth x
  have hdot (j : Fin i) : ⟪u j, x⟫ = ρ j * Real.cos (α j - θ j) := by
    have hdot_y₁ : ⟪u j, y₁⟫ = 0 := by
      rw [Submodule.mem_span_range_iff_exists_fun] at hy₁
      obtain ⟨c, rfl⟩ := hy₁
      rw [inner_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [inner_smul_right]
      have h1 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨i + r.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have h2 : (⟨i + k - 1 - j.1, by omega⟩ : Fin n) ≠ ⟨i + r.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [u, inner_add_left, inner_smul_left, e.orthonormal.2 h1, e.orthonormal.2 h2]
    have hdot_y₂ : ⟪u j, y₂⟫ = 0 := by
      have hu_mem : u j ∈ H₁ ⊔ H₂ :=
        Submodule.mem_sup_right (hH₂.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
      exact Submodule.inner_right_of_mem_orthogonal hu_mem hy₂
    rw [hx, inner_add_right, inner_add_right, hdot_y₁, hdot_y₂, add_zero, add_zero, inner_sum]
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_right]
      have hdisj1 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨i + k - 1 - j.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hdisj2 : (⟨i + k - 1 - j.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := hdisj1.symm
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, e.orthonormal.2 hdisj1, e.orthonormal.2 hdisj2,
        real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow, mul_one, mul_zero, add_zero,
        zero_add]
      rw [Real.cos_sub]
      ring
    · intro l _ hlj
      rw [inner_smul_right]
      have h1 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨l.1, by omega⟩ := fun h ↦
        hlj (Fin.ext (by simpa using congrArg Fin.val h)).symm
      have h2 : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨i + k - 1 - l.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have h3 : (⟨i + k - 1 - j.1, by omega⟩ : Fin n) ≠ ⟨l.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have h4 : (⟨i + k - 1 - j.1, by omega⟩ : Fin n) ≠ ⟨i + k - 1 - l.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; exact hlj (Fin.ext (by omega)).symm
      simp [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        e.orthonormal.2 h1, e.orthonormal.2 h2, e.orthonormal.2 h3, e.orthonormal.2 h4]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [Submodule.reflection_apply, hproj]
  simp_rw [hdot]
  rw [hx]
  have hsum_eq :
      (∑ j : Fin i, (2 : ℝ) • ((ρ j * Real.cos (α j - θ j)) • u j)) -
        (∑ j : Fin i, ρ j • (Real.cos (θ j) • e ⟨j.1, by omega⟩ +
          Real.sin (θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) =
      ∑ j : Fin i, ρ j • (Real.cos (2 * α j - θ j) • e ⟨j.1, by omega⟩ +
        Real.sin (2 * α j - θ j) • e ⟨i + k - 1 - j.1, by omega⟩) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [u]
    have h1 := two_cos_sub_mul_cos_sub_cos (α j) (θ j)
    have h2 := two_cos_sub_mul_sin_sub_sin (α j) (θ j)
    rw [← h1, ← h2]
    module
  have hnat : (2 : ℕ) • (∑ j : Fin i, (ρ j * Real.cos (α j - θ j)) • u j) =
      ∑ j : Fin i, (2 : ℝ) • ((ρ j * Real.cos (α j - θ j)) • u j) := by
    rw [← Finset.smul_sum, two_nsmul, two_smul]
  have hsub_assoc (A B C D : EuclideanSpace ℝ (Fin n)) : A - (B + C + D) = (A - B) - C - D := by
    abel
  rw [hnat, hsub_assoc, hsum_eq]

/-- Iterated action of `R_{H₂} ∘ R_{H₁}` on a vector expressed in the principal-angle frame. -/
theorem pr_two_i_reflections_pow
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n) (α ρ θ : Fin i → ℝ)
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₁ : H₁ = Submodule.span ℝ (Set.range fun r : Fin k ↦ e ⟨r.1, by omega⟩))
    (hH₂ : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩))
    {y₁ y₂ x : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ Submodule.span ℝ (Set.range fun r : Fin (k - i) ↦ e ⟨i + r.1, by omega⟩))
    (hy₂ : y₂ ∈ (H₁ ⊔ H₂)ᗮ)
    (hx : x = (∑ j : Fin i, ρ j • (Real.cos (θ j) • e ⟨j.1, by omega⟩ +
      Real.sin (θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) + y₁ + y₂) (m : ℕ) :
    ((H₂.reflection * H₁.reflection) ^ m) x =
      (∑ j : Fin i, ρ j • (Real.cos (2 * m * α j + θ j) • e ⟨j.1, by omega⟩ +
        Real.sin (2 * m * α j + θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) +
        ((-1 : ℝ) ^ m) • y₁ + y₂ := by
  induction m with
  | zero =>
    simp [hx]
  | succ m ih =>
    rw [pow_succ']
    change H₂.reflection (H₁.reflection (((H₂.reflection * H₁.reflection) ^ m) x)) = _
    have hy₁m : ((-1 : ℝ) ^ m) • y₁ ∈
        Submodule.span ℝ (Set.range fun r : Fin (k - i) ↦ e ⟨i + r.1, by omega⟩) :=
      Submodule.smul_mem _ _ hy₁
    have hstep1 := pr_two_i_reflections_H₁ e hik hikn ρ (fun j ↦ 2 * m * α j + θ j)
      H₁ H₂ hH₁ hy₁m hy₂ ih
    have hstep1' : H₁.reflection (((H₂.reflection * H₁.reflection) ^ m) x) =
        (∑ j : Fin i, ρ j • (Real.cos (-(2 * m * α j + θ j)) • e ⟨j.1, by omega⟩ +
          Real.sin (-(2 * m * α j + θ j)) • e ⟨i + k - 1 - j.1, by omega⟩)) +
          ((-1 : ℝ) ^ m) • y₁ + (-y₂) := by
      rw [hstep1, sub_eq_add_neg]
    have hy₂neg : -y₂ ∈ (H₁ ⊔ H₂)ᗮ := Submodule.neg_mem _ hy₂
    have hstep2 := pr_two_i_reflections_H₂ e hik hikn α ρ (fun j ↦ -(2 * m * α j + θ j))
      H₁ H₂ hH₂ hy₁m hy₂neg hstep1'
    rw [hstep2]
    have hang (j : Fin i) : 2 * α j - -(2 * m * α j + θ j) =
        2 * ((m + 1 : ℕ) : ℝ) * α j + θ j := by
      push_cast; ring
    simp_rw [hang]
    rw [sub_neg_eq_add, sub_eq_add_neg, ← neg_smul, pow_succ, mul_neg_one]

/-- Formulas for `R_{H₁} x`, `R_{H₂} x`, and `(R_{H₂} ∘ R_{H₁})^m x` on a vector `x` expressed in
the principal-angle frame of `H₁` and `H₂`. -/
theorem pr_two_i_reflections
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ n) (α ρ θ : Fin i → ℝ)
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₁ : H₁ = Submodule.span ℝ (Set.range fun r : Fin k ↦ e ⟨r.1, by omega⟩))
    (hH₂ : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + k - 1 - j.1, by omega⟩))
    {y₁ y₂ x : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ ∈ Submodule.span ℝ (Set.range fun r : Fin (k - i) ↦ e ⟨i + r.1, by omega⟩))
    (hy₂ : y₂ ∈ (H₁ ⊔ H₂)ᗮ)
    (hx : x = (∑ j : Fin i, ρ j • (Real.cos (θ j) • e ⟨j.1, by omega⟩ +
      Real.sin (θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) + y₁ + y₂) :
    H₁.reflection x =
      (∑ j : Fin i, ρ j • (Real.cos (-θ j) • e ⟨j.1, by omega⟩ +
        Real.sin (-θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) + y₁ - y₂ ∧
    H₂.reflection x =
      (∑ j : Fin i, ρ j • (Real.cos (2 * α j - θ j) • e ⟨j.1, by omega⟩ +
        Real.sin (2 * α j - θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) - y₁ - y₂ ∧
    ∀ m : ℕ, ((H₂.reflection * H₁.reflection) ^ m) x =
      (∑ j : Fin i, ρ j • (Real.cos (2 * m * α j + θ j) • e ⟨j.1, by omega⟩ +
        Real.sin (2 * m * α j + θ j) • e ⟨i + k - 1 - j.1, by omega⟩)) +
        ((-1 : ℝ) ^ m) • y₁ + y₂ :=
  ⟨pr_two_i_reflections_H₁ e hik hikn ρ θ H₁ H₂ hH₁ hy₁ hy₂ hx,
   pr_two_i_reflections_H₂ e hik hikn α ρ θ H₁ H₂ hH₂ hy₁ hy₂ hx,
   pr_two_i_reflections_pow e hik hikn α ρ θ H₁ H₂ hH₁ hH₂ hy₁ hy₂ hx⟩

/-- Action of `(R_{H₂} ∘ R_{H₁})^m` on the principal-angle orthonormal basis vectors when
`dim H₁ = dim H₂ = i` and `2 * i ≤ n`. -/
theorem pr_two_i_reflections_pow_basis
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i : ℕ} (hi2 : 2 * i ≤ n) (α : Fin i → ℝ)
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₁ : H₁ = Submodule.span ℝ (Set.range fun r : Fin i ↦ e ⟨r.1, by omega⟩))
    (hH₂ : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨2 * i - 1 - j.1, by omega⟩))
    (m : ℕ) :
    (∀ j : Fin i, ((H₂.reflection * H₁.reflection) ^ m) (e ⟨j.1, by omega⟩) =
      Real.cos (2 * m * α j) • e ⟨j.1, by omega⟩ +
        Real.sin (2 * m * α j) • e ⟨2 * i - 1 - j.1, by omega⟩) ∧
    (∀ j : Fin i, ((H₂.reflection * H₁.reflection) ^ m) (e ⟨2 * i - 1 - j.1, by omega⟩) =
      -Real.sin (2 * m * α j) • e ⟨j.1, by omega⟩ +
        Real.cos (2 * m * α j) • e ⟨2 * i - 1 - j.1, by omega⟩) ∧
    (∀ r : Fin n, 2 * i ≤ r.1 → ((H₂.reflection * H₁.reflection) ^ m) (e r) = e r) := by
  have hikn : i + i ≤ n := by omega
  have hH₂' : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + i - 1 - j.1, by omega⟩) := by
    have hfun : (fun j : Fin i ↦
        Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨i + i - 1 - j.1, by omega⟩) =
        (fun j : Fin i ↦
        Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨2 * i - 1 - j.1, by omega⟩) := by
      ext j
      have hidx : (⟨i + i - 1 - j.1, by omega⟩ : Fin n) = ⟨2 * i - 1 - j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
    rwa [hfun]
  have hy₁0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
      Submodule.span ℝ (Set.range fun r : Fin (i - i) ↦ e ⟨i + r.1, by omega⟩) :=
    Submodule.zero_mem _
  have hy₂0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (H₁ ⊔ H₂)ᗮ := Submodule.zero_mem _
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun r hr ↦ ?_⟩
  · have hx : e ⟨j.1, by omega⟩ =
        (∑ l : Fin i, (if l = j then (1 : ℝ) else 0) •
          (Real.cos 0 • e ⟨l.1, by omega⟩ + Real.sin 0 • e ⟨i + i - 1 - l.1, by omega⟩)) +
          0 + 0 := by
      rw [add_zero, add_zero, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hpow := pr_two_i_reflections_pow e le_rfl hikn α
      (fun l ↦ if l = j then 1 else 0) (fun _ ↦ 0) H₁ H₂ hH₁ hH₂' hy₁0 hy₂0 hx m
    rw [hpow, smul_zero, add_zero, add_zero, Finset.sum_eq_single j]
    · have hidx : (⟨i + i - 1 - j.1, by omega⟩ : Fin n) = ⟨2 * i - 1 - j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hidx]
    · intro l _ hlj; simp [hlj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · have hx : e ⟨2 * i - 1 - j.1, by omega⟩ =
        (∑ l : Fin i, (if l = j then (1 : ℝ) else 0) •
          (Real.cos (Real.pi / 2) • e ⟨l.1, by omega⟩ +
            Real.sin (Real.pi / 2) • e ⟨i + i - 1 - l.1, by omega⟩)) + 0 + 0 := by
      rw [add_zero, add_zero, Finset.sum_eq_single j]
      · have hidx : (⟨i + i - 1 - j.1, by omega⟩ : Fin n) = ⟨2 * i - 1 - j.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp [hidx]
      · intro l _ hlj; simp [hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hpow := pr_two_i_reflections_pow e le_rfl hikn α
      (fun l ↦ if l = j then 1 else 0) (fun _ ↦ Real.pi / 2) H₁ H₂ hH₁ hH₂' hy₁0 hy₂0 hx m
    rw [hpow, smul_zero, add_zero, add_zero, Finset.sum_eq_single j]
    · have hidx : (⟨i + i - 1 - j.1, by omega⟩ : Fin n) = ⟨2 * i - 1 - j.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hidx, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    · intro l _ hlj; simp [hlj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · have her : e r ∈ (H₁ ⊔ H₂)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw_sub : w ∈ Submodule.span ℝ (Set.range fun t : Fin (2 * i) ↦ e ⟨t.1, by omega⟩) := by
        have h1 : H₁ ≤ Submodule.span ℝ (Set.range fun t : Fin (2 * i) ↦ e ⟨t.1, by omega⟩) := by
          rw [hH₁]
          refine Submodule.span_mono ?_
          rintro _ ⟨t, rfl⟩
          exact ⟨⟨t.1, by omega⟩, rfl⟩
        have h2 : H₂ ≤ Submodule.span ℝ (Set.range fun t : Fin (2 * i) ↦ e ⟨t.1, by omega⟩) := by
          rw [hH₂, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          refine Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 * i - 1 - j.1, by omega⟩, rfl⟩))
        exact (sup_le h1 h2) hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw_sub
      obtain ⟨c, rfl⟩ := hw_sub
      rw [sum_inner]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [inner_smul_left]
      have hne : (⟨t.1, by omega⟩ : Fin n) ≠ r := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [e.orthonormal.2 hne, mul_zero]
    have hx : e r =
        (∑ l : Fin i, (0 : ℝ) •
          (Real.cos 0 • e ⟨l.1, by omega⟩ + Real.sin 0 • e ⟨i + i - 1 - l.1, by omega⟩)) +
          0 + e r := by
      simp
    have hpow := pr_two_i_reflections_pow e le_rfl hikn α
      (fun _ ↦ 0) (fun _ ↦ 0) H₁ H₂ hH₁ hH₂' hy₁0 her hx m
    simpa using hpow

end PrincipalAngles

end Papers.arxiv_2202_04004

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04295.GegenbauerPos

/-!
# Orthogonal Majorants and Spherical Design Index Criteria (Section 2, Lemmas 4.4–4.5)

Formalizes Borodachov Lemma 4.4 (`perpendicular`, `exists_orthogonal_poly_le`), Lemma 4.5
(`design`, `sum_sum_gegenbauerPoly_eq_zero_iff`), the antipodal odd-index property, and the
Section 2 characterization of spherical $m$-designs via `indexSet d ω`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Quadrature Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2210_04295

/-! ### 1. Orthogonal Majorant Polynomial (Lemma 4.4) -/

/-- **Lemma 4.4 (`perpendicular`)**: under `\eqref{sumsq}` and derivative nonnegativity on
`(-1, 1)`, there exists $\lambda \in \mathbb{P}_{2m}$ orthogonal to $P_{2m-2}^{(d)}$, interpolating
$f$ at $t_1,\dots,t_m$, and bounded above by $f$ on $[-1, 1]$ (strictly off $\{t_1,\dots,t_m\}$
when $f^{(2m)} > 0$ on $(-1, 1)$). -/
theorem exists_orthogonal_poly_le {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) {t : Fin m → ℝ}
    (ht : StrictMono t) (ht_mem : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1)
    (hsum1 : (∑ i : Fin m, t i) < t ⟨m - 1, by omega⟩ / 2)
    (hsum2 : (∑ i : Fin m, t i ^ 2) - 2 * (∑ i : Fin m, t i) ^ 2 <
      ((m : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (m : ℝ) + (d : ℝ) - 3))
    {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 2 * m,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d2 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 2) (fun v ↦ (f v).toReal) u)
    (hf_d1 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m - 1) (fun v ↦ (f v).toReal) u)
    (hf_d0 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      0 ≤ iteratedDeriv (2 * m) (fun v ↦ (f v).toReal) u) :
    ∃ lam : ℝ[X],
      lam.natDegree ≤ 2 * m ∧
      gegenbauerInner d lam (gegenbauerPoly d (2 * m - 2)) = 0 ∧
      (∀ i : Fin m, ((lam.eval (t i) : ℝ) : EReal) = f (t i)) ∧
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, ((lam.eval u : ℝ) : EReal) ≤ f u) ∧
      ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv (2 * m) (fun v ↦ (f v).toReal) u) →
        ∀ u ∈ Set.Icc (-1 : ℝ) 1, u ∉ Set.range t → ((lam.eval u : ℝ) : EReal) < f u) := by
  let g : ℝ → ℝ := fun u ↦ (f u).toReal
  obtain ⟨⟨a, b⟩, ⟨h0, h1⟩, _⟩ :=
    existsUnique_newtonHermite_coeffs (by omega : 1 ≤ m) ht.injective g
  dsimp only at h0 h1
  have h1_deriv : ∀ j : Fin m, (newtonHermitePoly t a b).derivative.eval (t j) = deriv g (t j) :=
    h1
  let idxLast : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨⟨cm, hcm, hca⟩, ⟨dm, hdm, hdb⟩⟩ := newtonHermite_coeffs_deriv_strictMono ht isOpen_Ioo
    (convex_Ioo (-1) 1) ht_mem hf_diff h0 h1_deriv idxLast (by simp [idxLast]; omega)
  have hcm_Ioo : cm ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨(ht_mem ⟨0, by omega⟩).1.trans hcm.1, hcm.2.trans (ht_mem idxLast).2⟩
  have hdm_Ioo : dm ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨(ht_mem ⟨0, by omega⟩).1.trans hdm.1, hdm.2.trans (ht_mem idxLast).2⟩
  have ham_nonneg : 0 ≤ a idxLast := by
    rw [hca, show 2 * (idxLast : ℕ) = 2 * m - 2 by simp [idxLast]; omega]
    exact div_nonneg (hf_d2 cm hcm_Ioo) (Nat.cast_nonneg _)
  have hbm_nonneg : 0 ≤ b idxLast := by
    rw [hdb, show 2 * (idxLast : ℕ) + 1 = 2 * m - 1 by simp [idxLast]; omega]
    exact div_nonneg (hf_d1 dm hdm_Ioo) (Nat.cast_nonneg _)
  let Q₀ := newtonProd t (m - 1)
  let Q₁ := (X - C (t idxLast)) * newtonProd t (m - 1)
  let Q₂ := newtonProd t m
  obtain ⟨hi0, hi1, hi2⟩ := gegenbauerInner_Q_pos hd hm hsum1 hsum2
  let i0 := gegenbauerInner d (gegenbauerPoly d (2 * m - 2)) Q₀
  let i1 := gegenbauerInner d (gegenbauerPoly d (2 * m - 2)) Q₁
  let i2 := gegenbauerInner d (gegenbauerPoly d (2 * m - 2)) Q₂
  let β₀ : ℝ := -(i0 / i2)
  let β₁ : ℝ := -(i1 / i2)
  have hβ0 : β₀ < 0 := neg_neg_of_pos (div_pos hi0 hi2)
  change 0 < i1 at hi1
  change 0 < i2 at hi2
  have hβ1 : β₁ < 0 := neg_neg_of_pos (div_pos hi1 hi2)
  let lam : ℝ[X] := newtonHermitePoly t a b + C (a idxLast * β₀ + b idxLast * β₁) * Q₂
  refine ⟨lam, ?_, ?_, ?_, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (newtonHermitePoly_natDegree_le t a b).trans (by omega)
    · exact (natDegree_C_mul_le _ _).trans (newtonProd_natDegree_le t m)
  · have hsplit := newtonHermitePoly_split_last (by omega : 1 ≤ m) t a b
    have hlam_eq : lam = partialNewtonHermitePoly t a b (m - 1) +
        C (a idxLast) * (Q₀ + C β₀ * Q₂) + C (b idxLast) * (Q₁ + C β₁ * Q₂) := by
      dsimp only [lam, Q₀, Q₁, idxLast]
      rw [hsplit]
      simp only [map_add, map_mul]
      ring
    rw [hlam_eq, gegenbauerInner_add_left hd, gegenbauerInner_add_left hd,
      gegenbauerInner_smul_left, gegenbauerInner_smul_left]
    have hp_orth : gegenbauerInner d (partialNewtonHermitePoly t a b (m - 1))
        (gegenbauerPoly d (2 * m - 2)) = 0 := by
      rw [gegenbauerInner_symm]
      exact gegenbauerInner_eq_zero_of_natDegree_lt hd
        ((partialNewtonHermitePoly_natDegree_le t a b (m - 1)).trans_lt (by omega))
    have hq0_orth : gegenbauerInner d (Q₀ + C β₀ * Q₂) (gegenbauerPoly d (2 * m - 2)) = 0 := by
      rw [gegenbauerInner_add_left hd, gegenbauerInner_smul_left,
        gegenbauerInner_symm d Q₀, gegenbauerInner_symm d Q₂]
      change i0 + β₀ * i2 = 0
      dsimp only [β₀]
      rw [neg_mul, div_mul_cancel₀ _ hi2.ne', add_neg_cancel]
    have hq1_orth : gegenbauerInner d (Q₁ + C β₁ * Q₂) (gegenbauerPoly d (2 * m - 2)) = 0 := by
      rw [gegenbauerInner_add_left hd, gegenbauerInner_smul_left,
        gegenbauerInner_symm d Q₁, gegenbauerInner_symm d Q₂]
      change i1 + β₁ * i2 = 0
      dsimp only [β₁]
      rw [neg_mul, div_mul_cancel₀ _ hi2.ne', add_neg_cancel]
    rw [hp_orth, hq0_orth, hq1_orth, mul_zero, mul_zero, add_zero, add_zero]
  · intro i
    have hq2_i : Q₂.eval (t i) = 0 := newtonProd_eval_at_lt t i.isLt
    have hlam_i : lam.eval (t i) = (f (t i)).toReal := by
      dsimp only [lam, g] at h0 ⊢
      simp [hq2_i, h0 i]
    rw [hlam_i]
    exact EReal.coe_toReal (hf_top (t i) (ht_mem i))
      (hf_bot (t i) (Set.Ioo_subset_Icc_self (ht_mem i)))
  · intro u hu
    have hcoef : a idxLast * β₀ + b idxLast * β₁ ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ham_nonneg hβ0.le)
        (mul_nonpos_of_nonneg_of_nonpos hbm_nonneg hβ1.le)
    have hlam_le : lam.eval u ≤ (newtonHermitePoly t a b).eval u := by
      dsimp only [lam]
      rw [eval_add, eval_mul, eval_C]
      linarith [mul_nonpos_of_nonpos_of_nonneg hcoef (newtonProd_eval_nonneg t m u)]
    exact (EReal.coe_le_coe_iff.mpr hlam_le).trans
      (newtonHermite_ereal_le (by omega : 1 ≤ m) ht.injective ht_mem hf_bot hf_top hf_cont hf_tend
        hf_diff h0 h1_deriv hf_d0 u hu)
  · intro hf_strict u hu hu_not
    have hcoef : a idxLast * β₀ + b idxLast * β₁ ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ham_nonneg hβ0.le)
        (mul_nonpos_of_nonneg_of_nonpos hbm_nonneg hβ1.le)
    have hlam_le : lam.eval u ≤ (newtonHermitePoly t a b).eval u := by
      dsimp only [lam]
      rw [eval_add, eval_mul, eval_C]
      linarith [mul_nonpos_of_nonpos_of_nonneg hcoef (newtonProd_eval_nonneg t m u)]
    exact (EReal.coe_le_coe_iff.mpr hlam_le).trans_lt
      (newtonHermite_ereal_lt (by omega : 1 ≤ m) ht.injective ht_mem hf_bot hf_top hf_cont hf_tend
        hf_diff h0 h1_deriv hf_strict u hu hu_not)

/-! ### 2. Index Sets, Antipodal Property, and Spherical Design Criterion -/

section

open MvPolynomial (harmonicSubmodule sphericalHarmonicSubmodule sphericalHarmonicLpSubmodule
  sphericalHarmonicEquivLp zonalHarmonic sphereEval)

private lemma finrank_harmonicSubmodule_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    0 < Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega)]
    simp [Nat.multichoose_zero_right]
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl]
    simp
  · obtain ⟨e, rfl⟩ : ∃ e : ℕ, n = e + 2 := ⟨n - 2, by omega⟩
    rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    have h1 : (d + 1).multichoose (e + 2) = (d + e + 2).choose (e + 2) := by
      rw [Nat.multichoose_eq]; congr 1; omega
    have h0 : (d + 1).multichoose e = (d + e).choose e := by
      rw [Nat.multichoose_eq]; congr 1; omega
    have hstep1 : (d + e + 2).choose (e + 2) =
        (d + e + 1).choose (e + 1) + (d + e + 1).choose (e + 2) :=
      Nat.choose_succ_succ (d + e + 1) (e + 1)
    have hstep2 : (d + e + 1).choose (e + 1) = (d + e).choose e + (d + e).choose (e + 1) :=
      Nat.choose_succ_succ (d + e) e
    have hpos : 0 < (d + e).choose (e + 1) := Nat.choose_pos (by omega)
    omega

private lemma exists_sphericalHarmonic_kernel_decomp {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (Y : J → UnitSphere d → ℝ),
      ∀ u v : UnitSphere d,
        (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
          (gegenbauerPoly d n).eval
            ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        ∑ k : J, Y k u * Y k v := by
  let S := sphericalHarmonicLpSubmodule (Fin (d + 1)) n
  let b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  refine ⟨Fin (Module.finrank ℝ S), inferInstance,
    fun k u ↦ ((sphericalHarmonicEquivLp n).symm (b k) : C(UnitSphere d, ℝ)) u,
    fun u v ↦ ?_⟩
  have h1 := InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
    (D := d + 1) (by omega) n v u
  have h2 := MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis n b v u
  rw [gegenbauerPoly_def]
  exact h1.symm.trans h2

/-- **Lemma 4.5 (`design`)**: for $d \ge 1$ and $n \in \mathbb{N}$,
$\sum_{i,j=1}^N P_n^{(d)}(x_i \cdot x_j) = 0$ if and only if
$\sum_{i=1}^N P_n^{(d)}(x \cdot x_i) = 0$ for all $x \in S^d$. -/
theorem sum_sum_gegenbauerPoly_eq_zero_iff {d N : ℕ} (hd : 1 ≤ d) (n : ℕ)
    (ω : Fin N → UnitSphere d) :
    (∑ i : Fin N, ∑ j : Fin N,
      (gegenbauerPoly d n).eval
        ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0) ↔
    ∀ x : UnitSphere d,
      ∑ i : Fin N,
        (gegenbauerPoly d n).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  constructor
  · intro hsum
    obtain ⟨J, _, Y, hpair⟩ := exists_sphericalHarmonic_kernel_decomp hd n
    let m : ℝ := (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos hd n)
    have hquad : ∑ k : J, (∑ i : Fin N, Y k (ω i)) ^ 2 = 0 := by
      have hmul : m * ∑ i : Fin N, ∑ j : Fin N, (gegenbauerPoly d n).eval
          ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
          ∑ k : J, (∑ i : Fin N, Y k (ω i)) ^ 2 := by
        have hstep : m * ∑ i : Fin N, ∑ j : Fin N, (gegenbauerPoly d n).eval
            ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
            ∑ i : Fin N, ∑ j : Fin N, ∑ k : J, Y k (ω i) * Y k (ω j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact hpair (ω i) (ω j)
        rw [hstep]
        calc ∑ i : Fin N, ∑ j : Fin N, ∑ k : J, Y k (ω i) * Y k (ω j)
            = ∑ i : Fin N, ∑ k : J, ∑ j : Fin N, Y k (ω i) * Y k (ω j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ k : J, ∑ i : Fin N, ∑ j : Fin N, Y k (ω i) * Y k (ω j) := Finset.sum_comm
          _ = ∑ k : J, (∑ i : Fin N, Y k (ω i)) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
      rw [← hmul, hsum, mul_zero]
    have hcoeff_zero : ∀ k : J, ∑ i : Fin N, Y k (ω i) = 0 := fun k ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad k
        (mem_univ k))
    intro x
    have hmx : m * ∑ i : Fin N, (gegenbauerPoly d n).eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
      calc m * ∑ i : Fin N, (gegenbauerPoly d n).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫
          = ∑ i : Fin N, ∑ k : J, Y k (ω i) * Y k x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm]
              exact hpair (ω i) x
        _ = ∑ k : J, (∑ i : Fin N, Y k (ω i)) * Y k x := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [hcoeff_zero k, zero_mul]
    exact (mul_eq_zero.mp hmx).resolve_left hm_pos.ne'
  · intro hall
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simpa only [real_inner_comm] using hall (ω i)

theorem mem_indexSet_iff_forall_sum_eq_zero {d N : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (ω : Fin N → UnitSphere d) :
    n ∈ indexSet d ω ↔
      ∀ x : UnitSphere d,
        ∑ i : Fin N, (gegenbauerPoly d n).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  rw [mem_indexSet_iff, and_iff_right hn]
  exact sum_sum_gegenbauerPoly_eq_zero_iff hd n ω

theorem mem_indexSetFinset_iff_forall_sum_eq_zero {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (UnitSphere d)) :
    n ∈ indexSetFinset d S ↔
      ∀ x : UnitSphere d,
        ∑ y ∈ S, (gegenbauerPoly d n).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  rw [indexSetFinset_eq_indexSet S e, mem_indexSet_iff_forall_sum_eq_zero hd hn]
  refine forall_congr' fun x ↦ ?_
  rw [← Finset.sum_coe_sort S]
  have hsum := Equiv.sum_comp e fun y : S ↦ (gegenbauerPoly d n).eval
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫
  rw [hsum]

/-- An injective antipodal configuration $\omega_N \subset S^d$ has every odd positive integer in
its index set $\mathcal{I}_d(\omega_N)$. -/
theorem odd_mem_indexSet_of_isAntipodal {d N : ℕ} {ω : Fin N → UnitSphere d}
    (hinj : Function.Injective ω) (hant : IsAntipodal ω) {n : ℕ} (hn : Odd n) :
    n ∈ indexSet d ω := by
  rw [mem_indexSet_iff]
  refine ⟨hn.pos, ?_⟩
  rw [isAntipodal_iff] at hant
  let σ : Fin N → Fin N := fun i ↦ Classical.choose (hant i)
  have hσ_spec : ∀ i : Fin N,
      (ω (σ i) : EuclideanSpace ℝ (Fin (d + 1))) = -(ω i : EuclideanSpace ℝ (Fin (d + 1))) :=
    fun i ↦ Classical.choose_spec (hant i)
  have hσ_inj : Function.Injective σ := fun i j h ↦ by
    have hv : -(ω i : EuclideanSpace ℝ (Fin (d + 1))) = -(ω j : EuclideanSpace ℝ (Fin (d + 1))) :=
      (hσ_spec i).symm.trans ((congrArg (fun k ↦ (ω k : EuclideanSpace ℝ (Fin (d + 1)))) h).trans
        (hσ_spec j))
    exact hinj (Subtype.ext (neg_inj.mp hv))
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  set S : ℝ := ∑ i : Fin N, ∑ j : Fin N,
    (gegenbauerPoly d n).eval
      ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫
  have heq : S = -S := by
    calc S = ∑ i : Fin N, ∑ j : Fin N,
          (gegenbauerPoly d n).eval
            ⟪(ω (σ i) : EuclideanSpace ℝ (Fin (d + 1))),
              (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
          symm
          exact Fintype.sum_bijective σ hσ_bij _ _ fun _ ↦ rfl
      _ = ∑ i : Fin N, ∑ j : Fin N,
            -((gegenbauerPoly d n).eval
              ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
                (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hσ_spec i, inner_neg_left, gegenbauerPoly_eval_neg, hn.neg_one_pow]
          ring
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  linarith

/-- Antipodal finite subset variant: if $S \subset S^d$ is closed under negation, every odd
positive integer lies in `indexSetFinset d S`. -/
theorem odd_mem_indexSetFinset_of_isAntipodal {d : ℕ} {S : Finset (UnitSphere d)}
    (hant : ∀ x ∈ S, ∃ y ∈ S,
      (y : EuclideanSpace ℝ (Fin (d + 1))) = -(x : EuclideanSpace ℝ (Fin (d + 1))))
    {n : ℕ} (hn : Odd n) :
    n ∈ indexSetFinset d S := by
  let e : Fin S.card ≃ S := (Finset.equivFin S).symm
  rw [indexSetFinset_eq_indexSet S e]
  refine odd_mem_indexSet_of_isAntipodal (fun i j h ↦ e.injective (Subtype.ext h)) ?_ hn
  rw [isAntipodal_iff]
  intro i
  obtain ⟨y, hyS, hy⟩ := hant (e i).1 (e i).2
  refine ⟨e.symm ⟨y, hyS⟩, ?_⟩
  simp [hy]

/-- **Section 2 Theorem**: for $d \ge 1$ and $N \ge 1$, a configuration $\omega_N \subset S^d$ is
a spherical $m$-design if and only if $\{1, 2, \dots, m\} \subseteq \mathcal{I}_d(\omega_N)$. -/
theorem isSphericalDesign_iff_Icc_subset_indexSet {d m N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (ω : Fin N → UnitSphere d) :
    IsSphericalDesign d m ω ↔ Set.Icc 1 m ⊆ indexSet d ω := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hdes n hn_mem
    obtain ⟨hn1, hnm⟩ := hn_mem
    rw [mem_indexSet_iff_forall_sum_eq_zero hd hn1]
    intro x
    obtain ⟨P, hP_mem, hP_eq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      (MvPolynomial.zonalHarmonic n x).2
    have hP_hom : P.IsHomogeneous n := (MvPolynomial.mem_harmonicSubmodule_iff.mp hP_mem).1
    have h1_mem : (1 : MvPolynomial (Fin (d + 1)) ℝ) ∈
        MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ 0 :=
      MvPolynomial.mem_harmonicSubmodule_iff.mpr
        ⟨MvPolynomial.isHomogeneous_one _ ℝ, by simpa using MvPolynomial.laplacian_C (1 : ℝ)⟩
    have hint0 : ∫ y, sphereEval P y ∂(sphereProbMeasure d) = 0 := by
      simpa [sphereProbMeasure_def] using
        MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hP_mem h1_mem
          (by omega)
    have hdes_P := (isSphericalDesign_iff d m ω).mp hdes |>.2 P (hP_hom.totalDegree_le.trans hnm)
    rw [hint0] at hdes_P
    have hsum_P : ∑ i : Fin N, sphereEval P (ω i) = 0 :=
      (mul_eq_zero.mp hdes_P.symm).resolve_left (inv_ne_zero hN_ne)
    have hz_sum :
        (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
          ∑ i : Fin N, (gegenbauerPoly d n).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin N, (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
              (gegenbauerPoly d n).eval
                ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫
          = ∑ i : Fin N, (zonalHarmonic n x : C(UnitSphere d, ℝ)) (ω i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_comm, gegenbauerPoly_def]
              exact (InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
                (by omega) n x (ω i)).symm
        _ = ∑ i : Fin N, sphereEval P (ω i) := by rw [← hP_eq]
        _ = 0 := hsum_P
    exact (mul_eq_zero.mp hz_sum).resolve_left
      (Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_pos hd n).ne')
  · intro hsub
    rw [isSphericalDesign_iff]
    refine ⟨hN, fun P hP ↦ ?_⟩
    let T : Submodule ℝ C(UnitSphere d, ℝ) :=
      { carrier := {f : C(UnitSphere d, ℝ) |
          ∫ y, f y ∂(sphereProbMeasure d) = (N : ℝ)⁻¹ * ∑ i : Fin N, f (ω i)}
        add_mem' := fun {f g} hf hg ↦ by
          have hfi : Integrable f (sphereProbMeasure d) :=
            f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hgi : Integrable g (sphereProbMeasure d) :=
            g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at hf hg ⊢
          rw [integral_add hfi hgi, hf, hg, Finset.sum_add_distrib, mul_add]
        zero_mem' := by simp
        smul_mem' := fun c {f} hf ↦ by
          simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul] at hf ⊢
          rw [integral_const_mul, hf, ← Finset.mul_sum]
          ring }
    have hbi : (⨆ (n : ℕ) (_ : n ≤ m), sphericalHarmonicSubmodule (Fin (d + 1)) n) ≤ T := by
      refine iSup_le fun n ↦ iSup_le fun hnm f hf ↦ ?_
      change ∫ y, f y ∂(sphereProbMeasure d) = (N : ℝ)⁻¹ * ∑ i : Fin N, f (ω i)
      obtain ⟨Q, hQ_mem, hQ_eq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf
      have hQ_hom : Q.IsHomogeneous n := (MvPolynomial.mem_harmonicSubmodule_iff.mp hQ_mem).1
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · have hQ_deg : Q.totalDegree = 0 := Nat.eq_zero_of_le_zero hQ_hom.totalDegree_le
        have hQ_C := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ_deg
        have hf_const : ∀ y : UnitSphere d, f y = MvPolynomial.constantCoeff Q := fun y ↦ by
          rw [← hQ_eq, hQ_C]; simp
        simp_rw [hf_const]
        rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
          ENNReal.toReal_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne]
      · have hn_idx : n ∈ indexSet d ω := hsub ⟨hn1, hnm⟩
        have hall_sum := (mem_indexSet_iff_forall_sum_eq_zero hd hn1 ω).mp hn_idx
        have h1_mem : (1 : MvPolynomial (Fin (d + 1)) ℝ) ∈
            MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ 0 :=
          MvPolynomial.mem_harmonicSubmodule_iff.mpr
            ⟨MvPolynomial.isHomogeneous_one _ ℝ, by simpa using MvPolynomial.laplacian_C (1 : ℝ)⟩
        have hint0 : ∫ y, f y ∂(sphereProbMeasure d) = 0 := by
          rw [← hQ_eq]
          simpa [sphereProbMeasure_def] using
            MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hQ_mem h1_mem
              (by omega)
        let Y : sphericalHarmonicSubmodule (Fin (d + 1)) n := ⟨f, hf⟩
        have hY_sum : ∑ i : Fin N, f (ω i) = 0 := by
          have hrep (i : Fin N) :
              f (ω i) = ∫ u, (zonalHarmonic n (ω i) : C(UnitSphere d, ℝ)) u *
                (Y : C(UnitSphere d, ℝ)) u ∂(sphereProbMeasure d) := by
            rw [sphereProbMeasure_def]
            exact (MvPolynomial.integral_zonalHarmonic_mul n (ω i) Y).symm
          simp_rw [hrep]
          have hint (i : Fin N) :
              Integrable (fun u : UnitSphere d ↦
                (zonalHarmonic n (ω i) : C(UnitSphere d, ℝ)) u *
                  (Y : C(UnitSphere d, ℝ)) u) (sphereProbMeasure d) :=
            (((zonalHarmonic n (ω i) : C(UnitSphere d, ℝ)).continuous.mul
              Y.1.continuous).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
          rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint i]
          have hsum_fn : (fun u : UnitSphere d ↦
              ∑ i : Fin N, (zonalHarmonic n (ω i) : C(UnitSphere d, ℝ)) u *
                (Y : C(UnitSphere d, ℝ)) u) = 0 := by
            funext u
            rw [← Finset.sum_mul]
            have hzu : ∑ i : Fin N, (zonalHarmonic n (ω i) : C(UnitSphere d, ℝ)) u = 0 := by
              have hfin : (∑ i : Fin N, (zonalHarmonic n (ω i) : C(UnitSphere d, ℝ)) u) =
                  (Module.finrank ℝ (harmonicSubmodule (Fin (d + 1)) ℝ n) : ℝ) *
                    ∑ i : Fin N, (gegenbauerPoly d n).eval
                      ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
                        (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [gegenbauerPoly_def]
                exact InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
                  (by omega) n (ω i) u
              rw [hfin, hall_sum u, mul_zero]
            rw [hzu, zero_mul]
            rfl
          rw [hsum_fn]
          simp
        rw [hint0, hY_sum, mul_zero]
    exact hbi (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP)

end

end Papers.arxiv_2210_04295

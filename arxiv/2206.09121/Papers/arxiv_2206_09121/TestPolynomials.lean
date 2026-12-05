module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Polishchuk, Chen Wang, "Linear
   subspaces in cubic hypersurfaces", arXiv:2206.09121, https://arxiv.org/abs/2206.09121, DOI:
   https://doi.org/10.1007/s11856-024-2675-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09121.SliceRankBounds

/-!
# Test Cubics `f_n` and Quadratic Lower Bounds on `c(r)` (Section 3.2)

This module formalizes Section 3.2 of `arXiv:2206.09121v1`, computing the exact slice rank
`rk(f_n) = n - 1` and minimal-subspace span dimension `dim_K L_{f_n} = n + n.choose 2` of the test
cubic polynomials
`f_n = ∑_{1 ≤ i < j ≤ n} x_i x_j y_{ij}`
over an arbitrary field `K` (of any characteristic, finite or infinite), and deducing the quadratic
lower bound on `c(r)` as well as `c(1) = 3`.

## Main declarations

* `Papers.arxiv_2206_09121.sliceRank_testCubic`: `sliceRank (testCubic K n) = n - 1` for `2 ≤ n`.
* `Papers.arxiv_2206_09121.finrank_linearSubspaceSpan_testCubic`:
  `dim_K L_{f_n} = n + n.choose 2` for `2 ≤ n`.
* `Papers.arxiv_2206_09121.choose_add_one_le_maxCubicLinearSubspaceDim` and
  `Papers.arxiv_2206_09121.choose_add_le_maxCubicLinearSubspaceDim`: lower bounds
  `(r + 1).choose 2 + r + 1 ≤ c(r)` (`1 ≤ r`) and `(r + 1).choose 2 + r ≤ c(r)` (`∀ r`).
* `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_one`: exact value `c(1) = 3`.

## Source correspondence

* Section 1 (`main.tex:232-235`): `choose_add_le_maxCubicLinearSubspaceDim` and
  `maxCubicLinearSubspaceDim_one`.
* Section 3.2 (`main.tex:417-475`): `sliceRank_testCubic` and
  `finrank_linearSubspaceSpan_testCubic`.

## Formalization Notes

None in this module (the paper's geometric singular-locus codimension argument for
`P ∩ ⟨x_1, ..., x_n⟩ ≠ 0` is replaced by a characteristic-free linear-algebraic evaluation in
`MvPolynomial (Option (Fin n)) K`, establishing `\label{fn-prop}` over arbitrary fields).
-/

public section

namespace Papers.arxiv_2206_09121

noncomputable section

lemma submodule_finrank_pos_iff {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {P : Submodule K V} :
    0 < Module.finrank K P ↔ P ≠ ⊥ := by
  refine ⟨fun hpos hbot ↦ ?_, fun hne ↦
    Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)⟩
  rw [hbot, finrank_bot] at hpos
  exact lt_irrefl 0 hpos

lemma varLinearForm_mem_coordSubspace {σ K : Type*} [CommSemiring K] {S : Set σ} {i : σ}
    (hi : i ∈ S) :
    varLinearForm K i ∈ coordSubspace K S := by
  rw [coordSubspace_def]
  exact Submodule.subset_span ⟨i, hi, rfl⟩

lemma X_mem_linearIdeal_coordSubspace {σ K : Type*} [CommSemiring K] {S : Set σ} {i : σ}
    (hi : i ∈ S) :
    (MvPolynomial.X i : MvPolynomial σ K) ∈ linearIdeal (coordSubspace K S) := by
  rw [linearIdeal_coordSubspace]
  exact Ideal.subset_span ⟨i, hi, rfl⟩

lemma single_one_eq_iff {σ : Type*} {x y : σ} :
    Finsupp.single x (1 : ℕ) = Finsupp.single y (1 : ℕ) ↔ x = y := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have h1 : (Finsupp.single x (1 : ℕ)) x = (Finsupp.single y (1 : ℕ)) x := by rw [h]
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
  exact one_ne_zero h1

/-! ### Homogeneity and Explicit `(n - 1)`-Dimensional Witness Subspaces for `f_n` -/

lemma isHomogeneous_testCubic (K : Type*) [CommSemiring K] (n : ℕ) :
    (testCubic K n).IsHomogeneous 3 := by
  rw [testCubic_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ 3 fun p _ ↦
    ((MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)).mul
      (MvPolynomial.isHomogeneous_X K _)

/-- Coordinate variable set `{y_{ij}} ∪ {x_k : k ≠ i, j}` of size `n - 1` (`n ≥ 2`). -/
private def testVarFinset {n : ℕ} (p : {p : Fin n × Fin n // p.1 < p.2}) :
    Finset (TestVar n) :=
  insert (Sum.inr p)
    ((((Finset.univ : Finset (Fin n)).erase p.1.1).erase p.1.2).map ⟨Sum.inl, Sum.inl_injective⟩)

private lemma card_testVarFinset {n : ℕ} (hn : 2 ≤ n)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    (testVarFinset p).card = n - 1 := by
  have hnot : (Sum.inr p : TestVar n) ∉
      (((Finset.univ : Finset (Fin n)).erase p.1.1).erase p.1.2).map
        ⟨Sum.inl, Sum.inl_injective⟩ := by
    simp
  have hp2_mem : p.1.2 ∈ (Finset.univ : Finset (Fin n)).erase p.1.1 :=
    Finset.mem_erase.mpr ⟨ne_of_gt p.2, Finset.mem_univ _⟩
  rw [testVarFinset, Finset.card_insert_of_notMem hnot, Finset.card_map,
    Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem (Finset.mem_univ p.1.1),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma testCubic_mem_linearIdeal_testVarFinset {K : Type*} [CommRing K] {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    testCubic K n ∈ linearIdeal (coordSubspace K (testVarFinset p : Set (TestVar n))) := by
  rw [testCubic_def]
  refine Ideal.sum_mem _ fun q _ ↦ ?_
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_mem_left _ _
      (X_mem_linearIdeal_coordSubspace (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
  · have hnot_both : ¬ ((q.1.1 = p.1.1 ∨ q.1.1 = p.1.2) ∧ (q.1.2 = p.1.1 ∨ q.1.2 = p.1.2)) := by
      rintro ⟨h1, h2⟩
      have hlt_p := p.2
      have hlt_q := q.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, h2] at hlt_q; exact lt_irrefl _ hlt_q
      · exact hqp (Subtype.ext (Prod.ext h1 h2))
      · rw [h1, h2] at hlt_q; exact lt_asymm hlt_p hlt_q
      · rw [h1, h2] at hlt_q; exact lt_irrefl _ hlt_q
    by_cases hq1 : q.1.1 = p.1.1 ∨ q.1.1 = p.1.2
    · have hq2 : q.1.2 ≠ p.1.1 ∧ q.1.2 ≠ p.1.2 := by tauto
      have hmem2 : (Sum.inl q.1.2 : TestVar n) ∈ testVarFinset p := by
        rw [testVarFinset, Finset.mem_insert]
        right
        rw [Finset.mem_map]
        refine ⟨q.1.2, ?_, rfl⟩
        simp [hq2.1, hq2.2]
      have hx2 : (MvPolynomial.X (Sum.inl q.1.2) : MvPolynomial (TestVar n) K) ∈
          linearIdeal (coordSubspace K (testVarFinset p : Set (TestVar n))) :=
        X_mem_linearIdeal_coordSubspace hmem2
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx2)
    · push Not at hq1
      have hmem1 : (Sum.inl q.1.1 : TestVar n) ∈ testVarFinset p := by
        rw [testVarFinset, Finset.mem_insert]
        right
        rw [Finset.mem_map]
        refine ⟨q.1.1, ?_, rfl⟩
        simp [hq1.1, hq1.2]
      have hx1 : (MvPolynomial.X (Sum.inl q.1.1) : MvPolynomial (TestVar n) K) ∈
          linearIdeal (coordSubspace K (testVarFinset p : Set (TestVar n))) :=
        X_mem_linearIdeal_coordSubspace hmem1
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hx1)

private lemma sliceRank_testCubic_le {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    sliceRank (testCubic K n) ≤ n - 1 := by
  let p₀ : {p : Fin n × Fin n // p.1 < p.2} := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  calc
    sliceRank (testCubic K n) ≤
        Module.finrank K (coordSubspace K (testVarFinset p₀ : Set (TestVar n))) :=
      sliceRank_le_of_mem_linearIdeal (testCubic_mem_linearIdeal_testVarFinset p₀)
    _ = (testVarFinset p₀).card := finrank_coordSubspace (testVarFinset p₀)
    _ = n - 1 := card_testVarFinset hn p₀

/-! ### Base Case `n = 2` and Non-Trivial Intersection `P ∩ ⟨x_1, ..., x_n⟩ ≠ 0` -/

private lemma testCubic_two_ne_zero {K : Type*} [Field K] :
    testCubic K 2 ≠ 0 := by
  intro h0
  let p₀ : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  have huniq : ∀ p : {p : Fin 2 × Fin 2 // p.1 < p.2}, p = p₀ := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hab' : a.1 < b.1 := hab
    have ha : a.1 = 0 := by have := a.2; have := b.2; omega
    have hb : b.1 = 1 := by have := a.2; have := b.2; omega
    exact Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb))
  have hf2 : testCubic K 2 =
      MvPolynomial.X (Sum.inl (0 : Fin 2)) * MvPolynomial.X (Sum.inl (1 : Fin 2)) *
        MvPolynomial.X (Sum.inr p₀) := by
    rw [testCubic_def, Finset.sum_eq_single p₀]
    · intro p _ hp; exact (hp (huniq p)).elim
    · simp
  let d₀ : TestVar 2 →₀ ℕ :=
    Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inl (1 : Fin 2)) 1 +
      Finsupp.single (Sum.inr p₀) 1
  have hc1 : (testCubic K 2).coeff d₀ = 1 := by
    rw [hf2, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul, MvPolynomial.coeff_monomial]
    simp [d₀]
  have hc0 : (testCubic K 2).coeff d₀ = 0 := by rw [h0]; rfl
  exact one_ne_zero (hc1.symm.trans hc0)

private lemma surjective_of_transpose_injective {K α : Type*} [Field K] [Fintype α] {s : ℕ}
    (M : Fin s → α → K)
    (hinj : ∀ c : Fin s → K, (∀ a : α, ∑ k : Fin s, c k * M k a = 0) → c = 0) :
    Function.Surjective
      ({ toFun := fun w k ↦ ∑ a : α, M k a * w a
         map_add' := fun u v ↦ funext fun k ↦ by simp [mul_add, Finset.sum_add_distrib]
         map_smul' := fun r u ↦ funext fun k ↦ by
           simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           exact Finset.sum_congr rfl fun _ _ ↦ by ring } : (α → K) →ₗ[K] (Fin s → K)) := by
  classical
  let B : (α → K) →ₗ[K] (Fin s → K) :=
    { toFun := fun w k ↦ ∑ a : α, M k a * w a
      map_add' := fun u v ↦ funext fun k ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ funext fun k ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  rw [← LinearMap.range_eq_top]
  by_contra hne_top
  obtain ⟨U, hBU⟩ := Submodule.exists_isCompl (LinearMap.range B)
  have hU_ne : U ≠ ⊥ := by
    intro hU0
    have htop := hBU.sup_eq_top
    rw [hU0, sup_bot_eq] at htop
    exact hne_top htop
  obtain ⟨u, huU, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
    by_contra hall; push Not at hall
    exact hU_ne (eq_bot_iff.mpr fun x hx ↦ by rw [Submodule.mem_bot]; exact hall x hx)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin s, u k₀ ≠ 0 := Function.ne_iff.mp hu0
  let π := U.projection (LinearMap.range B) hBU.symm
  let L : (Fin s → K) →ₗ[K] K := (LinearMap.proj k₀).comp π
  let c : Fin s → K := fun k ↦ L (Pi.single k 1)
  have hc_zero : c = 0 := by
    refine hinj c fun a ↦ ?_
    have hBa : B (Pi.single a 1) ∈ LinearMap.range B := ⟨Pi.single a 1, rfl⟩
    have hL0 : L (B (Pi.single a 1)) = 0 := by
      dsimp [L]
      rw [U.projection_apply_of_mem_right hBU.symm hBa]
      rfl
    have hB_eq : B (Pi.single a 1) = ∑ k : Fin s, M k a • Pi.single k (1 : K) := by
      ext k
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [Pi.single_eq_of_ne hk'.symm]
      · simp
      · intro a' _ ha'; simp [Pi.single_eq_of_ne ha']
      · simp
    rw [hB_eq, map_sum] at hL0
    simpa [c, mul_comm] using hL0
  have hLu : L u = 0 := by
    have hu_sum : u = ∑ k : Fin s, u k • Pi.single k (1 : K) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; simp [Pi.single_eq_of_ne hk'.symm]
      · simp
    rw [hu_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hck : L (Pi.single k 1) = 0 := congrFun hc_zero k
    simp [hck]
  have hLu_ne : L u ≠ 0 := by
    dsimp [L]
    rw [U.projection_apply_of_mem_left hBU.symm huU]
    exact hk₀
  exact hLu_ne hLu

private lemma exists_mem_inf_inl_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    {P : Submodule K ↥(LinearForms (TestVar n) K)}
    (hdim : Module.finrank K P ≤ n - 2) (hfP : testCubic K n ∈ linearIdeal P) :
    ∃ ℓ ∈ P ⊓ coordSubspace K (Set.range (Sum.inl : Fin n → TestVar n)), ℓ ≠ 0 := by
  classical
  let Xsub := coordSubspace K (Set.range (Sum.inl : Fin n → TestVar n))
  by_contra hall
  push Not at hall
  have hPX : P ⊓ Xsub = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ by rw [Submodule.mem_bot]; exact hall x hx
  let Pairs := {p : Fin n × Fin n // p.1 < p.2}
  let s := Module.finrank K P
  let bP := Module.finBasis K P
  let M : Fin s → Pairs → K := fun k p ↦
    (bP k).1.1.coeff (Finsupp.single (Sum.inr p) 1)
  have hMT_inj : ∀ c : Fin s → K, (∀ p : Pairs, ∑ k : Fin s, c k * M k p = 0) → c = 0 := by
    intro c hc
    let y : P := ∑ k : Fin s, c k • bP k
    have hyX : (y : ↥(LinearForms (TestVar n) K)) ∈ Xsub := by
      have hlin := linearForm_eq_sum_X (y : ↥(LinearForms (TestVar n) K))
      rw [Fintype.sum_sum_type] at hlin
      have hR : (∑ p : Pairs,
          MvPolynomial.C ((y : ↥(LinearForms (TestVar n) K)).1.coeff
              (Finsupp.single (Sum.inr p : TestVar n) 1)) *
            MvPolynomial.X (Sum.inr p : TestVar n)) =
          (0 : MvPolynomial (TestVar n) K) := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hcp : (y : ↥(LinearForms (TestVar n) K)).1.coeff
            (Finsupp.single (Sum.inr p : TestVar n) 1) =
            ∑ k : Fin s, c k * M k p := by
          simp [y, M, SetLike.val_smul]
        rw [hcp, hc p, map_zero, zero_mul]
      rw [hR, add_zero] at hlin
      dsimp only [Xsub]
      rw [coordSubspace_def]
      have hsub_eq : (y : ↥(LinearForms (TestVar n) K)) =
          ∑ i : Fin n,
            ((y : ↥(LinearForms (TestVar n) K)).1.coeff (Finsupp.single (Sum.inl i) 1)) •
              varLinearForm K (Sum.inl i) := by
        ext1
        simpa [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul] using hlin
      rw [hsub_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, ⟨i, rfl⟩, rfl⟩)
    have hy0 : (y : ↥(LinearForms (TestVar n) K)) ∈ (⊥ : Submodule K _) := hPX ▸ ⟨y.2, hyX⟩
    rw [Submodule.mem_bot] at hy0
    have hy_eq : y = 0 := Subtype.ext hy0
    exact funext fun k ↦ Fintype.linearIndependent_iff.mp bP.linearIndependent c hy_eq k
  let B : (Pairs → K) →ₗ[K] (Fin s → K) :=
    { toFun := fun w k ↦ ∑ p : Pairs, M k p * w p
      map_add' := fun u v ↦ funext fun k ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ funext fun k ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hB_surj : Function.Surjective B := surjective_of_transpose_injective M hMT_inj
  have hlt_card : s < Fintype.card Pairs := by
    rw [card_lt_pairs, Nat.choose_two_right]
    have hmul : 2 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    have hdiv : n - 1 ≤ n * (n - 1) / 2 := by omega
    omega
  have hker_ne : LinearMap.ker B ≠ ⊥ := by
    intro hbot
    have hnull := LinearMap.finrank_range_add_finrank_ker B
    rw [LinearMap.range_eq_top.mpr hB_surj, finrank_top, hbot, finrank_bot, add_zero,
      Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at hnull
    omega
  obtain ⟨w, hw_ker, hw_ne⟩ : ∃ w ∈ LinearMap.ker B, w ≠ 0 := by
    by_contra hall'; push Not at hall'
    exact hker_ne (eq_bot_iff.mpr fun x hx ↦ by rw [Submodule.mem_bot]; exact hall' x hx)
  obtain ⟨p₀, hwp₀⟩ : ∃ p₀ : Pairs, w p₀ ≠ 0 := Function.ne_iff.mp hw_ne
  let r : Fin n → Pairs → K := fun i ↦
    Classical.choose (hB_surj fun k ↦ -(bP k).1.1.coeff (Finsupp.single (Sum.inl i) 1))
  have hr_spec : ∀ (i : Fin n) (k : Fin s),
      B (r i) k = -(bP k).1.1.coeff (Finsupp.single (Sum.inl i) 1) :=
    fun i k ↦ congrFun (Classical.choose_spec (hB_surj _)) k
  let φ : MvPolynomial (TestVar n) K →ₐ[K] MvPolynomial (Option (Fin n)) K :=
    MvPolynomial.aeval fun v ↦
      match v with
      | Sum.inl i => MvPolynomial.X (some i)
      | Sum.inr p =>
        MvPolynomial.C (w p) * MvPolynomial.X none +
          ∑ i : Fin n, MvPolynomial.C (r i p) * MvPolynomial.X (some i)
  have hφ_bP : ∀ k : Fin s, φ ((bP k).1 : MvPolynomial (TestVar n) K) = 0 := by
    intro k
    rw [linearForm_eq_sum_X (bP k).1, Fintype.sum_sum_type, map_add, map_sum, map_sum]
    have hsum_inr :
        (∑ p : Pairs,
          φ (MvPolynomial.C ((bP k).1.1.coeff (Finsupp.single (Sum.inr p) 1)) *
              MvPolynomial.X (Sum.inr p))) =
          (∑ p : Pairs, MvPolynomial.C (M k p * w p)) * MvPolynomial.X none +
            ∑ i : Fin n, (∑ p : Pairs, MvPolynomial.C (M k p * r i p)) *
              MvPolynomial.X (some i) := by
      calc
        (∑ p : Pairs, _) = ∑ p : Pairs,
            (MvPolynomial.C (M k p * w p) * MvPolynomial.X none +
              ∑ i : Fin n, MvPolynomial.C (M k p * r i p) * MvPolynomial.X (some i)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [φ, M, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            MvPolynomial.aeval_X, mul_add, Finset.mul_sum]
          congr 1
          · rw [← mul_assoc, ← MvPolynomial.C_mul]
          · exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← MvPolynomial.C_mul]
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    have hsum_inl :
        (∑ i : Fin n,
          φ (MvPolynomial.C ((bP k).1.1.coeff (Finsupp.single (Sum.inl i) 1)) *
              MvPolynomial.X (Sum.inl i))) =
          ∑ i : Fin n,
            MvPolynomial.C ((bP k).1.1.coeff (Finsupp.single (Sum.inl i) 1)) *
              MvPolynomial.X (some i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [φ]
    rw [hsum_inl, hsum_inr, ← add_assoc, add_comm _ (_ * MvPolynomial.X none), add_assoc,
      ← Finset.sum_add_distrib]
    have hBw : (∑ p : Pairs, MvPolynomial.C (M k p * w p)) =
        (0 : MvPolynomial (Option (Fin n)) K) := by
      rw [← map_sum]
      have h0 : B w k = 0 := congrFun (LinearMap.mem_ker.mp hw_ker) k
      simpa [B] using congrArg MvPolynomial.C h0
    rw [hBw, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← map_sum, ← add_mul, ← map_add]
    have hri := hr_spec i k
    have hsum0 : (bP k).1.1.coeff (Finsupp.single (Sum.inl i) 1) +
        ∑ p : Pairs, M k p * r i p = 0 := by
      change (bP k).1.1.coeff (Finsupp.single (Sum.inl i) 1) + B (r i) k = 0
      rw [hri, add_neg_cancel]
    rw [hsum0, map_zero, zero_mul]
  have hφ_ker : linearIdeal P ≤ RingHom.ker φ.toRingHom := by
    rw [linearIdeal_def, Ideal.span_le]
    rintro _ ⟨ℓ, hℓP, rfl⟩
    have hℓ_eq : (ℓ : MvPolynomial (TestVar n) K) =
        ∑ k : Fin s, MvPolynomial.C (bP.repr ⟨ℓ, hℓP⟩ k) * ((bP k).1 : MvPolynomial _ K) := by
      have h1 : (⟨ℓ, hℓP⟩ : P) = ∑ k : Fin s, bP.repr ⟨ℓ, hℓP⟩ k • bP k :=
        (bP.sum_repr ⟨ℓ, hℓP⟩).symm
      have h2 : (ℓ : MvPolynomial (TestVar n) K) =
          ((∑ k : Fin s, bP.repr ⟨ℓ, hℓP⟩ k • bP k : P).1 : MvPolynomial (TestVar n) K) :=
        congrArg (fun z : P ↦ (z.1 : MvPolynomial (TestVar n) K)) h1
      rw [h2, Submodule.coe_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [SetLike.val_smul, SetLike.val_smul, MvPolynomial.smul_eq_C_mul]
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hℓ_eq, map_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_mul, MvPolynomial.aeval_C, hφ_bP k, mul_zero]
  have hφ_f : φ (testCubic K n) = 0 := hφ_ker hfP
  let d₀ : Option (Fin n) →₀ ℕ :=
    Finsupp.single (some p₀.1.1) 1 + Finsupp.single (some p₀.1.2) 1 + Finsupp.single none 1
  have hcoeff_f : (φ (testCubic K n)).coeff d₀ = w p₀ := by
    rw [testCubic_def, map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single p₀]
    · simp only [φ, map_mul, MvPolynomial.aeval_X, mul_add, Finset.mul_sum]
      have hadd_c : ∀ g₁ g₂ : MvPolynomial (Option (Fin n)) K,
          (g₁ + g₂).coeff d₀ = g₁.coeff d₀ + g₂.coeff d₀ := fun _ _ ↦ rfl
      rw [hadd_c, MvPolynomial.coeff_sum]
      have hrest0 : (∑ i : Fin n,
          (MvPolynomial.X (some p₀.1.1) * MvPolynomial.X (some p₀.1.2) *
            (MvPolynomial.C (r i p₀) * MvPolynomial.X (some i))).coeff d₀) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hrew : MvPolynomial.X (some p₀.1.1) * MvPolynomial.X (some p₀.1.2) *
            (MvPolynomial.C (r i p₀) * MvPolynomial.X (some i)) =
            MvPolynomial.C (r i p₀) *
              (MvPolynomial.X (some p₀.1.1) * MvPolynomial.X (some p₀.1.2) *
                MvPolynomial.X (some i)) := by ring
        rw [hrew, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
          MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (some p₀.1.1) 1 + Finsupp.single (some p₀.1.2) 1 +
            Finsupp.single (some i) 1 ≠ d₀ := fun hEq ↦ by
          have := congrArg (fun m : Option (Fin n) →₀ ℕ ↦ m none) hEq
          simp [d₀] at this
        simp [hne]
      rw [hrest0, add_zero]
      have hrew1 : MvPolynomial.X (some p₀.1.1) * MvPolynomial.X (some p₀.1.2) *
          (MvPolynomial.C (w p₀) * MvPolynomial.X none) =
          MvPolynomial.C (w p₀) *
            (MvPolynomial.X (some p₀.1.1) * MvPolynomial.X (some p₀.1.2) *
              MvPolynomial.X none) := by ring
      rw [hrew1, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
        MvPolynomial.coeff_monomial]
      simp [d₀]
    · intro p _ hp
      simp only [φ, map_mul, MvPolynomial.aeval_X, mul_add, Finset.mul_sum]
      have hadd_c : ∀ g₁ g₂ : MvPolynomial (Option (Fin n)) K,
          (g₁ + g₂).coeff d₀ = g₁.coeff d₀ + g₂.coeff d₀ := fun _ _ ↦ rfl
      rw [hadd_c, MvPolynomial.coeff_sum]
      have hrest0 : (∑ i : Fin n,
          (MvPolynomial.X (some p.1.1) * MvPolynomial.X (some p.1.2) *
            (MvPolynomial.C (r i p) * MvPolynomial.X (some i))).coeff d₀) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hrew : MvPolynomial.X (some p.1.1) * MvPolynomial.X (some p.1.2) *
            (MvPolynomial.C (r i p) * MvPolynomial.X (some i)) =
            MvPolynomial.C (r i p) *
              (MvPolynomial.X (some p.1.1) * MvPolynomial.X (some p.1.2) *
                MvPolynomial.X (some i)) := by ring
        rw [hrew, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
          MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (some p.1.1) 1 + Finsupp.single (some p.1.2) 1 +
            Finsupp.single (some i) 1 ≠ d₀ := fun hEq ↦ by
          have := congrArg (fun m : Option (Fin n) →₀ ℕ ↦ m none) hEq
          simp [d₀] at this
        simp [hne]
      rw [hrest0, add_zero]
      have hrew1 : MvPolynomial.X (some p.1.1) * MvPolynomial.X (some p.1.2) *
          (MvPolynomial.C (w p) * MvPolynomial.X none) =
          MvPolynomial.C (w p) *
            (MvPolynomial.X (some p.1.1) * MvPolynomial.X (some p.1.2) *
              MvPolynomial.X none) := by ring
      rw [hrew1, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
        MvPolynomial.coeff_monomial]
      have hne_p : Finsupp.single (some p.1.1) 1 + Finsupp.single (some p.1.2) 1 +
          Finsupp.single none 1 ≠ d₀ := by
        intro hEq
        have hpair : Finsupp.single (some p.1.1 : Option (Fin n)) 1 +
            Finsupp.single (some p.1.2) 1 =
            Finsupp.single (some p₀.1.1) 1 + Finsupp.single (some p₀.1.2) 1 :=
          add_right_cancel hEq
        have hp_lt := p.2
        have hp₀_lt := p₀.2
        have hp1_mem : p.1.1 = p₀.1.1 ∨ p.1.1 = p₀.1.2 := by
          by_contra hnot; push Not at hnot
          have := congrArg (fun m : Option (Fin n) →₀ ℕ ↦ m (some p.1.1)) hpair
          simp [ne_of_lt hp_lt, hnot.1.symm, hnot.2.symm] at this
        have hp2_mem : p.1.2 = p₀.1.1 ∨ p.1.2 = p₀.1.2 := by
          by_contra hnot; push Not at hnot
          have := congrArg (fun m : Option (Fin n) →₀ ℕ ↦ m (some p.1.2)) hpair
          simp [(ne_of_lt hp_lt).symm, hnot.1.symm, hnot.2.symm] at this
        rcases hp1_mem with h1 | h1 <;> rcases hp2_mem with h2 | h2
        · rw [h1, h2] at hp_lt; exact lt_irrefl _ hp_lt
        · exact hp (Subtype.ext (Prod.ext h1 h2))
        · rw [h1, h2] at hp_lt; exact lt_asymm hp₀_lt hp_lt
        · rw [h1, h2] at hp_lt; exact lt_irrefl _ hp_lt
      simp [hne_p]
    · simp
  have h0d : (φ (testCubic K n)).coeff d₀ = 0 := by rw [hφ_f]; rfl
  exact hwp₀ (hcoeff_f.symm.trans h0d)

/-! ### Inductive Specialization Along `x_{i₀} = ∑_{a} c_a x_a` and `y_{*, i₀} = 0` -/

private lemma exists_succAbove_eq_of_ne {m : ℕ} (i₀ j : Fin (m + 1)) (hj : j ≠ i₀) :
    ∃ a : Fin m, i₀.succAbove a = j := by
  by_cases hlt : j.1 < i₀.1
  · refine ⟨⟨j.1, by have := i₀.2; omega⟩, ?_⟩
    have hlt' : (⟨j.1, by have := i₀.2; omega⟩ : Fin m).castSucc < i₀ := hlt
    rw [Fin.succAbove_of_castSucc_lt i₀ _ hlt']
    rfl
  · have hgt : i₀.1 < j.1 := by
      have hne_val : j.1 ≠ i₀.1 := fun hv ↦ hj (Fin.ext hv)
      omega
    refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, ?_⟩
    have hle' : i₀ ≤ (⟨j.1 - 1, by have := j.2; omega⟩ : Fin m).castSucc := by
      change i₀.1 ≤ j.1 - 1; omega
    rw [Fin.succAbove_of_le_castSucc i₀ _ hle']
    ext; dsimp; omega

private lemma erase_univ_eq_image_succAbove {m : ℕ} (i₀ : Fin (m + 1)) :
    (Finset.univ : Finset (Fin (m + 1))).erase i₀ = Finset.univ.image i₀.succAbove := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, and_true, true_and]
  exact ⟨fun hj ↦ exists_succAbove_eq_of_ne i₀ j hj,
    fun ⟨a, ha⟩ ↦ ha ▸ Fin.succAbove_ne i₀ a⟩

private lemma sliceRank_testCubic_step {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m)
    (ih : m - 1 ≤ sliceRank (testCubic K m)) :
    m ≤ sliceRank (testCubic K (m + 1)) := by
  classical
  by_contra hlt
  have hle : sliceRank (testCubic K (m + 1)) ≤ (m + 1) - 2 := by omega
  obtain ⟨P, hP_min⟩ := exists_mem_minimalLinearSubspaces
    (isHomogeneous_testCubic K (m + 1)) (by omega)
  rcases mem_minimalLinearSubspaces.mp hP_min with ⟨hdimP, hfP⟩
  have hdim_le : Module.finrank K P ≤ (m + 1) - 2 := hdimP ▸ hle
  obtain ⟨ℓ, ⟨hℓP, hℓX⟩, hℓ_ne⟩ := exists_mem_inf_inl_ne_zero (by omega) hdim_le hfP
  have hℓ_inr : ∀ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2},
      ℓ.1.coeff (Finsupp.single (Sum.inr p) 1) = 0 := by
    clear hℓP hℓ_ne
    intro p
    rw [coordSubspace_def] at hℓX
    induction hℓX using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [coe_varLinearForm]
      simp [MvPolynomial.coeff_X, single_one_eq_iff]
    | zero => rfl
    | add x y _ _ hx hy =>
      have hadd : (x.1 + y.1).coeff (Finsupp.single (Sum.inr p) 1) =
          x.1.coeff (Finsupp.single (Sum.inr p) 1) +
            y.1.coeff (Finsupp.single (Sum.inr p) 1) := rfl
      change (x.1 + y.1).coeff _ = 0
      rw [hadd, hx, hy, add_zero]
    | smul c x _ hx =>
      change (c • x.1).coeff _ = 0
      rw [MvPolynomial.coeff_smul, hx, smul_zero]
  obtain ⟨i₀, hc₀⟩ : ∃ i₀ : Fin (m + 1), ℓ.1.coeff (Finsupp.single (Sum.inl i₀) 1) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hℓ_ne
    ext1
    rw [linearForm_eq_sum_X ℓ, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i],
      Finset.sum_eq_zero fun p _ ↦ by simp [hℓ_inr p], add_zero]
    rfl
  let c₀ : K := ℓ.1.coeff (Finsupp.single (Sum.inl i₀) 1)
  let ψVal : TestVar (m + 1) → ↥(LinearForms (TestVar m) K) := fun v ↦
    match v with
    | Sum.inl j =>
      if hj : j = i₀ then
        ∑ a : Fin m,
          (-c₀⁻¹ * ℓ.1.coeff (Finsupp.single (Sum.inl (i₀.succAbove a)) 1)) •
            varLinearForm K (Sum.inl a)
      else
        varLinearForm K (Sum.inl (Classical.choose (exists_succAbove_eq_of_ne i₀ j hj)))
    | Sum.inr p =>
      if hp : ∃ q : {q : Fin m × Fin m // q.1 < q.2},
          i₀.succAbove q.1.1 = p.1.1 ∧ i₀.succAbove q.1.2 = p.1.2 then
        varLinearForm K (Sum.inr (Classical.choose hp))
      else 0
  let ψLin : ↥(LinearForms (TestVar (m + 1)) K) →ₗ[K] ↥(LinearForms (TestVar m) K) :=
    (linearFormsBasis (TestVar (m + 1)) K).constr K ψVal
  have hψ_var : ∀ v : TestVar (m + 1), ψLin (varLinearForm K v) = ψVal v := by
    intro v
    rw [← linearFormsBasis_apply, Module.Basis.constr_basis]
  have hψ_succAbove : ∀ a : Fin m,
      ψLin (varLinearForm K (Sum.inl (i₀.succAbove a))) = varLinearForm K (Sum.inl a) := by
    intro a
    rw [hψ_var]
    have hne : i₀.succAbove a ≠ i₀ := Fin.succAbove_ne i₀ a
    simp only [ψVal, hne, ↓reduceDIte]
    have hch := Classical.choose_spec (exists_succAbove_eq_of_ne i₀ (i₀.succAbove a) hne)
    rw [Fin.succAbove_right_injective hch]
  have hψ_ℓ : ψLin ℓ = 0 := by
    have hℓ_sum : ℓ = ∑ i : Fin (m + 1),
        (ℓ.1.coeff (Finsupp.single (Sum.inl i) 1)) • varLinearForm K (Sum.inl i) := by
      ext1
      have hlin := linearForm_eq_sum_X ℓ
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero
        (fun (p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2}) _ ↦ by simp [hℓ_inr p]),
        add_zero] at hlin
      simpa [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul] using hlin
    rw [hℓ_sum, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      erase_univ_eq_image_succAbove i₀,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)]
    rw [map_smul, hψ_var (Sum.inl i₀)]
    simp only [ψVal, ↓reduceDIte, Finset.smul_sum, smul_smul]
    simp_rw [map_smul, hψ_succAbove]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hcancel : c₀ * (-c₀⁻¹ * ℓ.1.coeff (Finsupp.single (Sum.inl (i₀.succAbove a)) 1)) +
        ℓ.1.coeff (Finsupp.single (Sum.inl (i₀.succAbove a)) 1) = 0 := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hc₀, neg_one_mul, neg_add_cancel]
    rw [← add_smul]
    change (c₀ * (-c₀⁻¹ * ℓ.1.coeff (Finsupp.single (Sum.inl (i₀.succAbove a)) 1)) +
      ℓ.1.coeff (Finsupp.single (Sum.inl (i₀.succAbove a)) 1)) • _ = 0
    rw [hcancel, zero_smul]
  have hdim_map : Module.finrank K ↥(P.map ψLin) < Module.finrank K P := by
    let res := ψLin.comp P.subtype
    have hrange : LinearMap.range res = P.map ψLin := by
      ext y; simp [res]
    have hker_ne : LinearMap.ker res ≠ ⊥ := by
      intro hbot
      have hmem : (⟨ℓ, hℓP⟩ : P) ∈ LinearMap.ker res := LinearMap.mem_ker.mpr hψ_ℓ
      rw [hbot, Submodule.mem_bot] at hmem
      exact hℓ_ne (congrArg Subtype.val hmem)
    have hker_pos : 0 < Module.finrank K (LinearMap.ker res) :=
      submodule_finrank_pos_iff.mpr hker_ne
    have hnull := LinearMap.finrank_range_add_finrank_ker res
    rw [hrange] at hnull
    omega
  have hψ_cubic : liftLinearMap ψLin (testCubic K (m + 1)) = testCubic K m := by
    rw [testCubic_def, testCubic_def, map_sum]
    let embPair : {q : Fin m × Fin m // q.1 < q.2} →
        {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} :=
      fun q ↦ ⟨(i₀.succAbove q.1.1, i₀.succAbove q.1.2), Fin.strictMono_succAbove i₀ q.2⟩
    symm
    refine Finset.sum_bij_ne_zero (fun q _ _ ↦ embPair q) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro q₁ _ _ q₂ _ _ hEq
      have h1 : i₀.succAbove q₁.1.1 = i₀.succAbove q₂.1.1 :=
        congrArg (fun p ↦ p.1.1) hEq
      have h2 : i₀.succAbove q₁.1.2 = i₀.succAbove q₂.1.2 :=
        congrArg (fun p ↦ p.1.2) hEq
      exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
        (Fin.succAbove_right_injective h2))
    · intro p _ hne
      have hex_q : ∃ q : {q : Fin m × Fin m // q.1 < q.2},
          i₀.succAbove q.1.1 = p.1.1 ∧ i₀.succAbove q.1.2 = p.1.2 := by
        by_contra hno
        have h0 : liftLinearMap ψLin (MvPolynomial.X (Sum.inr p)) = 0 := by
          rw [liftLinearMap_X, hψ_var]
          simp only [ψVal, hno, ↓reduceDIte]
          rfl
        simp [map_mul, h0] at hne
      obtain ⟨q, hq1, hq2⟩ := hex_q
      have hp_eq : embPair q = p := Subtype.ext (Prod.ext hq1 hq2)
      refine ⟨q, Finset.mem_univ q, ?_, hp_eq⟩
      intro hq0
      let d_q : TestVar m →₀ ℕ :=
        Finsupp.single (Sum.inl q.1.1) 1 + Finsupp.single (Sum.inl q.1.2) 1 +
          Finsupp.single (Sum.inr q) 1
      have hc1 : (MvPolynomial.X (Sum.inl q.1.1) * MvPolynomial.X (Sum.inl q.1.2) *
          MvPolynomial.X (Sum.inr q) : MvPolynomial (TestVar m) K).coeff d_q = 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, one_mul, MvPolynomial.coeff_monomial]
        simp [d_q]
      have hc0' : (0 : MvPolynomial (TestVar m) K).coeff d_q = 0 := rfl
      rw [hq0] at hc1
      exact one_ne_zero (hc1.symm.trans hc0')
    · intro q _ _
      simp only [embPair, map_mul, liftLinearMap_X, hψ_succAbove]
      rw [hψ_var]
      have hex_q : ∃ q' : {q' : Fin m × Fin m // q'.1 < q'.2},
          i₀.succAbove q'.1.1 = i₀.succAbove q.1.1 ∧
            i₀.succAbove q'.1.2 = i₀.succAbove q.1.2 := ⟨q, rfl, rfl⟩
      simp only [ψVal, hex_q, ↓reduceDIte]
      obtain ⟨hq1, hq2⟩ := Classical.choose_spec hex_q
      have hq_eq : Classical.choose hex_q = q :=
        Subtype.ext (Prod.ext (Fin.succAbove_right_injective hq1)
          (Fin.succAbove_right_injective hq2))
      rw [hq_eq, coe_varLinearForm, coe_varLinearForm, coe_varLinearForm]
  have hf_m_mem : testCubic K m ∈ linearIdeal (P.map ψLin) := by
    rw [← hψ_cubic, ← map_liftLinearMap_linearIdeal]
    exact Ideal.mem_map_of_mem _ hfP
  have hrk_m : sliceRank (testCubic K m) ≤ Module.finrank K ↥(P.map ψLin) :=
    sliceRank_le_of_mem_linearIdeal hf_m_mem
  omega

/-! ### Main Results for `testCubic` and Lower Bounds on `c(r)` -/

/-- For every `n ≥ 2` and every field `K`, the test cubic `f_n` has slice rank `n - 1`. -/
theorem sliceRank_testCubic (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    sliceRank (testCubic K n) = n - 1 := by
  refine le_antisymm (sliceRank_testCubic_le hn) ?_
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero =>
    have hne0 : sliceRank (testCubic K 2) ≠ 0 := fun h0 ↦
      testCubic_two_ne_zero
        ((sliceRank_eq_zero_iff_of_isHomogeneous (isHomogeneous_testCubic K 2) (by omega)).mp h0)
    change 1 ≤ sliceRank (testCubic K 2)
    omega
  | succ k ih =>
    have hm : 2 ≤ k + 2 := by omega
    exact sliceRank_testCubic_step hm (ih hm)

/-- For every `n ≥ 2` and every field `K`, the minimal-subspace span `L_{f_n}` is the entire space
of homogeneous linear forms `LinearForms (TestVar n) K`. -/
theorem linearSubspaceSpan_testCubic (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    linearSubspaceSpan (testCubic K n) = ⊤ := by
  rw [eq_top_iff]
  intro ℓ _
  have htop : ℓ ∈ Submodule.span K (Set.range (linearFormsBasis (TestVar n) K)) := by
    rw [(linearFormsBasis (TestVar n) K).span_eq]; trivial
  refine Submodule.span_le.mpr ?_ htop
  rintro _ ⟨v, rfl⟩
  rw [linearFormsBasis_apply, SetLike.mem_coe, linearSubspaceSpan_def]
  have hP_min : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
      coordSubspace K (testVarFinset p : Set (TestVar n)) ∈
        minimalLinearSubspaces (testCubic K n) := by
    intro p
    refine mem_minimalLinearSubspaces.mpr ⟨?_, testCubic_mem_linearIdeal_testVarFinset p⟩
    rw [finrank_coordSubspace, card_testVarFinset hn, sliceRank_testCubic K hn]
  cases v with
  | inr p =>
    refine Submodule.mem_iSup_of_mem (coordSubspace K (testVarFinset p : Set (TestVar n))) ?_
    refine Submodule.mem_iSup_of_mem (hP_min p) ?_
    exact varLinearForm_mem_coordSubspace (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  | inl i =>
    by_cases hn2 : n = 2
    · subst hn2
      let S_i : Finset (TestVar 2) := {Sum.inl i}
      have hS_min : coordSubspace K (S_i : Set (TestVar 2)) ∈
          minimalLinearSubspaces (testCubic K 2) := by
        refine mem_minimalLinearSubspaces.mpr ⟨?_, ?_⟩
        · rw [finrank_coordSubspace, Finset.card_singleton, sliceRank_testCubic K (by omega)]
        · rw [testCubic_def]
          refine Ideal.sum_mem _ fun p _ ↦ ?_
          have hi_pair : p.1.1 = i ∨ p.1.2 = i := by
            have := p.2; have := p.1.1.2; have := p.1.2.2; have := i.2
            by_cases h1 : p.1.1.1 = i.1
            · exact Or.inl (Fin.ext h1)
            · exact Or.inr (Fin.ext (by omega))
          have hXi : (MvPolynomial.X (Sum.inl i) : MvPolynomial (TestVar 2) K) ∈
              linearIdeal (coordSubspace K (S_i : Set (TestVar 2))) :=
            X_mem_linearIdeal_coordSubspace (by simp [S_i])
          rcases hi_pair with rfl | rfl
          · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hXi)
          · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hXi)
      refine Submodule.mem_iSup_of_mem (coordSubspace K (S_i : Set (TestVar 2))) ?_
      refine Submodule.mem_iSup_of_mem hS_min ?_
      exact varLinearForm_mem_coordSubspace (by simp [S_i])
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨p, hp1, hp2⟩ : ∃ p : {p : Fin n × Fin n // p.1 < p.2},
          i ≠ p.1.1 ∧ i ≠ p.1.2 := by
        by_cases hi0 : i.1 = 0
        · refine ⟨⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp⟩, ?_, ?_⟩ <;>
            (intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega)
        · by_cases hi1 : i.1 = 1
          · refine ⟨⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp⟩, ?_, ?_⟩ <;>
              (intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega)
          · refine ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩, ?_, ?_⟩ <;>
              (intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega)
      refine Submodule.mem_iSup_of_mem (coordSubspace K (testVarFinset p : Set (TestVar n))) ?_
      refine Submodule.mem_iSup_of_mem (hP_min p) ?_
      refine varLinearForm_mem_coordSubspace ?_
      rw [testVarFinset, Finset.mem_coe, Finset.mem_insert]
      right
      rw [Finset.mem_map]
      exact ⟨i, by simp [hp1, hp2], rfl⟩

/-- For every `n ≥ 2` and every field `K`, `dim_K L_{f_n} = n + n.choose 2`. -/
theorem finrank_linearSubspaceSpan_testCubic (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (linearSubspaceSpan (testCubic K n)) = n + n.choose 2 := by
  rw [linearSubspaceSpan_testCubic K hn, finrank_top, finrank_linearForms,
    Fintype.card_sum, Fintype.card_fin, card_lt_pairs]

lemma mem_cubicLinearSubspaceDims_testCubic (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    n + n.choose 2 ∈ cubicLinearSubspaceDims K (n - 1) := by
  let N := Fintype.card (TestVar n)
  let eqv : TestVar n ≃ Fin N := Fintype.equivFin (TestVar n)
  let eL : ↥(LinearForms (TestVar n) K) ≃ₗ[K] ↥(LinearForms (Fin N) K) :=
    coordBasisEquiv (fun v ↦ varLinearForm K (eqv v))
      (by
        intro ℓ _
        have htop : ℓ ∈ Submodule.span K (Set.range (linearFormsBasis (Fin N) K)) := by
          rw [(linearFormsBasis (Fin N) K).span_eq]; trivial
        refine Submodule.span_mono ?_ htop
        rintro _ ⟨j, rfl⟩
        exact ⟨eqv.symm j, by simp⟩)
      (by rw [finrank_linearForms, Fintype.card_fin])
  refine mem_cubicLinearSubspaceDims.mpr ⟨N, liftLinearEquiv eL (testCubic K n), ?_, ?_, ?_⟩
  · rw [liftLinearEquiv_apply]
    exact isHomogeneous_liftLinearMap eL.toLinearMap (isHomogeneous_testCubic K n)
  · rw [sliceRank_liftLinearEquiv, sliceRank_testCubic K hn]
  · rw [finrank_linearSubspaceSpan_liftLinearEquiv, finrank_linearSubspaceSpan_testCubic K hn]

lemma cubicLinearSubspaceDims_nonempty (K : Type*) [Field K] (r : ℕ) :
    (cubicLinearSubspaceDims K r).Nonempty := by
  cases r with
  | zero =>
    refine ⟨0, mem_cubicLinearSubspaceDims.mpr ⟨0, 0, MvPolynomial.isHomogeneous_zero _ K 3,
      sliceRank_zero, ?_⟩⟩
    rw [linearSubspaceSpan_zero, finrank_bot]
  | succ m =>
    have hm2 : 2 ≤ m + 2 := by omega
    exact ⟨(m + 2) + (m + 2).choose 2, mem_cubicLinearSubspaceDims_testCubic K hm2⟩

/-- Sharp lower bound from the test cubics `f_{r+1}`: for every field `K` and `r ≥ 1`,
`(r + 1).choose 2 + r + 1 ≤ maxCubicLinearSubspaceDim K r`. -/
theorem choose_add_one_le_maxCubicLinearSubspaceDim (K : Type*) [Field K] {r : ℕ} (hr : 1 ≤ r) :
    (r + 1).choose 2 + r + 1 ≤ maxCubicLinearSubspaceDim K r := by
  rw [maxCubicLinearSubspaceDim_def]
  have hmem := mem_cubicLinearSubspaceDims_testCubic K (n := r + 1) (by omega)
  have hEq : (r + 1) - 1 = r := by omega
  rw [hEq] at hmem
  have hle := le_csSup (cubicLinearSubspaceDims_bddAbove K r) hmem
  omega

/-- Quadratic lower bound `(r + 1).choose 2 + r ≤ c(r)` over any field `K`. -/
theorem choose_add_le_maxCubicLinearSubspaceDim (K : Type*) [Field K] (r : ℕ) :
    (r + 1).choose 2 + r ≤ maxCubicLinearSubspaceDim K r := by
  by_cases hr : 1 ≤ r
  · have h := choose_add_one_le_maxCubicLinearSubspaceDim K hr
    omega
  · have hr0 : r = 0 := by omega
    subst hr0
    simp

/-- Over every field `K`, `c(1) = 3`. -/
theorem maxCubicLinearSubspaceDim_one (K : Type*) [Field K] :
    maxCubicLinearSubspaceDim K 1 = 3 := by
  have hlo := choose_add_one_le_maxCubicLinearSubspaceDim K (r := 1) le_rfl
  have hhi := maxCubicLinearSubspaceDim_le_bound K 1
  norm_num at hlo hhi
  omega

end

end Papers.arxiv_2206_09121

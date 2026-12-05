module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Gontsov, Irina Goryuchkina, Alberto
   Lastra, "Small divisors in the problem of the convergence of generalized power series
   solutions of $q$-difference equations", arXiv:2209.09365, https://arxiv.org/abs/2209.09365.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2209_09365.Defs
public import Papers.arxiv_2209_09365.Majorant
public import Papers.arxiv_2209_09365.MainEstimate

/-!
# Algebraic Evaluation Homomorphism and GFPS Lifting

This module establishes the algebra homomorphism properties of `evalMvPowerSeriesExp`
($z_i \mapsto z^{\alpha_i}$), uniqueness of generalized formal power series solutions to the
reduced equation (`gfps_reduced_unique`), and lifting to multivariate formal power series
(`lift_gfps_to_reduced`).

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial MvPolynomial Pointwise

public section

private lemma multiDot_re_pos {s : ℕ} {α : Fin s → ℂ} (hα : ∀ i, 0 < (α i).re)
    {m : Fin s →₀ ℕ} (hm : m ≠ 0) : 0 < (multiDot m α).re := by
  rw [multiDot_eq_sum, Complex.re_sum]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, 0 < m i := by
    by_contra h; push Not at h; exact hm (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (h i))
  have hre : ∀ i : Fin s, ((m i : ℂ) * α i).re = (m i : ℝ) * (α i).re := fun i => by
    simp [Complex.mul_re]
  simp_rw [hre]
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hi₀) (hα i₀))
    (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hα i).le)
      (Finset.mem_univ i₀))

private lemma multiDotFiber_zero {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) :
    multiDotFiber α hα 0 = {0} := by
  ext m; rw [mem_multiDotFiber, Finset.mem_singleton, ofExpKey_zero]
  refine ⟨fun hdot => ?_, fun h => by subst h; simp⟩
  by_contra hm; have hpos := multiDot_re_pos hα hm
  rw [hdot, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- `evalMvPowerSeriesExp` maps `0` to `0`. -/
@[simp]
theorem evalMvPowerSeriesExp_zero {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) :
    evalMvPowerSeriesExp α hα 0 = 0 := by
  ext e; simp [evalMvPowerSeriesExp_coeff]

/-- `evalMvPowerSeriesExp` maps constant power series `MvPowerSeries.C c` to `HahnSeries.C c`. -/
@[simp]
theorem evalMvPowerSeriesExp_C {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) (c : ℂ) :
    evalMvPowerSeriesExp α hα (MvPowerSeries.C c) = HahnSeries.C c := by
  ext e; rw [evalMvPowerSeriesExp_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with he
  · subst he; rw [multiDotFiber_zero, Finset.sum_singleton, MvPowerSeries.coeff_zero_C]
  · refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : m ≠ 0 := by
      rintro rfl; rw [mem_multiDotFiber, multiDot_zero] at hm
      exact he (by rw [← toExpKey_ofExpKey e, ← hm, toExpKey_zero])
    rw [MvPowerSeries.coeff_C]; simp [hm0]

/-- `evalMvPowerSeriesExp` maps `1` to `1`. -/
@[simp]
theorem evalMvPowerSeriesExp_one {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) :
    evalMvPowerSeriesExp α hα 1 = 1 := by
  simpa only [map_one] using evalMvPowerSeriesExp_C α hα 1

/-- `evalMvPowerSeriesExp` maps `MvPowerSeries.X i` to `zPow (α i)`. -/
@[simp]
theorem evalMvPowerSeriesExp_X {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) (i : Fin s) :
    evalMvPowerSeriesExp α hα (MvPowerSeries.X i) = zPow (α i) := by
  ext e; rw [evalMvPowerSeriesExp_coeff, zPow_def, HahnSeries.coeff_single]
  simp_rw [show ∀ m, MvPowerSeries.coeff m (MvPowerSeries.X i : MvPowerSeries (Fin s) ℂ) =
    if m = Finsupp.single i 1 then 1 else 0 from fun m => by
      rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial]]
  rw [Finset.sum_ite_eq']
  have hmem : Finsupp.single i 1 ∈ multiDotFiber α hα e ↔ e = toExpKey (α i) := by
    rw [mem_multiDotFiber, multiDot_single, Nat.cast_one, one_mul]
    exact ⟨fun h => by rw [← toExpKey_ofExpKey e, ← h], fun h => by rw [h, ofExpKey_toExpKey]⟩
  by_cases he : e = toExpKey (α i) <;> simp [he, hmem]

/-- `evalMvPowerSeriesExp` preserves addition. -/
theorem evalMvPowerSeriesExp_add {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ψ₁ ψ₂ : MvPowerSeries (Fin s) ℂ) :
    evalMvPowerSeriesExp α hα (ψ₁ + ψ₂) =
      evalMvPowerSeriesExp α hα ψ₁ + evalMvPowerSeriesExp α hα ψ₂ := by
  ext e
  simp only [evalMvPowerSeriesExp_coeff, HahnSeries.coeff_add, map_add, Finset.sum_add_distrib]

/-- `evalMvPowerSeriesExp` preserves scalar multiplication. -/
theorem evalMvPowerSeriesExp_smul {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (c : ℂ) (ψ : MvPowerSeries (Fin s) ℂ) :
    evalMvPowerSeriesExp α hα (c • ψ) = c • evalMvPowerSeriesExp α hα ψ := by
  ext e; simp only [evalMvPowerSeriesExp_coeff, HahnSeries.coeff_smul, map_smul, smul_eq_mul,
    Finset.mul_sum]

/-- `evalMvPowerSeriesExp` preserves multiplication. -/
theorem evalMvPowerSeriesExp_mul {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ψ₁ ψ₂ : MvPowerSeries (Fin s) ℂ) :
    evalMvPowerSeriesExp α hα (ψ₁ * ψ₂) =
      evalMvPowerSeriesExp α hα ψ₁ * evalMvPowerSeriesExp α hα ψ₂ := by
  classical
  ext e; rw [evalMvPowerSeriesExp_coeff, HahnSeries.coeff_mul]
  let S := (multiDotFiber α hα e).biUnion fun m => Finset.HasAntidiagonal.antidiagonal m
  have hmemS : ∀ p : (Fin s →₀ ℕ) × (Fin s →₀ ℕ),
      p ∈ S ↔ multiDot p.1 α + multiDot p.2 α = ofExpKey e := fun p => by
    simp only [S, Finset.mem_biUnion, mem_multiDotFiber, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨fun ⟨m, hm, hp⟩ => by rw [← multiDot_add, hp, hm],
      fun hp => ⟨p.1 + p.2, by rw [multiDot_add, hp], rfl⟩⟩
  have hLHS : ∑ m ∈ multiDotFiber α hα e, MvPowerSeries.coeff m (ψ₁ * ψ₂) =
      ∑ p ∈ S, MvPowerSeries.coeff p.1 ψ₁ * MvPowerSeries.coeff p.2 ψ₂ := by
    simp_rw [MvPowerSeries.coeff_mul]
    refine (Finset.sum_biUnion fun m₁ _ m₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2; exact hne (h1.symm.trans h2)
  let A := S.image fun p => (toExpKey (multiDot p.1 α), toExpKey (multiDot p.2 α))
  have hRHS1 : ∑ a ∈ Finset.antidiagonal (evalMvPowerSeriesExp α hα ψ₁).isPWO_support
        (evalMvPowerSeriesExp α hα ψ₂).isPWO_support e,
        (evalMvPowerSeriesExp α hα ψ₁).coeff a.1 * (evalMvPowerSeriesExp α hα ψ₂).coeff a.2 =
      ∑ a ∈ A, (evalMvPowerSeriesExp α hα ψ₁).coeff a.1 *
        (evalMvPowerSeriesExp α hα ψ₂).coeff a.2 := by
    refine Finset.sum_subset (fun a ha => ?_) (fun a ha hnotD => ?_)
    · rw [Finset.mem_antidiagonal] at ha
      obtain ⟨m₁, hm₁, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rw [← evalMvPowerSeriesExp_coeff]; exact ha.1)
      obtain ⟨m₂, hm₂, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rw [← evalMvPowerSeriesExp_coeff]; exact ha.2.1)
      rw [mem_multiDotFiber] at hm₁ hm₂
      exact Finset.mem_image.mpr ⟨(m₁, m₂),
        (hmemS _).mpr (by rw [hm₁, hm₂, ← ofExpKey_add, ha.2.2]),
        Prod.ext (by rw [hm₁, toExpKey_ofExpKey]) (by rw [hm₂, toExpKey_ofExpKey])⟩
    · rcases Finset.mem_image.mp ha with ⟨p, hpS, rfl⟩; rw [hmemS] at hpS
      by_contra hne; apply hnotD; rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne,
        by rw [← toExpKey_add, hpS, toExpKey_ofExpKey]⟩
  have hfib : A.biUnion (fun a => multiDotFiber α hα a.1 ×ˢ multiDotFiber α hα a.2) = S := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_product, mem_multiDotFiber, hmemS]
    refine ⟨?_, fun hp => ⟨(toExpKey (multiDot p.1 α), toExpKey (multiDot p.2 α)),
      Finset.mem_image.mpr ⟨p, (hmemS p).mpr hp, rfl⟩,
      (ofExpKey_toExpKey _).symm, (ofExpKey_toExpKey _).symm⟩⟩
    rintro ⟨a, haA, h1, h2⟩; rcases Finset.mem_image.mp haA with ⟨q, hqS, rfl⟩
    rw [hmemS] at hqS; rw [ofExpKey_toExpKey] at h1 h2; rw [h1, h2, hqS]
  have hdisj : Set.PairwiseDisjoint (A : Set (ExpKey × ExpKey))
      fun a => multiDotFiber α hα a.1 ×ˢ multiDotFiber α hα a.2 := by
    intro a₁ _ a₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    rw [Finset.mem_product, mem_multiDotFiber, mem_multiDotFiber] at hp₁ hp₂
    exact hne (Prod.ext (by rw [← toExpKey_ofExpKey a₁.1, ← hp₁.1, hp₂.1, toExpKey_ofExpKey])
      (by rw [← toExpKey_ofExpKey a₁.2, ← hp₁.2, hp₂.2, toExpKey_ofExpKey]))
  rw [hLHS, hRHS1, ← hfib, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun a _ => by
    rw [evalMvPowerSeriesExp_coeff, evalMvPowerSeriesExp_coeff, Finset.sum_mul_sum,
      ← Finset.sum_product']

private noncomputable def evalMvPowerSeriesExpAlgHom {s : ℕ} (α : Fin s → ℂ)
    (hα : ∀ i, 0 < (α i).re) : MvPowerSeries (Fin s) ℂ →ₐ[ℂ] HahnSeries ExpKey ℂ where
  toFun := evalMvPowerSeriesExp α hα
  map_one' := evalMvPowerSeriesExp_one α hα
  map_mul' := evalMvPowerSeriesExp_mul α hα
  map_zero' := evalMvPowerSeriesExp_zero α hα
  map_add' := evalMvPowerSeriesExp_add α hα
  commutes' c := evalMvPowerSeriesExp_C α hα c

/-- `evalMvPowerSeriesExp` preserves natural-number powers. -/
theorem evalMvPowerSeriesExp_pow {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ψ : MvPowerSeries (Fin s) ℂ) (k : ℕ) :
    evalMvPowerSeriesExp α hα (ψ ^ k) = (evalMvPowerSeriesExp α hα ψ) ^ k :=
  map_pow (evalMvPowerSeriesExpAlgHom α hα) ψ k

/-- `evalMvPowerSeriesExp` preserves finite products. -/
theorem evalMvPowerSeriesExp_finset_prod {s : ℕ} {ι : Type*} (α : Fin s → ℂ)
    (hα : ∀ i, 0 < (α i).re) (S : Finset ι) (f : ι → MvPowerSeries (Fin s) ℂ) :
    evalMvPowerSeriesExp α hα (∏ i ∈ S, f i) = ∏ i ∈ S, evalMvPowerSeriesExp α hα (f i) :=
  map_prod (evalMvPowerSeriesExpAlgHom α hα) f S

/-- `evalMvPowerSeriesExp` intertwines `mvDilatationPow` and `dilatationPow`. -/
theorem dilatationPow_evalMvPowerSeriesExp {s : ℕ} (q : ℂ) (α : Fin s → ℂ)
    (hα : ∀ i, 0 < (α i).re) (k : ℕ) (ψ : MvPowerSeries (Fin s) ℂ) :
    dilatationPow q k (evalMvPowerSeriesExp α hα ψ) =
      evalMvPowerSeriesExp α hα (mvDilatationPow q α k ψ) := by
  ext e
  rw [dilatationPow_coeff, evalMvPowerSeriesExp_coeff, evalMvPowerSeriesExp_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm => by
    rw [mvDilatationPow_coeff, qProd_eq_qPow, (mem_multiDotFiber α hα e m).mp hm]

/-- `evalMvPowerSeriesExp` intertwines `applyMvLinearOp` and `applyLinearOp`. -/
theorem applyLinearOp_evalMvPowerSeriesExp {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ)
    (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) (ψ : MvPowerSeries (Fin s) ℂ) :
    applyLinearOp L q lam (evalMvPowerSeriesExp α hα ψ) =
      evalMvPowerSeriesExp α hα (applyMvLinearOp L q lam α ψ) := by
  ext e
  rw [applyLinearOp_coeff, evalMvPowerSeriesExp_coeff, evalMvPowerSeriesExp_coeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm => by
    rw [applyMvLinearOp_coeff, qProd_eq_qPow, (mem_multiDotFiber α hα e m).mp hm]

/-- Evaluation of a reduced polynomial `M` directly on a generalized formal power series `ψ`. -/
noncomputable def evalGFPSReducedRHS {s n : ℕ} (q : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (ψ : HahnSeries ExpKey ℂ) :
    HahnSeries ExpKey ℂ :=
  MvPolynomial.aeval (Sum.elim (fun i => zPow (α i)) (fun k => dilatationPow q k.val ψ)) M

theorem evalGFPSReducedRHS_def {s n : ℕ} (q : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (ψ : HahnSeries ExpKey ℂ) :
    evalGFPSReducedRHS q α M ψ =
      MvPolynomial.aeval (Sum.elim (fun i => zPow (α i)) (fun k => dilatationPow q k.val ψ)) M := by
  rfl

/-- `evalMvPowerSeriesExp` intertwines `evalReducedRHS` and `evalGFPSReducedRHS`. -/
theorem evalGFPSReducedRHS_evalMvPowerSeriesExp {s n : ℕ} (q : ℂ) (α : Fin s → ℂ)
    (hα : ∀ i, 0 < (α i).re) (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (ψ : MvPowerSeries (Fin s) ℂ) :
    evalGFPSReducedRHS q α M (evalMvPowerSeriesExp α hα ψ) =
      evalMvPowerSeriesExp α hα (evalReducedRHS M q α ψ) := by
  rw [evalGFPSReducedRHS_def, evalReducedRHS_def]
  change MvPolynomial.aeval _ M = ((evalMvPowerSeriesExpAlgHom α hα).comp (MvPolynomial.aeval _)) M
  congr 1; apply MvPolynomial.algHom_ext; rintro (i | k)
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl]
    exact (evalMvPowerSeriesExp_X α hα i).symm
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inr]
    exact dilatationPow_evalMvPowerSeriesExp q α hα k.val ψ

private lemma zPow_prod_eq_zPow_multiDot {s : ℕ} (α : Fin s → ℂ) (k : Fin s →₀ ℕ) :
    ∏ i : Fin s, zPow (α i) ^ k i = zPow (multiDot k α) := by
  have hpow : ∀ (a : ℂ) (m : ℕ), zPow a ^ m = zPow ((m : ℂ) * a) := fun a m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← zPow_add]; congr 1; push_cast; ring
  simp_rw [hpow, multiDot_eq_sum]
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zPow_add]

private lemma hahn_mul_support_re_ge {f g : HahnSeries ExpKey ℂ} {a b : ℝ}
    (hf : ∀ e ∈ f.support, a ≤ (ofExpKey e).re) (hg : ∀ e ∈ g.support, b ≤ (ofExpKey e).re) :
    ∀ e ∈ (f * g).support, a + b ≤ (ofExpKey e).re := fun e he => by
  rcases Set.mem_add.mp (HahnSeries.support_mul_subset he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  rw [ofExpKey_add, Complex.add_re]; exact add_le_add (hf e₁ he₁) (hg e₂ he₂)

private lemma hahn_mul_support_re_gt {f g : HahnSeries ExpKey ℂ} {a b : ℝ}
    (hf : ∀ e ∈ f.support, a ≤ (ofExpKey e).re) (hg : ∀ e ∈ g.support, b < (ofExpKey e).re) :
    ∀ e ∈ (f * g).support, a + b < (ofExpKey e).re := fun e he => by
  rcases Set.mem_add.mp (HahnSeries.support_mul_subset he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  rw [ofExpKey_add, Complex.add_re]; exact add_lt_add_of_le_of_lt (hf e₁ he₁) (hg e₂ he₂)

private lemma hahn_finset_prod_support_re_nonneg {ι : Type*} (S : Finset ι)
    {f : ι → HahnSeries ExpKey ℂ} (hf : ∀ x ∈ S, ∀ e ∈ (f x).support, 0 ≤ (ofExpKey e).re) :
    ∀ e ∈ (∏ x ∈ S, f x).support, 0 ≤ (ofExpKey e).re := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e he; rw [Finset.prod_empty, ← HahnSeries.single_zero_one] at he
    have h0 := Set.mem_singleton_iff.mp (HahnSeries.support_single_subset he); subst h0; simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    simpa only [add_zero] using hahn_mul_support_re_ge (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma hahn_finset_prod_support_re_pos {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → HahnSeries ExpKey ℂ} (hf : ∀ x ∈ S, ∀ e ∈ (f x).support, 0 < (ofExpKey e).re) :
    ∀ e ∈ (∏ x ∈ S, f x).support, 0 < (ofExpKey e).re := by
  classical
  obtain ⟨a, ha⟩ := hS; rw [← Finset.mul_prod_erase S f ha]
  simpa only [zero_add, mul_comm] using hahn_mul_support_re_gt
    (hahn_finset_prod_support_re_nonneg (S.erase a) fun x hx e he =>
      (hf x (Finset.mem_of_mem_erase hx) e he).le) (hf a ha)

private lemma hahn_mul_coeff_eq_of_antidiag {f₁ f₂ g₁ g₂ : HahnSeries ExpKey ℂ} {e : ExpKey}
    {r : ℝ} (hfeq : ∀ a, (ofExpKey a).re < r → f₁.coeff a = f₂.coeff a)
    (hgeq : ∀ b, (ofExpKey b).re < r → g₁.coeff b = g₂.coeff b)
    (hb1 : ∀ a b, a ∈ f₁.support → b ∈ g₁.support → a + b = e →
      (ofExpKey a).re < r ∧ (ofExpKey b).re < r)
    (hb2 : ∀ a b, a ∈ f₂.support → b ∈ g₂.support → a + b = e →
      (ofExpKey a).re < r ∧ (ofExpKey b).re < r) :
    (f₁ * g₁).coeff e = (f₂ * g₂).coeff e := by
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  refine Finset.sum_congr ?_ fun p hp => ?_
  · ext p; simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq]
    exact ⟨fun ⟨h1, h2, hs⟩ => let ⟨ha, hb⟩ := hb1 _ _ h1 h2 hs
        ⟨by rwa [← hfeq _ ha], by rwa [← hgeq _ hb], hs⟩,
      fun ⟨h1, h2, hs⟩ => let ⟨ha, hb⟩ := hb2 _ _ h1 h2 hs
        ⟨by rwa [hfeq _ ha], by rwa [hgeq _ hb], hs⟩⟩
  · rw [Finset.mem_antidiagonal] at hp
    obtain ⟨ha, hb⟩ := hb2 _ _ hp.1 hp.2.1 hp.2.2; rw [hfeq _ ha, hgeq _ hb]

private lemma hahn_finset_prod_coeff_eq_of_re_lt {ι : Type*} (S : Finset ι)
    {f₁ f₂ : ι → HahnSeries ExpKey ℂ} {r : ℝ}
    (hf₁ : ∀ x ∈ S, ∀ e ∈ (f₁ x).support, 0 ≤ (ofExpKey e).re)
    (hf₂ : ∀ x ∈ S, ∀ e ∈ (f₂ x).support, 0 ≤ (ofExpKey e).re)
    (heq : ∀ x ∈ S, ∀ e, (ofExpKey e).re < r → (f₁ x).coeff e = (f₂ x).coeff e) :
    ∀ e, (ofExpKey e).re < r → (∏ x ∈ S, f₁ x).coeff e = (∏ x ∈ S, f₂ x).coeff e := by
  classical
  induction S using Finset.induction_on with
  | empty => intro e _; simp
  | insert a t ha ih =>
    intro e he; rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hg₁ := hahn_finset_prod_support_re_nonneg t fun x hx => hf₁ x (Finset.mem_insert_of_mem hx)
    have hg₂ := hahn_finset_prod_support_re_nonneg t fun x hx => hf₂ x (Finset.mem_insert_of_mem hx)
    refine hahn_mul_coeff_eq_of_antidiag (heq a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf₁ x (Finset.mem_insert_of_mem hx))
        (fun x hx => hf₂ x (Finset.mem_insert_of_mem hx))
        (fun x hx => heq x (Finset.mem_insert_of_mem hx)))
      (fun u v hu hv hs => by
        have h := congr_arg (fun z => (ofExpKey z).re) hs; rw [ofExpKey_add, Complex.add_re] at h
        exact ⟨by linarith [hg₁ v hv], by linarith [hf₁ a (Finset.mem_insert_self a t) u hu]⟩)
      (fun u v hu hv hs => by
        have h := congr_arg (fun z => (ofExpKey z).re) hs; rw [ofExpKey_add, Complex.add_re] at h
        exact ⟨by linarith [hg₂ v hv], by linarith [hf₂ a (Finset.mem_insert_self a t) u hu]⟩)

private lemma exists_min_re_in_subset {φ : HahnSeries ExpKey ℂ} (hφ : IsGFPS φ)
    {B : Set ExpKey} (hB_sub : B ⊆ φ.support) (hB_ne : B.Nonempty) :
    ∃ e₀ ∈ B, ∀ e ∈ B, (ofExpKey e₀).re ≤ (ofExpKey e).re := by
  obtain ⟨e₁, he₁⟩ := hB_ne
  let S : Set ExpKey := {e ∈ B | (ofLex e).1 ≤ (ofLex e₁).1}
  have hS_fin : S.Finite :=
    ((isGFPS_iff φ).mp hφ (ofLex e₁).1).subset fun e he => ⟨hB_sub he.1, he.2⟩
  obtain ⟨e₀, he₀, he₀_min⟩ := Finset.exists_min_image hS_fin.toFinset (fun e => (ofExpKey e).re)
    (hS_fin.toFinset_nonempty.mpr ⟨e₁, he₁, le_rfl⟩)
  have he₀' := hS_fin.mem_toFinset.mp he₀
  refine ⟨e₀, he₀'.1, fun e he => ?_⟩
  by_cases hle : (ofLex e).1 ≤ (ofLex e₁).1
  · exact he₀_min e (hS_fin.mem_toFinset.mpr ⟨he, hle⟩)
  · push Not at hle
    exact le_trans (by simpa [ofExpKey_re] using he₀'.2) (by simpa [ofExpKey_re] using hle.le)

private lemma evalGFPSReducedRHS_eq_sum {s n : ℕ} (q : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (ψ : HahnSeries ExpKey ℂ) :
    evalGFPSReducedRHS q α M ψ =
      ∑ d ∈ M.support, HahnSeries.C (M.coeff d) *
        (zPow (multiDot (zPart d) α) * ∏ x ∈ uIndexSet (uPart d), dilatationPow q x.1.val ψ) := by
  rw [evalGFPSReducedRHS_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  change HahnSeries.C (M.coeff d) * _ = _; congr 1
  rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
  have hz : (∏ i : Fin s, zPow (α i) ^ d (Sum.inl i)) = zPow (multiDot (zPart d) α) := by
    simp_rw [← zPart_apply d]; exact zPow_prod_eq_zPow_multiDot α (zPart d)
  have hu : (∏ k : Fin (n + 1), dilatationPow q k.val ψ ^ d (Sum.inr k)) =
      ∏ x ∈ uIndexSet (uPart d), dilatationPow q x.1.val ψ := by
    simp_rw [← uPart_apply d]; rw [uIndexSet_def, Finset.prod_sigma]
    exact Finset.prod_congr rfl fun k _ => by dsimp only; rw [Finset.prod_const, Finset.card_range]
  rw [hz, hu]

private lemma dilatationPow_support_re_pos (q : ℂ) {ψ : HahnSeries ExpKey ℂ}
    (hψ : ∀ e ∈ ψ.support, 0 < (ofExpKey e).re) (k : ℕ) :
    ∀ e ∈ (dilatationPow q k ψ).support, 0 < (ofExpKey e).re := fun e he => by
  rw [HahnSeries.mem_support, dilatationPow_coeff] at he; exact hψ e (right_ne_zero_of_mul he)

/-- Uniqueness of a GFPS solution to the reduced equation on positive real-part exponents. -/
theorem gfps_reduced_unique {s n : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ} {ψ₁ ψ₂ : HahnSeries ExpKey ℂ}
    (hM : IsAdmissibleReducedPoly M) (hα : ∀ i, 0 < (α i).re)
    (hψ₁_gfps : IsGFPS ψ₁) (hψ₂_gfps : IsGFPS ψ₂)
    (hψ₁_pos : ∀ e ∈ ψ₁.support, 0 < (ofExpKey e).re)
    (hψ₂_pos : ∀ e ∈ ψ₂.support, 0 < (ofExpKey e).re)
    (hsol₁ : applyLinearOp L q lam ψ₁ = evalGFPSReducedRHS q α M ψ₁)
    (hsol₂ : applyLinearOp L q lam ψ₂ = evalGFPSReducedRHS q α M ψ₂)
    (hnores : ∀ e ∈ (ψ₁ - ψ₂).support, L.eval (qPow q lam * qPow q (ofExpKey e)) ≠ 0) :
    ψ₁ = ψ₂ := by
  by_contra hne
  have hdiff_ne : (ψ₁ - ψ₂).support.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; apply hne; ext e
    have h0 : (ψ₁ - ψ₂).coeff e = 0 := by
      by_contra h; exact (Set.eq_empty_iff_forall_notMem.mp hemp e) h
    rwa [HahnSeries.coeff_sub, sub_eq_zero] at h0
  obtain ⟨e₀, he₀, he₀_min⟩ := exists_min_re_in_subset
    (by rw [sub_eq_add_neg]; exact isGFPS_add hψ₁_gfps (isGFPS_neg hψ₂_gfps))
    Set.Subset.rfl hdiff_ne
  have hagree : ∀ e, (ofExpKey e).re < (ofExpKey e₀).re → ψ₁.coeff e = ψ₂.coeff e := fun e he => by
    by_contra hdiff
    have hm : e ∈ (ψ₁ - ψ₂).support := by
      rw [HahnSeries.mem_support, HahnSeries.coeff_sub]; exact sub_ne_zero.mpr hdiff
    linarith [he₀_min e hm]
  have hrhs_eq : (evalGFPSReducedRHS q α M ψ₁).coeff e₀ =
      (evalGFPSReducedRHS q α M ψ₂).coeff e₀ := by
    rw [evalGFPSReducedRHS_eq_sum, evalGFPSReducedRHS_eq_sum,
      HahnSeries.coeff_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, zPow_mul_coeff, zPow_mul_coeff]
    congr 1
    have hagree_dil : ∀ x : (_ : Fin (n + 1)) × ℕ, ∀ e, (ofExpKey e).re < (ofExpKey e₀).re →
        (dilatationPow q x.1.val ψ₁).coeff e = (dilatationPow q x.1.val ψ₂).coeff e :=
      fun x e he => by rw [dilatationPow_coeff, dilatationPow_coeff, hagree e he]
    rcases (isAdmissibleReducedPoly_iff M).mp hM d hd with hz | hu
    · exact hahn_finset_prod_coeff_eq_of_re_lt (uIndexSet (uPart d))
        (fun x _ e he => (dilatationPow_support_re_pos q hψ₁_pos x.1.val e he).le)
        (fun x _ e he => (dilatationPow_support_re_pos q hψ₂_pos x.1.val e he).le)
        (fun x _ => hagree_dil x) _ (by
          rw [ofExpKey_sub, ofExpKey_toExpKey, Complex.sub_re]; linarith [multiDot_re_pos hα hz])
    · have hcard : 2 ≤ (uIndexSet (uPart d)).card := by rw [uIndexSet_card]; exact hu
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (uIndexSet (uPart d)).card)
      have herase_ne : ((uIndexSet (uPart d)).erase x₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx₀]; omega
      have hle : (ofExpKey (e₀ - toExpKey (multiDot (zPart d) α))).re ≤ (ofExpKey e₀).re := by
        rw [ofExpKey_sub, ofExpKey_toExpKey, Complex.sub_re]
        rcases eq_or_ne (zPart d) 0 with h0 | h0 <;> [simp [h0]; linarith [multiDot_re_pos hα h0]]
      have hp1 := hahn_finset_prod_support_re_pos herase_ne fun x _ =>
        dilatationPow_support_re_pos q hψ₁_pos x.1.val
      have hp2 := hahn_finset_prod_support_re_pos herase_ne fun x _ =>
        dilatationPow_support_re_pos q hψ₂_pos x.1.val
      rw [← Finset.mul_prod_erase _ _ hx₀, ← Finset.mul_prod_erase _ _ hx₀]
      refine hahn_mul_coeff_eq_of_antidiag (hagree_dil x₀)
        (hahn_finset_prod_coeff_eq_of_re_lt ((uIndexSet (uPart d)).erase x₀)
          (fun x _ e he => (dilatationPow_support_re_pos q hψ₁_pos x.1.val e he).le)
          (fun x _ e he => (dilatationPow_support_re_pos q hψ₂_pos x.1.val e he).le)
          (fun x _ => hagree_dil x))
        (fun u v hu hv hs => by
          have h := congr_arg (fun z => (ofExpKey z).re) hs; rw [ofExpKey_add, Complex.add_re] at h
          exact ⟨by linarith [hp1 v hv],
            by linarith [dilatationPow_support_re_pos q hψ₁_pos x₀.1.val u hu]⟩)
        (fun u v hu hv hs => by
          have h := congr_arg (fun z => (ofExpKey z).re) hs; rw [ofExpKey_add, Complex.add_re] at h
          exact ⟨by linarith [hp2 v hv],
            by linarith [dilatationPow_support_re_pos q hψ₂_pos x₀.1.val u hu]⟩)
  have hlhs_eq : (applyLinearOp L q lam ψ₁).coeff e₀ = (applyLinearOp L q lam ψ₂).coeff e₀ := by
    rw [hsol₁, hsol₂, hrhs_eq]
  rw [applyLinearOp_coeff, applyLinearOp_coeff] at hlhs_eq
  exact mul_ne_zero (hnores e₀ he₀) he₀
    (by rw [HahnSeries.coeff_sub, mul_sub, sub_eq_zero]; exact hlhs_eq)

/-- Lifting a GFPS solution `ψ` of the reduced equation to the unique multivariate formal power
series solution `ψm : MvPowerSeries (Fin s) ℂ`. -/
theorem lift_gfps_to_reduced {s n : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ} {ψ : HahnSeries ExpKey ℂ}
    (hM : IsAdmissibleReducedPoly M) (hα : ∀ i, 0 < (α i).re)
    (hL : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0)
    (hψ_gfps : IsGFPS ψ) (hψ_pos : ∀ e ∈ ψ.support, 0 < (ofExpKey e).re)
    (hnores : ∀ e ∈ ψ.support, L.eval (qPow q lam * qPow q (ofExpKey e)) ≠ 0)
    (hsol : applyLinearOp L q lam ψ = evalGFPSReducedRHS q α M ψ) :
    ∃! ψm : MvPowerSeries (Fin s) ℂ,
      IsReducedSolution L q lam α M ψm ∧ ψ = evalMvPowerSeriesExp α hα ψm := by
  obtain ⟨ψm, hred, huniq⟩ := exists_unique_reducedSolution L q lam α M hM hL
  have hred' := (isReducedSolution_iff L q lam α M ψm).mp hred
  let ψ₂ := evalMvPowerSeriesExp α hα ψm
  have hsol₂ : applyLinearOp L q lam ψ₂ = evalGFPSReducedRHS q α M ψ₂ := by
    dsimp only [ψ₂]
    rw [applyLinearOp_evalMvPowerSeriesExp, hred'.2, evalGFPSReducedRHS_evalMvPowerSeriesExp]
  have hnores_diff : ∀ e ∈ (ψ - ψ₂).support, L.eval (qPow q lam * qPow q (ofExpKey e)) ≠ 0 := by
    intro e he; rw [sub_eq_add_neg] at he
    rcases HahnSeries.support_add_subset _ _ he with h1 | h2
    · exact hnores e h1
    · rw [HahnSeries.support_neg, HahnSeries.mem_support, evalMvPowerSeriesExp_coeff] at h2
      obtain ⟨m, hm, hm_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have hm_ne : m ≠ 0 := fun h0 => hm_coeff (by
        rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hred'.1])
      rw [← (mem_multiDotFiber α hα e m).mp hm, ← qProd_eq_qPow]; exact hL m hm_ne
  exact ⟨ψm, ⟨hred, gfps_reduced_unique hM hα hψ_gfps (isGFPS_evalMvPowerSeriesExp α hα ψm)
    hψ_pos (fun e he => evalMvPowerSeriesExp_zero_coeff α hα hred'.1 he) hsol hsol₂ hnores_diff⟩,
    fun ψm' h' => huniq ψm' h'.1⟩


end

end Papers.arxiv_2209_09365

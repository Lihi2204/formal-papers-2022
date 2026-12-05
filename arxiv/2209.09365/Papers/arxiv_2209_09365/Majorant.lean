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

/-!
# Reduced Equation, Majorant Series, and Majorant Estimate

This module formalizes Sections 2.1 and 2.2 of R. Gontsov, I. Goryuchkina, and A. Lastra,
*Small divisors in the problem of the convergence of generalized power series solutions of
$q$-difference equations* (`arXiv:2209.09365`, lines 244–409):

- The reduced multivariate $q$-difference equation $L(q^\lambda \tilde{\sigma})\tilde{\psi} =
  \widetilde{M}(z_1,\dots,z_s,\tilde{\psi},\tilde{\sigma}\tilde{\psi},\dots,\tilde{\sigma}^n
  \tilde{\psi})$ on `MvPowerSeries (Fin s) ℂ`, with existence and uniqueness of its formal
  solution (`exists_unique_reducedSolution`).
- The majorant equation $\tilde{\nu} W = \Phi(z, W)$, its unique power series solution
  `majorantSeries`, non-negativity of coefficients, and an elementary exponential growth bound
  (`majorantSeries_exp_bound`).
- The auxiliary small-divisor sequences $\delta_{\bf m}$ and $\mu_{\bf m}$ (`deltaSeq`, `muSeq`)
  and their monotonicity/product estimates.
- Lemma 2 (`lemma_maj`): $|c_{\bf m}| \le \delta_{\bf m} C_{\bf m}$ for all ${\bf m} \neq 0$.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial MvPolynomial

public section

/-! ### Part 1: Reduced Equation on `MvPowerSeries (Fin s) ℂ` -/

/-- Extract the $z$-multi-index $(k_1, \dots, k_s)$ of a monomial in
`Sum (Fin s) (Fin (n + 1)) →₀ ℕ`. -/
noncomputable def zPart {s n : ℕ} (d : Sum (Fin s) (Fin (n + 1)) →₀ ℕ) : Fin s →₀ ℕ :=
  Finsupp.comapDomain Sum.inl d Sum.inl_injective.injOn

theorem zPart_def {s n : ℕ} (d : Sum (Fin s) (Fin (n + 1)) →₀ ℕ) :
    zPart d = Finsupp.comapDomain Sum.inl d Sum.inl_injective.injOn := by rfl

@[simp]
theorem zPart_apply {s n : ℕ} (d : Sum (Fin s) (Fin (n + 1)) →₀ ℕ) (i : Fin s) :
    zPart d i = d (Sum.inl i) :=
  Finsupp.comapDomain_apply Sum.inl d Sum.inl_injective.injOn i

/-- Extract the $u$-multi-index $(p_0, \dots, p_n)$ of a monomial in
`Sum (Fin s) (Fin (n + 1)) →₀ ℕ`. -/
noncomputable def uPart {s n : ℕ} (d : Sum (Fin s) (Fin (n + 1)) →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.comapDomain Sum.inr d Sum.inr_injective.injOn

theorem uPart_def {s n : ℕ} (d : Sum (Fin s) (Fin (n + 1)) →₀ ℕ) :
    uPart d = Finsupp.comapDomain Sum.inr d Sum.inr_injective.injOn := by rfl

@[simp]
theorem uPart_apply {s n : ℕ} (d : Sum (Fin s) (Fin (n + 1)) →₀ ℕ) (j : Fin (n + 1)) :
    uPart d j = d (Sum.inr j) :=
  Finsupp.comapDomain_apply Sum.inr d Sum.inr_injective.injOn j

/-- Admissibility condition for the reduced right-hand side polynomial $\widetilde{M}$: every
monomial has either $|{\bf k}| > 0$ or total $u$-degree $\sum_{j=0}^n p_j \ge 2$. -/
def IsAdmissibleReducedPoly {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) : Prop :=
  ∀ d ∈ M.support, zPart d ≠ 0 ∨ 2 ≤ multiDeg (uPart d)

theorem isAdmissibleReducedPoly_iff {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) :
    IsAdmissibleReducedPoly M ↔
      ∀ d ∈ M.support, zPart d ≠ 0 ∨ 2 ≤ multiDeg (uPart d) := by rfl

/-- Index finset of size $|{\bf p}| = \sum_{j=0}^n p_j$ representing the slots of
$u_0^{p_0} \cdots u_n^{p_n}$. -/
def uIndexSet {n : ℕ} (p : Fin (n + 1) →₀ ℕ) : Finset ((_ : Fin (n + 1)) × ℕ) :=
  Finset.univ.sigma fun j : Fin (n + 1) => Finset.range (p j)

theorem uIndexSet_def {n : ℕ} (p : Fin (n + 1) →₀ ℕ) :
    uIndexSet p = Finset.univ.sigma fun j : Fin (n + 1) => Finset.range (p j) := by rfl

theorem uIndexSet_card {n : ℕ} (p : Fin (n + 1) →₀ ℕ) : (uIndexSet p).card = multiDeg p := by
  rw [uIndexSet_def, Finset.card_sigma, multiDeg_eq_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.card_range (p j)

private lemma prod_uIndexSet_fst {n : ℕ} {R : Type*} [CommMonoid R]
    (p : Fin (n + 1) →₀ ℕ) (f : Fin (n + 1) → R) :
    ∏ i ∈ uIndexSet p, f i.1 = ∏ j : Fin (n + 1), f j ^ p j := by
  rw [uIndexSet_def, Finset.prod_sigma]
  exact Finset.prod_congr rfl fun j _ => by dsimp only; rw [Finset.prod_const, Finset.card_range]

private lemma prod_X_pow_eq_monomial {s : ℕ} {R : Type*} [CommSemiring R] (k : Fin s →₀ ℕ) :
    ∏ i : Fin s, (MvPowerSeries.X i : MvPowerSeries (Fin s) R) ^ (k i) =
      MvPowerSeries.monomial k 1 := by
  have ht : ∀ i : Fin s, (MvPowerSeries.X i : MvPowerSeries (Fin s) R) ^ (k i) =
      MvPowerSeries.monomial (Finsupp.single i (k i)) 1 := fun i => by
    rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  simp_rw [ht]; rw [MvPowerSeries.prod_monomial, Finset.prod_const_one, Finsupp.univ_sum_single]

private lemma multiDeg_le_of_le {s : ℕ} {a b : Fin s →₀ ℕ} (h : a ≤ b) :
    multiDeg a ≤ multiDeg b := by
  rw [multiDeg_eq_sum, multiDeg_eq_sum]; exact Finset.sum_le_sum fun i _ => h i

private lemma multiDeg_finset_sum {ι : Type*} {s : ℕ} (S : Finset ι) (f : ι → Fin s →₀ ℕ) :
    multiDeg (∑ x ∈ S, f x) = ∑ x ∈ S, multiDeg (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, multiDeg_add, ih]

private lemma finset_toList_map_prod {α M : Type*} [CommMonoid M] (S : Finset α) (f : α → M) :
    (S.toList.map f).prod = ∏ x ∈ S, f x := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList S, Multiset.map_coe, Multiset.prod_coe]

private lemma finset_toList_map_sum {α M : Type*} [AddCommMonoid M] (S : Finset α) (f : α → M) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList S, Multiset.map_coe, Multiset.sum_coe]

private lemma finset_prod_le_prod_of_nonneg {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- The $k$-th power $\tilde{\sigma}^k$ of the multivariate dilatation operator on
`MvPowerSeries (Fin s) ℂ`, multiplying the ${\bf m}$-th coefficient by ${\bf q}^{k {\bf m}}$. -/
noncomputable def mvDilatationPow {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (k : ℕ) :
    MvPowerSeries (Fin s) ℂ →ₐ[ℂ] MvPowerSeries (Fin s) ℂ where
  toFun ψ := fun m => qProd q α m ^ k * MvPowerSeries.coeff m ψ
  map_one' := by
    ext m; change qProd q α m ^ k * MvPowerSeries.coeff m 1 = MvPowerSeries.coeff m 1
    rw [MvPowerSeries.coeff_one]; split_ifs with hm <;> [subst hm; skip] <;> simp
  map_mul' f g := by
    ext m
    let f' : MvPowerSeries (Fin s) ℂ := fun p => qProd q α p ^ k * MvPowerSeries.coeff p f
    let g' : MvPowerSeries (Fin s) ℂ := fun p => qProd q α p ^ k * MvPowerSeries.coeff p g
    change qProd q α m ^ k * MvPowerSeries.coeff m (f * g) = MvPowerSeries.coeff m (f' * g')
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; rw [← hp, qProd_add, mul_pow]
    change qProd q α p.1 ^ k * qProd q α p.2 ^ k *
        (MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g) =
      (qProd q α p.1 ^ k * MvPowerSeries.coeff p.1 f) *
        (qProd q α p.2 ^ k * MvPowerSeries.coeff p.2 g)
    ring
  map_zero' := by ext m; change qProd q α m ^ k * MvPowerSeries.coeff m 0 = _; simp
  map_add' f g := by
    ext m
    change qProd q α m ^ k * MvPowerSeries.coeff m (f + g) =
      qProd q α m ^ k * MvPowerSeries.coeff m f + qProd q α m ^ k * MvPowerSeries.coeff m g
    rw [map_add, mul_add]
  commutes' r := by
    ext m
    change qProd q α m ^ k * MvPowerSeries.coeff m (MvPowerSeries.C r) =
      MvPowerSeries.coeff m (MvPowerSeries.C r)
    rw [MvPowerSeries.coeff_C]; split_ifs with hm <;> [subst hm; skip] <;> simp

@[simp]
theorem mvDilatationPow_coeff {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (k : ℕ)
    (ψ : MvPowerSeries (Fin s) ℂ) (m : Fin s →₀ ℕ) :
    MvPowerSeries.coeff m (mvDilatationPow q α k ψ) =
      qProd q α m ^ k * MvPowerSeries.coeff m ψ := by rfl

/-- The linear $q$-difference operator $L(q^\lambda \tilde{\sigma})$ on `MvPowerSeries`. -/
noncomputable def applyMvLinearOp {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (ψ : MvPowerSeries (Fin s) ℂ) : MvPowerSeries (Fin s) ℂ :=
  fun m => L.eval (qPow q lam * qProd q α m) * MvPowerSeries.coeff m ψ

theorem applyMvLinearOp_def {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (ψ : MvPowerSeries (Fin s) ℂ) :
    applyMvLinearOp L q lam α ψ =
      fun m => L.eval (qPow q lam * qProd q α m) * MvPowerSeries.coeff m ψ := by rfl

@[simp]
theorem applyMvLinearOp_coeff {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (ψ : MvPowerSeries (Fin s) ℂ) (m : Fin s →₀ ℕ) :
    MvPowerSeries.coeff m (applyMvLinearOp L q lam α ψ) =
      L.eval (qPow q lam * qProd q α m) * MvPowerSeries.coeff m ψ := by rfl

/-- Evaluation of the reduced right-hand side
$\widetilde{M}(z_1, \dots, z_s, \tilde{\psi}, \tilde{\sigma}\tilde{\psi}, \dots,
\tilde{\sigma}^n \tilde{\psi})$. -/
noncomputable def evalReducedRHS {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (q : ℂ) (α : Fin s → ℂ) (ψ : MvPowerSeries (Fin s) ℂ) : MvPowerSeries (Fin s) ℂ :=
  MvPolynomial.aeval
    (Sum.elim MvPowerSeries.X (fun j : Fin (n + 1) => mvDilatationPow q α j.val ψ)) M

theorem evalReducedRHS_def {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (q : ℂ) (α : Fin s → ℂ) (ψ : MvPowerSeries (Fin s) ℂ) :
    evalReducedRHS M q α ψ =
      MvPolynomial.aeval
        (Sum.elim MvPowerSeries.X (fun j : Fin (n + 1) => mvDilatationPow q α j.val ψ)) M := by
  rfl

/-- Predicate that $\tilde{\psi}$ solves the reduced equation with zero constant term. -/
def IsReducedSolution {s n : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (ψ : MvPowerSeries (Fin s) ℂ) : Prop :=
  MvPowerSeries.constantCoeff ψ = 0 ∧ applyMvLinearOp L q lam α ψ = evalReducedRHS M q α ψ

theorem isReducedSolution_iff {s n : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (ψ : MvPowerSeries (Fin s) ℂ) :
    IsReducedSolution L q lam α M ψ ↔
      MvPowerSeries.constantCoeff ψ = 0 ∧
        applyMvLinearOp L q lam α ψ = evalReducedRHS M q α ψ := by rfl

/-- Explicit coefficient formula for `evalReducedRHS`. -/
theorem coeff_evalReducedRHS {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (q : ℂ) (α : Fin s → ℂ) (ψ : MvPowerSeries (Fin s) ℂ) (m : Fin s →₀ ℕ) :
    MvPowerSeries.coeff m (evalReducedRHS M q α ψ) =
      ∑ d ∈ M.support, M.coeff d *
        if zPart d ≤ m then
          ∑ l ∈ Finset.finsuppAntidiag (uIndexSet (uPart d)) (m - zPart d),
            ∏ x ∈ uIndexSet (uPart d),
              qProd q α (l x) ^ x.1.val * MvPowerSeries.coeff (l x) ψ
        else 0 := by
  rw [evalReducedRHS_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hprod : (∏ i : Sum (Fin s) (Fin (n + 1)),
        (Sum.elim MvPowerSeries.X
          (fun j : Fin (n + 1) => mvDilatationPow q α j.val ψ) i) ^ d i) =
      MvPowerSeries.monomial (zPart d) 1 *
        ∏ x ∈ uIndexSet (uPart d), mvDilatationPow q α x.1.val ψ := by
    rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    have hz : (∏ i : Fin s, (MvPowerSeries.X i : MvPowerSeries (Fin s) ℂ) ^ d (Sum.inl i)) =
        MvPowerSeries.monomial (zPart d) 1 := by
      simp_rw [← zPart_apply d]; exact prod_X_pow_eq_monomial (zPart d)
    have hu : (∏ j : Fin (n + 1), mvDilatationPow q α j.val ψ ^ d (Sum.inr j)) =
        ∏ x ∈ uIndexSet (uPart d), mvDilatationPow q α x.1.val ψ := by
      simp_rw [← uPart_apply d]
      exact (prod_uIndexSet_fst (uPart d) (fun j => mvDilatationPow q α j.val ψ)).symm
    rw [hz, hu]
  rw [hprod]
  change MvPowerSeries.coeff m (MvPowerSeries.C (M.coeff d) *
      (MvPowerSeries.monomial (zPart d) 1 *
        ∏ x ∈ uIndexSet (uPart d), mvDilatationPow q α x.1.val ψ)) = _
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_mul]
  apply congr_arg (M.coeff d * ·)
  split_ifs with hle
  · rw [one_mul, MvPowerSeries.coeff_prod]
    exact Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun x _ =>
      mvDilatationPow_coeff q α x.1.val ψ (l x)
  · rfl

private lemma multiDeg_lt_of_mem_finsuppAntidiag {s n : ℕ}
    {d : Sum (Fin s) (Fin (n + 1)) →₀ ℕ} {m : Fin s →₀ ℕ}
    {l : ((_ : Fin (n + 1)) × ℕ) →₀ (Fin s →₀ ℕ)}
    (hadm : zPart d ≠ 0 ∨ 2 ≤ multiDeg (uPart d)) (hle : zPart d ≤ m)
    (hl : l ∈ Finset.finsuppAntidiag (uIndexSet (uPart d)) (m - zPart d))
    (hnz : ∀ x ∈ uIndexSet (uPart d), l x ≠ 0)
    {x : (_ : Fin (n + 1)) × ℕ} (hx : x ∈ uIndexSet (uPart d)) :
    multiDeg (l x) < multiDeg m := by
  have hsum : ∑ y ∈ uIndexSet (uPart d), l y = m - zPart d := (Finset.mem_finsuppAntidiag.mp hl).1
  have hdeg_le : multiDeg (l x) ≤ multiDeg (m - zPart d) :=
    multiDeg_le_of_le (hsum ▸ Finset.single_le_sum (f := fun y => l y) (fun _ _ => zero_le) hx)
  have hsub := multiDeg_sub hle
  rcases hadm with hz | hu
  · have := multiDeg_pos_iff.mpr hz; have := multiDeg_le_of_le hle; omega
  · have hne : ((uIndexSet (uPart d)).erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx, uIndexSet_card]; omega
    obtain ⟨y, hy⟩ := hne
    have hpair : l x + l y ≤ m - zPart d := by
      rw [← hsum, ← Finset.add_sum_erase _ _ hx]
      exact add_le_add le_rfl (Finset.single_le_sum (f := fun z => l z) (fun _ _ => zero_le) hy)
    have hpd : multiDeg (l x) + multiDeg (l y) ≤ multiDeg (m - zPart d) := by
      rw [← multiDeg_add]; exact multiDeg_le_of_le hpair
    have := multiDeg_pos_iff.mpr (hnz y (Finset.mem_of_mem_erase hy)); omega

private noncomputable def rhsCoeffSum {s n : ℕ} {R : Type*} [CommRing R]
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (w : (Sum (Fin s) (Fin (n + 1)) →₀ ℕ) → R)
    (f : ((_ : Fin (n + 1)) × ℕ) → (Fin s →₀ ℕ) → R) (m : Fin s →₀ ℕ) : R :=
  ∑ d ∈ M.support, w d *
    if zPart d ≤ m then
      ∑ l ∈ Finset.finsuppAntidiag (uIndexSet (uPart d)) (m - zPart d),
        ∏ x ∈ uIndexSet (uPart d), f x (l x)
    else 0

private lemma rhsCoeffSum_zero {s n : ℕ} {R : Type*} [CommRing R]
    {M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ} (hM : IsAdmissibleReducedPoly M)
    (w : (Sum (Fin s) (Fin (n + 1)) →₀ ℕ) → R)
    (f : ((_ : Fin (n + 1)) × ℕ) → (Fin s →₀ ℕ) → R) (hf0 : ∀ x, f x 0 = 0) :
    rhsCoeffSum M w f 0 = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  split_ifs with hle
  · have hz0 : zPart d = 0 := le_antisymm hle zero_le
    have hu : 2 ≤ multiDeg (uPart d) := (hM d hd).resolve_left (not_not.mpr hz0)
    have hne : (uIndexSet (uPart d)).Nonempty := by rw [← Finset.card_pos, uIndexSet_card]; omega
    obtain ⟨x₀, hx₀⟩ := hne
    rw [Finset.sum_eq_zero fun l hl => ?_, mul_zero]
    have hsum : ∑ y ∈ uIndexSet (uPart d), l y = 0 := by
      simpa [hz0] using (Finset.mem_finsuppAntidiag.mp hl).1
    have hl0 : l x₀ = 0 := le_antisymm
      (hsum ▸ Finset.single_le_sum (f := fun y => l y) (fun _ _ => zero_le) hx₀) zero_le
    exact Finset.prod_eq_zero hx₀ (by rw [hl0, hf0])
  · rw [mul_zero]

private lemma rhsCoeffSum_congr {s n : ℕ} {R : Type*} [CommRing R]
    {M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ} (hM : IsAdmissibleReducedPoly M)
    (w : (Sum (Fin s) (Fin (n + 1)) →₀ ℕ) → R)
    (f g : ((_ : Fin (n + 1)) × ℕ) → (Fin s →₀ ℕ) → R) (m : Fin s →₀ ℕ)
    (hf0 : ∀ x, f x 0 = 0) (hg0 : ∀ x, g x 0 = 0)
    (heq : ∀ k, multiDeg k < multiDeg m → ∀ x, f x k = g x k) :
    rhsCoeffSum M w f m = rhsCoeffSum M w g m := by
  refine Finset.sum_congr rfl fun d hd => congr_arg (w d * ·) ?_
  split_ifs with hle
  · refine Finset.sum_congr rfl fun l hl => ?_
    by_cases hnz : ∀ x ∈ uIndexSet (uPart d), l x ≠ 0
    · exact Finset.prod_congr rfl fun x hx =>
        heq (l x) (multiDeg_lt_of_mem_finsuppAntidiag (hM d hd) hle hl hnz hx) x
    · push Not at hnz; obtain ⟨x₀, hx₀, hl0⟩ := hnz
      rw [Finset.prod_eq_zero hx₀ (by rw [hl0, hf0]), Finset.prod_eq_zero hx₀ (by rw [hl0, hg0])]
  · rfl

private noncomputable def reducedSol {s n : ℕ} (L : Polynomial ℂ) (q lam : ℂ)
    (α : Fin s → ℂ) (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) :
    MvPowerSeries (Fin s) ℂ :=
  WellFounded.fix (InvImage.wf multiDeg wellFounded_lt) fun m rec =>
    if m = 0 then 0
    else (L.eval (qPow q lam * qProd q α m))⁻¹ *
      rhsCoeffSum M M.coeff (fun x k => qProd q α k ^ x.1.val *
        if hx : multiDeg k < multiDeg m then rec k hx else 0) m

private lemma coeff_reducedSol {s n : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (m : Fin s →₀ ℕ) :
    MvPowerSeries.coeff m (reducedSol L q lam α M) =
      if m = 0 then 0
      else (L.eval (qPow q lam * qProd q α m))⁻¹ *
        rhsCoeffSum M M.coeff (fun x k => qProd q α k ^ x.1.val *
          if multiDeg k < multiDeg m then
            MvPowerSeries.coeff k (reducedSol L q lam α M)
          else 0) m := by
  change reducedSol L q lam α M m = _
  conv_lhs => rw [reducedSol, WellFounded.fix_eq]
  rfl

/-- Uniqueness of a formal power series solution to the reduced equation. -/
theorem reducedSolution_unique {s n : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) {ψ₁ ψ₂ : MvPowerSeries (Fin s) ℂ}
    (hM : IsAdmissibleReducedPoly M)
    (hL : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0)
    (h₁ : IsReducedSolution L q lam α M ψ₁) (h₂ : IsReducedSolution L q lam α M ψ₂) :
    ψ₁ = ψ₂ := by
  ext m
  induction hdeg : multiDeg m using Nat.strong_induction_on generalizing m with
  | _ r ih =>
    by_cases hm : m = 0
    · subst hm; simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h₁.1, h₂.1]
    · have hEq₁ := congr_arg (MvPowerSeries.coeff m) h₁.2
      have hEq₂ := congr_arg (MvPowerSeries.coeff m) h₂.2
      rw [applyMvLinearOp_coeff, coeff_evalReducedRHS] at hEq₁ hEq₂
      have hrhs := rhsCoeffSum_congr hM M.coeff
        (fun x k => qProd q α k ^ x.1.val * MvPowerSeries.coeff k ψ₁)
        (fun x k => qProd q α k ^ x.1.val * MvPowerSeries.coeff k ψ₂) m
        (fun _ => by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h₁.1, mul_zero])
        (fun _ => by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h₂.1, mul_zero])
        (fun k hlt _ => by rw [ih (multiDeg k) (hdeg ▸ hlt) k rfl])
      exact mul_left_cancel₀ (hL m hm) (hEq₁.trans (hrhs.trans hEq₂.symm))

/-- Existence and uniqueness of the formal power series solution to the reduced equation
when `M` is admissible and $L(q^\lambda {\bf q}^{\bf m}) \neq 0$ for all ${\bf m} \neq 0$. -/
theorem exists_unique_reducedSolution {s n : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (hM : IsAdmissibleReducedPoly M)
    (hL : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0) :
    ∃! ψ : MvPowerSeries (Fin s) ℂ, IsReducedSolution L q lam α M ψ := by
  let ψ₀ := reducedSol L q lam α M
  have h0 : MvPowerSeries.constantCoeff ψ₀ = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_reducedSol]; simp
  have hsol : IsReducedSolution L q lam α M ψ₀ := by
    refine ⟨h0, ?_⟩; ext m; rw [applyMvLinearOp_coeff, coeff_evalReducedRHS]
    by_cases hm : m = 0
    · subst hm
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_zero]
      exact (rhsCoeffSum_zero hM M.coeff
        (fun x k => qProd q α k ^ x.1.val * MvPowerSeries.coeff k ψ₀) fun _ => by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_zero]).symm
    · rw [coeff_reducedSol, ite_eq_right_iff.mpr fun h => (hm h).elim, ← mul_assoc,
        mul_inv_cancel₀ (hL m hm), one_mul]
      exact rhsCoeffSum_congr hM M.coeff
        (fun x k => qProd q α k ^ x.1.val *
          if multiDeg k < multiDeg m then MvPowerSeries.coeff k ψ₀ else 0)
        (fun x k => qProd q α k ^ x.1.val * MvPowerSeries.coeff k ψ₀) m
        (fun _ => by
          have : 0 < multiDeg m := multiDeg_pos_iff.mpr hm
          simp [this, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0])
        (fun _ => by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_zero])
        (fun _ hlt _ => by simp [hlt])
  exact ⟨ψ₀, hsol, fun ψ hψ => reducedSolution_unique L q lam α M hM hL hψ hsol⟩

/-! ### Part 2: Majorant Equation, Majorant Series, and Exponential Bound -/

/-- Evaluation of the majorant right-hand side on a real multivariate power series $\Psi$. -/
noncomputable def evalMajorantRHS {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (Ψ : MvPowerSeries (Fin s) ℝ) : MvPowerSeries (Fin s) ℝ :=
  ∑ d ∈ M.support,
    MvPowerSeries.C ‖M.coeff d‖ *
      (∏ i : Fin s, (MvPowerSeries.X i : MvPowerSeries (Fin s) ℝ) ^ (zPart d i)) *
      Ψ ^ multiDeg (uPart d)

theorem evalMajorantRHS_def {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (Ψ : MvPowerSeries (Fin s) ℝ) :
    evalMajorantRHS M Ψ =
      ∑ d ∈ M.support,
        MvPowerSeries.C ‖M.coeff d‖ *
          (∏ i : Fin s, (MvPowerSeries.X i : MvPowerSeries (Fin s) ℝ) ^ (zPart d i)) *
          Ψ ^ multiDeg (uPart d) := by rfl

/-- Explicit coefficient formula for `evalMajorantRHS`. -/
theorem coeff_evalMajorantRHS {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (Ψ : MvPowerSeries (Fin s) ℝ) (m : Fin s →₀ ℕ) :
    MvPowerSeries.coeff m (evalMajorantRHS M Ψ) =
      ∑ d ∈ M.support, ‖M.coeff d‖ *
        if zPart d ≤ m then
          ∑ l ∈ Finset.finsuppAntidiag (uIndexSet (uPart d)) (m - zPart d),
            ∏ x ∈ uIndexSet (uPart d), MvPowerSeries.coeff (l x) Ψ
        else 0 := by
  rw [evalMajorantRHS_def, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_assoc, MvPowerSeries.coeff_C_mul, prod_X_pow_eq_monomial,
    MvPowerSeries.coeff_monomial_mul]
  apply congr_arg (‖M.coeff d‖ * ·)
  split_ifs with hle
  · rw [one_mul, ← uIndexSet_card (uPart d), ← Finset.prod_const, MvPowerSeries.coeff_prod]
  · rfl

/-- The majorant power series $\Psi = \sum_{|{\bf m}| > 0} C_{\bf m} z_1^{m_1} \dots z_s^{m_s}$
solving the majorant equation, constructed recursively by strong induction on $|{\bf m}|$. -/
noncomputable def majorantSeries {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (nuTilde : ℝ) :
    MvPowerSeries (Fin s) ℝ :=
  WellFounded.fix (InvImage.wf multiDeg wellFounded_lt) fun m rec =>
    if m = 0 then 0
    else nuTilde⁻¹ * rhsCoeffSum M (fun d => ‖M.coeff d‖)
      (fun _ k => if hx : multiDeg k < multiDeg m then rec k hx else 0) m

private lemma coeff_majorantSeries {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (nuTilde : ℝ) (m : Fin s →₀ ℕ) :
    MvPowerSeries.coeff m (majorantSeries M nuTilde) =
      if m = 0 then 0
      else nuTilde⁻¹ * rhsCoeffSum M (fun d => ‖M.coeff d‖)
        (fun _ k => if multiDeg k < multiDeg m then
          MvPowerSeries.coeff k (majorantSeries M nuTilde) else 0) m := by
  change majorantSeries M nuTilde m = _
  conv_lhs => rw [majorantSeries, WellFounded.fix_eq]
  rfl

@[simp]
theorem majorantSeries_constantCoeff {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (nuTilde : ℝ) :
    MvPowerSeries.constantCoeff (majorantSeries M nuTilde) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_majorantSeries]; simp

/-- All coefficients of `majorantSeries` are nonnegative when `0 < nuTilde`. -/
theorem majorantSeries_coeff_nonneg {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) {nuTilde : ℝ} (hnu : 0 < nuTilde)
    (m : Fin s →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff m (majorantSeries M nuTilde) := by
  induction hdeg : multiDeg m using Nat.strong_induction_on generalizing m with
  | _ r ih =>
    rw [coeff_majorantSeries]; split_ifs with hm
    · exact le_rfl
    · refine mul_nonneg (inv_nonneg.mpr hnu.le) (Finset.sum_nonneg fun d _ =>
        mul_nonneg (norm_nonneg _) ?_)
      split_ifs
      · refine Finset.sum_nonneg fun l _ => Finset.prod_nonneg fun x _ => ?_
        dsimp only
        split_ifs with hlt
        · exact ih (multiDeg (l x)) (hdeg ▸ hlt) (l x) rfl
        · exact le_rfl
      · exact le_rfl

/-- The majorant series satisfies $\tilde{\nu} \Psi = \Phi(z, \Psi)$. -/
theorem majorantSeries_isSolution {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) {nuTilde : ℝ}
    (hnu : 0 < nuTilde) (hM : IsAdmissibleReducedPoly M) :
    MvPowerSeries.C nuTilde * majorantSeries M nuTilde =
      evalMajorantRHS M (majorantSeries M nuTilde) := by
  have h0 := majorantSeries_constantCoeff M nuTilde
  ext m; rw [MvPowerSeries.coeff_C_mul, coeff_evalMajorantRHS]
  by_cases hm : m = 0
  · subst hm; rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_zero]
    exact (rhsCoeffSum_zero hM (fun d => ‖M.coeff d‖)
      (fun _ k => MvPowerSeries.coeff k (majorantSeries M nuTilde)) fun _ => by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]).symm
  · rw [coeff_majorantSeries, ite_eq_right_iff.mpr fun h => (hm h).elim, ← mul_assoc,
      mul_inv_cancel₀ hnu.ne', one_mul]
    exact rhsCoeffSum_congr hM (fun d => ‖M.coeff d‖)
      (fun _ k => if multiDeg k < multiDeg m then
        MvPowerSeries.coeff k (majorantSeries M nuTilde) else 0)
      (fun _ k => MvPowerSeries.coeff k (majorantSeries M nuTilde)) m
      (fun _ => by
        have : 0 < multiDeg m := multiDeg_pos_iff.mpr hm
        simp [this, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0])
      (fun _ => by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0])
      (fun _ hlt _ => by simp [hlt])

/-- Uniqueness of the formal power series solution to the majorant equation. -/
theorem majorantSeries_unique {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) {nuTilde : ℝ}
    (hnu : 0 < nuTilde) (hM : IsAdmissibleReducedPoly M)
    {Ψ : MvPowerSeries (Fin s) ℝ} (hΨ0 : MvPowerSeries.constantCoeff Ψ = 0)
    (hΨ : MvPowerSeries.C nuTilde * Ψ = evalMajorantRHS M Ψ) :
    Ψ = majorantSeries M nuTilde := by
  have hsol := majorantSeries_isSolution M hnu hM
  have h0' := majorantSeries_constantCoeff M nuTilde
  ext m
  induction hdeg : multiDeg m using Nat.strong_induction_on generalizing m with
  | _ r ih =>
    by_cases hm : m = 0
    · subst hm; simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ0, h0']
    · have hEq₁ := congr_arg (MvPowerSeries.coeff m) hΨ
      have hEq₂ := congr_arg (MvPowerSeries.coeff m) hsol
      rw [MvPowerSeries.coeff_C_mul, coeff_evalMajorantRHS] at hEq₁ hEq₂
      have hrhs := rhsCoeffSum_congr hM (fun d => ‖M.coeff d‖)
        (fun _ k => MvPowerSeries.coeff k Ψ)
        (fun _ k => MvPowerSeries.coeff k (majorantSeries M nuTilde)) m
        (fun _ => by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ0])
        (fun _ => by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0'])
        (fun k hlt _ => ih (multiDeg k) (hdeg ▸ hlt) k rfl)
      exact mul_left_cancel₀ hnu.ne' (hEq₁.trans (hrhs.trans hEq₂.symm))

/-! #### Exponential Growth Bound for `majorantSeries` -/

private def degSet (s r : ℕ) : Finset (Fin s →₀ ℕ) :=
  Finset.finsuppAntidiag (Finset.univ : Finset (Fin s)) r

private lemma mem_degSet {s r : ℕ} {m : Fin s →₀ ℕ} : m ∈ degSet s r ↔ multiDeg m = r := by
  simp [degSet, Finset.mem_finsuppAntidiag, multiDeg_eq_sum]

private noncomputable def degSum {s : ℕ} (f : MvPowerSeries (Fin s) ℝ) (r : ℕ) : ℝ :=
  ∑ m ∈ degSet s r, MvPowerSeries.coeff m f

private lemma degSet_zero (s : ℕ) : degSet s 0 = {0} := by
  ext m; simp only [mem_degSet, Finset.mem_singleton]
  exact ⟨fun h => by by_contra hne; have := multiDeg_pos_iff.mpr hne; omega, fun h => by simp [h]⟩

private lemma degSum_one {s : ℕ} (r : ℕ) : degSum (1 : MvPowerSeries (Fin s) ℝ) r =
    if r = 0 then 1 else 0 := by
  split_ifs with hr
  · subst hr; rw [degSum, degSet_zero, Finset.sum_singleton, MvPowerSeries.coeff_zero_one]
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [mem_degSet] at hm
    have hne : m ≠ 0 := fun h0 => by rw [h0, multiDeg_zero] at hm; omega
    rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h => (hne h).elim]

private lemma sum_inv_sq_le_two_sub (N : ℕ) (hN : 1 ≤ N) :
    ∑ a ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (a : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have : Finset.Ico 1 2 = {1} := by decide
      rw [show (0 : ℕ) + 1 + 1 = 2 by rfl, this, Finset.sum_singleton]; norm_num
    | succ k' =>
      have hsplit : Finset.Ico 1 (k' + 2 + 1) =
          insert (k' + 2) (Finset.Ico 1 (k' + 1 + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih (Nat.succ_pos _)
      have h1 : (0 : ℝ) < (k' + 1 : ℝ) := by positivity
      have h2 : (0 : ℝ) < (k' + 2 : ℝ) := by positivity
      have hstep : (1 : ℝ) / (k' + 2 : ℝ) ^ 2 ≤ 1 / (k' + 1 : ℝ) - 1 / (k' + 2 : ℝ) := by
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (pow_pos h2 2) (mul_pos h1 h2)]
        nlinarith
      push_cast at hih ⊢; rw [show (k' : ℝ) + 1 + 1 = (k' : ℝ) + 2 by ring]; linarith

private lemma conv_inv_sq_le {d : ℕ} (hd : 2 ≤ d) :
    ∑ a ∈ Finset.Ico 1 d, (1 : ℝ) / ((a : ℝ) ^ 2 * ((d - a : ℕ) : ℝ) ^ 2) ≤
      8 / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpoint : ∀ a ∈ Finset.Ico 1 d,
      (1 : ℝ) / ((a : ℝ) ^ 2 * ((d - a : ℕ) : ℝ) ^ 2) ≤
        (2 / (d : ℝ) ^ 2) * ((1 : ℝ) / (a : ℝ) ^ 2 + (1 : ℝ) / ((d - a : ℕ) : ℝ) ^ 2) := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have ha1 : 1 ≤ a := ha.1; have hb1 : 1 ≤ d - a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < ((d - a : ℕ) : ℝ) := by positivity
    have hab : (a : ℝ) + ((d - a : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le ha.2.le
    rw [div_add_div _ _ (pow_pos ha_pos 2).ne' (pow_pos hb_pos 2).ne', div_mul_div_comm,
      div_le_div_iff₀ (mul_pos (pow_pos ha_pos 2) (pow_pos hb_pos 2))
        (mul_pos (pow_pos hd_pos 2) (mul_pos (pow_pos ha_pos 2) (pow_pos hb_pos 2)))]
    have hsq : (d : ℝ) ^ 2 ≤ 2 * ((a : ℝ) ^ 2 + ((d - a : ℕ) : ℝ) ^ 2) := by
      rw [← hab]; nlinarith [sq_nonneg ((a : ℝ) - ((d - a : ℕ) : ℝ))]
    have : (0 : ℝ) < (a : ℝ) ^ 2 * ((d - a : ℕ) : ℝ) ^ 2 :=
      mul_pos (pow_pos ha_pos 2) (pow_pos hb_pos 2)
    nlinarith
  have hsym : ∑ a ∈ Finset.Ico 1 d, (1 : ℝ) / ((d - a : ℕ) : ℝ) ^ 2 =
      ∑ a ∈ Finset.Ico 1 d, (1 : ℝ) / (a : ℝ) ^ 2 :=
    Finset.sum_bij (fun a _ => d - a) (fun a ha => by rw [Finset.mem_Ico] at ha ⊢; omega)
      (fun a₁ ha₁ a₂ ha₂ h => by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
      (fun b hb => ⟨d - b, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hb; omega), by
        rw [Finset.mem_Ico] at hb; omega⟩) (fun _ _ => rfl)
  have hsum2 : ∑ a ∈ Finset.Ico 1 d, (1 : ℝ) / (a : ℝ) ^ 2 ≤ 2 := by
    have hle := sum_inv_sq_le_two_sub (d - 1) (by omega)
    rw [show (d - 1) + 1 = d by omega] at hle
    have : (0 : ℝ) ≤ 1 / ((d - 1 : ℕ) : ℝ) := by positivity
    linarith
  calc ∑ a ∈ Finset.Ico 1 d, (1 : ℝ) / ((a : ℝ) ^ 2 * ((d - a : ℕ) : ℝ) ^ 2)
      ≤ (2 / (d : ℝ) ^ 2) * ((∑ a ∈ Finset.Ico 1 d, (1 : ℝ) / (a : ℝ) ^ 2) +
          ∑ a ∈ Finset.Ico 1 d, (1 : ℝ) / ((d - a : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum hpoint
    _ ≤ (2 / (d : ℝ) ^ 2) * (2 + 2) := by
        rw [hsym]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8 / (d : ℝ) ^ 2 := by ring

private lemma degSum_monomial_mul {s : ℕ} (k : Fin s →₀ ℕ) (g : MvPowerSeries (Fin s) ℝ) (r : ℕ) :
    degSum (MvPowerSeries.monomial k 1 * g) r =
      if multiDeg k ≤ r then degSum g (r - multiDeg k) else 0 := by
  simp only [degSum, MvPowerSeries.coeff_monomial_mul, one_mul]; split_ifs with hkr
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ => m - k)
      (fun m hm => by
        rw [Finset.mem_filter, mem_degSet] at hm; rw [mem_degSet, multiDeg_sub hm.2, hm.1])
      (fun m₁ hm₁ m₂ hm₂ h => by
        rw [Finset.mem_filter] at hm₁ hm₂
        rw [← tsub_add_cancel_of_le hm₁.2, ← tsub_add_cancel_of_le hm₂.2, h])
      (fun m' hm' => ⟨k + m', by
        rw [mem_degSet] at hm'; rw [Finset.mem_filter, mem_degSet, multiDeg_add, hm']
        exact ⟨by omega, le_add_right le_rfl⟩, add_tsub_cancel_left k m'⟩) (fun _ _ => rfl)
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [mem_degSet] at hm
    exact ite_eq_right_iff.mpr fun hle => (hkr (hm ▸ multiDeg_le_of_le hle)).elim

private lemma degSum_mul {s : ℕ} (g h : MvPowerSeries (Fin s) ℝ) (t : ℕ) :
    degSum (g * h) t =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal t, degSum g a.1 * degSum h a.2 := by
  simp only [degSum, MvPowerSeries.coeff_mul, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']; symm
  refine Finset.sum_bij (fun x _ => ⟨x.2.1 + x.2.2, x.2⟩)
    (fun x hx => by
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
        mem_degSet, mem_degSet] at hx
      rw [Finset.mem_sigma, mem_degSet, Finset.HasAntidiagonal.mem_antidiagonal, multiDeg_add]
      exact ⟨by omega, rfl⟩)
    (fun x₁ hx₁ x₂ hx₂ heq => by
      rw [Finset.mem_sigma, Finset.mem_product, mem_degSet, mem_degSet] at hx₁ hx₂
      have h2 : x₁.2 = x₂.2 := by simpa using congr_arg Sigma.snd heq
      exact Sigma.ext (Prod.ext (by rw [← hx₁.2.1, ← hx₂.2.1, h2])
        (by rw [← hx₁.2.2, ← hx₂.2.2, h2])) (by simp [h2]))
    (fun y hy => by
      rw [Finset.mem_sigma, mem_degSet, Finset.HasAntidiagonal.mem_antidiagonal] at hy
      exact ⟨⟨(multiDeg y.2.1, multiDeg y.2.2), y.2⟩,
        by rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
          mem_degSet, mem_degSet]; exact ⟨by rw [← multiDeg_add, hy.2, hy.1], rfl, rfl⟩,
        Sigma.ext hy.2 (by simp)⟩) (fun _ _ => rfl)

private lemma degSum_pow_le {s : ℕ} {Ψ : MvPowerSeries (Fin s) ℝ}
    (hΨ0 : MvPowerSeries.constantCoeff Ψ = 0) (hΨ_nn : ∀ m, 0 ≤ MvPowerSeries.coeff m Ψ)
    {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) {B : ℕ}
    (hB : ∀ j, 1 ≤ j → j ≤ B → degSum Ψ j ≤ ε * K ^ j / (j : ℝ) ^ 2) :
    ∀ P : ℕ, 1 ≤ P →
      degSum (Ψ ^ P) 0 = 0 ∧
      ∀ t : ℕ, 1 ≤ t → (P = 1 ∧ t ≤ B ∨ 2 ≤ P ∧ t ≤ B + 1) →
        degSum (Ψ ^ P) t ≤ (8 : ℝ) ^ (P - 1) * ε ^ P * K ^ t / (t : ℝ) ^ 2 := by
  have hS0 : degSum Ψ 0 = 0 := by
    rw [degSum, degSet_zero, Finset.sum_singleton,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ0]
  have hS_nn : ∀ j, 0 ≤ degSum Ψ j := fun j => Finset.sum_nonneg fun m _ => hΨ_nn m
  intro P hP; induction P with
  | zero => omega
  | succ P' ih =>
    cases P' with
    | zero =>
      refine ⟨by simpa using hS0, fun t ht hcond => ?_⟩
      rcases hcond with ⟨_, htB⟩ | ⟨h2, _⟩ <;> [simpa using hB t ht htB; omega]
    | succ P'' =>
      obtain ⟨ih0, ih_pos⟩ := ih (Nat.succ_pos _)
      refine ⟨by rw [pow_succ, degSum_mul]; simp [hS0], fun t ht hcond => ?_⟩
      have htB : t ≤ B + 1 := by rcases hcond with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [pow_succ, degSum_mul]
      by_cases ht1 : t = 1
      · subst ht1
        have hz : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal 1,
            degSum (Ψ ^ (P'' + 1)) a.1 * degSum Ψ a.2 = 0 :=
          Finset.sum_eq_zero fun a ha => by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
            rcases (by omega : a.1 = 0 ∨ a.2 = 0) with h1 | h2 <;>
              [rw [h1, ih0, zero_mul]; rw [h2, hS0, mul_zero]]
        rw [hz]; positivity
      · have hfilt : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal t,
            degSum (Ψ ^ (P'' + 1)) a.1 * degSum Ψ a.2 =
            ∑ a ∈ Finset.Ico 1 t, degSum (Ψ ^ (P'' + 1)) a * degSum Ψ (t - a) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => degSum (Ψ ^ (P'' + 1)) a * degSum Ψ b)]
          have hsub : Finset.Ico 1 t ⊆ Finset.range (t + 1) := fun x hx => by
            rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
          rw [← Finset.sum_subset hsub]; intro a ha hnot
          rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hnot
          rcases (by omega : a = 0 ∨ a = t) with rfl | rfl <;>
            [rw [ih0, zero_mul]; rw [Nat.sub_self, hS0, mul_zero]]
        rw [hfilt]
        have hle_sum : ∑ a ∈ Finset.Ico 1 t, degSum (Ψ ^ (P'' + 1)) a * degSum Ψ (t - a) ≤
            (8 : ℝ) ^ P'' * ε ^ (P'' + 2) * K ^ t *
              ∑ a ∈ Finset.Ico 1 t, (1 : ℝ) / ((a : ℝ) ^ 2 * ((t - a : ℕ) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_; rw [Finset.mem_Ico] at ha
          have h1 := ih_pos a ha.1 (by by_cases h0 : P'' = 0 <;> [left; right] <;> omega)
          have h2 := hB (t - a) (by omega) (by omega)
          have hKp : K ^ a * K ^ (t - a) = K ^ t := by rw [← pow_add, Nat.add_sub_of_le ha.2.le]
          calc degSum (Ψ ^ (P'' + 1)) a * degSum Ψ (t - a)
              ≤ ((8 : ℝ) ^ P'' * ε ^ (P'' + 1) * K ^ a / (a : ℝ) ^ 2) *
                  (ε * K ^ (t - a) / ((t - a : ℕ) : ℝ) ^ 2) :=
                mul_le_mul h1 h2 (hS_nn _) (by positivity)
            _ = (8 : ℝ) ^ P'' * (ε ^ (P'' + 1) * ε) * (K ^ a * K ^ (t - a)) *
                  (1 / ((a : ℝ) ^ 2 * ((t - a : ℕ) : ℝ) ^ 2)) := by ring
            _ = (8 : ℝ) ^ P'' * ε ^ (P'' + 2) * K ^ t *
                  (1 / ((a : ℝ) ^ 2 * ((t - a : ℕ) : ℝ) ^ 2)) := by rw [← pow_succ, hKp]
        calc _ ≤ (8 : ℝ) ^ P'' * ε ^ (P'' + 2) * K ^ t * (8 / (t : ℝ) ^ 2) :=
              hle_sum.trans (mul_le_mul_of_nonneg_left
                (conv_inv_sq_le (by omega)) (by positivity))
          _ = (8 : ℝ) ^ (P'' + 2 - 1) * ε ^ (P'' + 2) * K ^ t / (t : ℝ) ^ 2 := by
              rw [show P'' + 2 - 1 = P'' + 1 by omega, pow_succ]; ring

/-- Exponential growth bound on the coefficients $C_{\bf m}$ of the majorant series $\Psi$
(proving convergence of $\Psi$ on a polydisc around the origin). -/
theorem majorantSeries_exp_bound {s n : ℕ}
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) {nuTilde : ℝ}
    (hnu : 0 < nuTilde) (hM : IsAdmissibleReducedPoly M) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      MvPowerSeries.coeff m (majorantSeries M nuTilde) ≤ K ^ multiDeg m := by
  let Ψ := majorantSeries M nuTilde
  have hΨ0 := majorantSeries_constantCoeff M nuTilde
  have hΨ_nn := majorantSeries_coeff_nonneg M hnu
  have hsol := majorantSeries_isSolution M hnu hM
  let W : (Sum (Fin s) (Fin (n + 1)) →₀ ℕ) → ℝ := fun d =>
    ‖M.coeff d‖ * (1 + (multiDeg (zPart d) : ℝ)) ^ 2 * (8 : ℝ) ^ (multiDeg (uPart d) - 1)
  have hW_nn : ∀ d, 0 ≤ W d := fun d => by positivity
  let C : ℝ := ∑ d ∈ M.support, W d
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun d _ => hW_nn d
  let ε : ℝ := min 1 (nuTilde / (2 * (C + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_C : C * ε ≤ nuTilde / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nn).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  let K : ℝ := max 1 (2 * (C + 1) / (nuTilde * ε))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hK_C : C / (ε * K) ≤ nuTilde / 2 := by
    have h2 : 2 * (C + 1) / nuTilde ≤ ε * K := by
      calc 2 * (C + 1) / nuTilde = ε * (2 * (C + 1) / (nuTilde * ε)) := by
            field_simp [hnu.ne', hε_pos.ne']
        _ ≤ ε * K := mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le
    rw [div_le_iff₀ hnu] at h2; rw [div_le_div_iff₀ (mul_pos hε_pos hK_pos) two_pos]; nlinarith
  have hdeg_bound : ∀ r : ℕ, 1 ≤ r → degSum Ψ r ≤ ε * K ^ r / (r : ℝ) ^ 2 := by
    intro r; induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr; have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      set T : ℝ := ε * K ^ r / (r : ℝ) ^ 2
      have hT_nn : 0 ≤ T := by positivity
      have hnu_S : nuTilde * degSum Ψ r = ∑ d ∈ M.support, ‖M.coeff d‖ *
          if multiDeg (zPart d) ≤ r then degSum (Ψ ^ multiDeg (uPart d)) (r - multiDeg (zPart d))
          else 0 := by
        rw [degSum, Finset.mul_sum]
        have hstep : ∀ m ∈ degSet s r, nuTilde * MvPowerSeries.coeff m Ψ =
            ∑ d ∈ M.support, ‖M.coeff d‖ * MvPowerSeries.coeff m
              (MvPowerSeries.monomial (zPart d) 1 * Ψ ^ multiDeg (uPart d)) := fun m _ => by
          have := congr_arg (MvPowerSeries.coeff m) hsol
          rw [MvPowerSeries.coeff_C_mul, evalMajorantRHS_def, map_sum] at this; rw [this]
          exact Finset.sum_congr rfl fun d _ => by
            rw [mul_assoc, MvPowerSeries.coeff_C_mul, prod_X_pow_eq_monomial]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => by
          rw [← Finset.mul_sum]; exact congr_arg (‖M.coeff d‖ * ·) (degSum_monomial_mul ..)
      have hB : ∀ j, 1 ≤ j → j ≤ r - 1 → degSum Ψ j ≤ ε * K ^ j / (j : ℝ) ^ 2 :=
        fun j hj1 hj2 => ih j (by omega) hj1
      have hterm : ∀ d ∈ M.support, ‖M.coeff d‖ * (if multiDeg (zPart d) ≤ r then
          degSum (Ψ ^ multiDeg (uPart d)) (r - multiDeg (zPart d)) else 0) ≤
          (W d / (ε * K) + W d * ε) * T := by
        intro d hd; set kd := multiDeg (zPart d); set Pd := multiDeg (uPart d)
        split_ifs with hkr
        · by_cases hPd0 : Pd = 0
          · rw [hPd0, pow_zero, degSum_one]; split_ifs with hsub0
            · have hreq : (r : ℝ) = (kd : ℝ) := by exact_mod_cast (by omega : r = kd)
              have hW_ge : ‖M.coeff d‖ * (r : ℝ) ^ 2 ≤ W d := by
                dsimp only [W]; rw [show (8 : ℝ) ^ (Pd - 1) = 1 by rw [hPd0]; simp, mul_one]
                exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
              have hle1 : ‖M.coeff d‖ ≤ W d / (ε * K) * T := by
                rw [show W d / (ε * K) * T = (W d / (r : ℝ) ^ 2) * (K ^ r / K) by
                  dsimp only [T]; field_simp [hε_pos.ne', hK_pos.ne', hr_pos.ne']]
                have h1 : ‖M.coeff d‖ ≤ W d / (r : ℝ) ^ 2 :=
                  (le_div_iff₀ (pow_pos hr_pos 2)).mpr hW_ge
                have h2 : 1 ≤ K ^ r / K := (one_le_div hK_pos).mpr
                  (by simpa using pow_le_pow_right₀ hK_ge1 hr)
                nlinarith [norm_nonneg (M.coeff d)]
              rw [mul_one]
              have : 0 ≤ W d * ε * T := by positivity
              linarith
            · rw [mul_zero]; positivity
          · obtain ⟨hpow0, hpow_pos⟩ :=
              degSum_pow_le hΨ0 hΨ_nn hε_pos.le hK_pos.le hB Pd (by omega)
            by_cases hkd0 : kd = 0
            · have hPd2 : 2 ≤ Pd := (hM d hd).resolve_left fun hne => by
                have := multiDeg_pos_iff.mpr hne; omega
              rw [show r - kd = r by omega]
              have hbound := hpow_pos r hr (Or.inr ⟨hPd2, by omega⟩)
              have hε2 : ε ^ Pd ≤ ε * ε := by
                calc ε ^ Pd = ε ^ 2 * ε ^ (Pd - 2) := by rw [← pow_add, Nat.add_sub_of_le hPd2]
                  _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left
                      (pow_le_one₀ hε_pos.le hε_le1) (by positivity)
                  _ = ε * ε := by ring
              have hkd_nn : (0 : ℝ) ≤ (kd : ℝ) := Nat.cast_nonneg kd
              have hW_ge : ‖M.coeff d‖ * (8 : ℝ) ^ (Pd - 1) ≤ W d := by
                dsimp only [W]
                have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (1 + (kd : ℝ)) ^ 2 by nlinarith)
                  (norm_nonneg (M.coeff d))
                nlinarith [pow_nonneg (show (0 : ℝ) ≤ 8 by norm_num) (Pd - 1)]
              have hle1 : ‖M.coeff d‖ * degSum (Ψ ^ Pd) r ≤ W d * ε * T := by
                calc _ ≤ ‖M.coeff d‖ * ((8 : ℝ) ^ (Pd - 1) * ε ^ Pd * K ^ r / (r : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
                  _ ≤ ‖M.coeff d‖ * ((8 : ℝ) ^ (Pd - 1) * (ε * ε) * K ^ r / (r : ℝ) ^ 2) := by
                      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                      rw [div_le_div_iff_of_pos_right (pow_pos hr_pos 2)]
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hε2 (by positivity)) (by positivity)
                  _ = ‖M.coeff d‖ * (8 : ℝ) ^ (Pd - 1) * ε * T := by dsimp only [T]; ring
                  _ ≤ W d * ε * T := mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hW_ge hε_pos.le) hT_nn
              have : 0 ≤ W d / (ε * K) * T := by positivity
              linarith
            · by_cases hsub0 : r - kd = 0
              · rw [hsub0, hpow0, mul_zero]; positivity
              · have hsub1 : 1 ≤ r - kd := by omega
                have hbound := hpow_pos (r - kd) hsub1
                  (by by_cases h1 : Pd = 1 <;> [left; right] <;> omega)
                have hε1 : ε ^ Pd ≤ ε := by
                  calc ε ^ Pd = ε * ε ^ (Pd - 1) := by
                        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
                    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
                        (pow_le_one₀ hε_pos.le hε_le1) hε_pos.le
                    _ = ε := mul_one ε
                have ht_pos : (0 : ℝ) < ((r - kd : ℕ) : ℝ) := by positivity
                have hrt : (r : ℝ) ≤ (1 + (kd : ℝ)) * ((r - kd : ℕ) : ℝ) := by
                  have h1 : (r : ℝ) = ((r - kd : ℕ) : ℝ) + (kd : ℝ) := by
                    exact_mod_cast (Nat.sub_add_cancel hkr).symm
                  have h2 : (1 : ℝ) ≤ ((r - kd : ℕ) : ℝ) := by exact_mod_cast hsub1
                  nlinarith
                have hK_div : K ^ (r - kd) / ((r - kd : ℕ) : ℝ) ^ 2 ≤
                    (1 + (kd : ℝ)) ^ 2 / K * (K ^ r / (r : ℝ) ^ 2) := by
                  have h1 : K ^ (r - kd) ≤ K ^ r / K := by
                    rw [le_div_iff₀ hK_pos, ← pow_succ]; exact pow_le_pow_right₀ hK_ge1 (by omega)
                  have h2 : 1 / ((r - kd : ℕ) : ℝ) ^ 2 ≤ (1 + (kd : ℝ)) ^ 2 / (r : ℝ) ^ 2 := by
                    rw [div_le_div_iff₀ (pow_pos ht_pos 2) (pow_pos hr_pos 2), one_mul]
                    have := pow_le_pow_left₀ hr_pos.le hrt 2
                    linarith [mul_pow (1 + (kd : ℝ)) ((r - kd : ℕ) : ℝ) 2]
                  calc _ = K ^ (r - kd) * (1 / ((r - kd : ℕ) : ℝ) ^ 2) := by ring
                    _ ≤ (K ^ r / K) * ((1 + (kd : ℝ)) ^ 2 / (r : ℝ) ^ 2) :=
                        mul_le_mul h1 h2 (by positivity) (by positivity)
                    _ = _ := by ring
                have hle1 : ‖M.coeff d‖ * degSum (Ψ ^ Pd) (r - kd) ≤ W d / (ε * K) * T := by
                  have hKe : W d / K ≤ W d / (ε * K) := by
                    rw [div_le_div_iff₀ hK_pos (mul_pos hε_pos hK_pos)]
                    nlinarith [hW_nn d, mul_le_mul_of_nonneg_right hε_le1 hK_pos.le]
                  calc _ ≤ ‖M.coeff d‖ * (8 : ℝ) ^ (Pd - 1) * ε ^ Pd *
                          (K ^ (r - kd) / ((r - kd : ℕ) : ℝ) ^ 2) := by
                        rw [show ‖M.coeff d‖ * (8 : ℝ) ^ (Pd - 1) * ε ^ Pd *
                            (K ^ (r - kd) / ((r - kd : ℕ) : ℝ) ^ 2) = ‖M.coeff d‖ *
                            ((8 : ℝ) ^ (Pd - 1) * ε ^ Pd * K ^ (r - kd) /
                              ((r - kd : ℕ) : ℝ) ^ 2) by ring]
                        exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
                    _ ≤ ‖M.coeff d‖ * (8 : ℝ) ^ (Pd - 1) * ε *
                          ((1 + (kd : ℝ)) ^ 2 / K * (K ^ r / (r : ℝ) ^ 2)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hε1 (by positivity)) hK_div
                          (by positivity) (by positivity)
                    _ = W d / K * T := by dsimp only [W, T]; ring
                    _ ≤ W d / (ε * K) * T := mul_le_mul_of_nonneg_right hKe hT_nn
                have : 0 ≤ W d * ε * T := by positivity
                linarith
        · rw [mul_zero]; positivity
      have htotal : nuTilde * degSum Ψ r ≤ (C / (ε * K) + C * ε) * T := by
        rw [hnu_S]
        calc _ ≤ ∑ d ∈ M.support, (W d / (ε * K) + W d * ε) * T := Finset.sum_le_sum hterm
          _ = (C / (ε * K) + C * ε) * T := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib]
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; rfl
      exact le_of_mul_le_mul_left
        (htotal.trans (mul_le_mul_of_nonneg_right (by linarith) hT_nn)) hnu
  refine ⟨K, hK_pos, fun m hm => ?_⟩
  have hdeg_pos : 1 ≤ multiDeg m := multiDeg_pos_iff.mpr hm
  have h1 : MvPowerSeries.coeff m Ψ ≤ degSum Ψ (multiDeg m) :=
    Finset.single_le_sum (fun m' _ => hΨ_nn m') (mem_degSet.mpr rfl)
  have h1r : (1 : ℝ) ≤ (multiDeg m : ℝ) := by exact_mod_cast hdeg_pos
  have h3 : ε * K ^ multiDeg m / (multiDeg m : ℝ) ^ 2 ≤ K ^ multiDeg m :=
    (div_le_div₀ (pow_nonneg hK_pos.le _) (by nlinarith [pow_nonneg hK_pos.le (multiDeg m)])
      zero_lt_one (by nlinarith)).trans_eq (div_one _)
  exact h1.trans ((hdeg_bound (multiDeg m) hdeg_pos).trans h3)

/-! ### Part 3: The Sequences $\delta_{\bf m}$ and $\mu_{\bf m}$ -/

private lemma multiDeg_list_sum {s : ℕ} (l : List (Fin s →₀ ℕ)) :
    multiDeg l.sum = (l.map multiDeg).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih]

private lemma list_sum_flatMap {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with | nil => simp | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private def listsOfLen {α : Type*} [DecidableEq α] (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => S.biUnion fun x => (listsOfLen S k).image (x :: ·)

private lemma mem_listsOfLen {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ} {l : List α} :
    l ∈ listsOfLen S k ↔ l.length = k ∧ ∀ x ∈ l, x ∈ S := by
  induction k generalizing l with
  | zero =>
    simp only [listsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | succ k ih =>
    simp only [listsOfLen, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, l', hl', rfl⟩; rw [ih] at hl'
      exact ⟨by simp [hl'.1], fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy' <;> [exact hx; exact hl'.2 y hy']⟩
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons x l' =>
        exact ⟨x, hmem x List.mem_cons_self, l',
          ih.mpr ⟨by simpa using hlen, fun y hy => hmem y (List.mem_cons_of_mem x hy)⟩, rfl⟩

private noncomputable def decomps {s : ℕ} (m : Fin s →₀ ℕ) : Finset (List (Fin s →₀ ℕ)) :=
  let S := (Finset.Icc 1 (multiDeg m)).biUnion (degSet s)
  ((Finset.Icc 2 (multiDeg m)).biUnion (listsOfLen S)).filter fun l => l.sum = m

private lemma mem_decomps {s : ℕ} {m : Fin s →₀ ℕ} {l : List (Fin s →₀ ℕ)} :
    l ∈ decomps m ↔ 2 ≤ l.length ∧ (∀ x ∈ l, x ≠ 0) ∧ l.sum = m := by
  simp only [decomps, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, mem_listsOfLen]
  constructor
  · rintro ⟨⟨_, ⟨hk2, _⟩, rfl, hmem⟩, hsum⟩
    refine ⟨hk2, fun x hx => ?_, hsum⟩
    obtain ⟨r, ⟨hr1, _⟩, hxr⟩ := hmem x hx; rw [mem_degSet] at hxr
    exact multiDeg_pos_iff.mp (by omega)
  · rintro ⟨hlen, hnz, hsum⟩
    have hle_deg : l.length ≤ multiDeg m := by
      have h1 : ∀ t : List (Fin s →₀ ℕ), (∀ x ∈ t, x ≠ 0) → t.length ≤ (t.map multiDeg).sum := by
        intro t; induction t with
        | nil => simp
        | cons x xs ih =>
          intro ht; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := multiDeg_pos_iff.mpr (ht x List.mem_cons_self)
          have := ih fun y hy => ht y (List.mem_cons_of_mem x hy); omega
      rw [← hsum, multiDeg_list_sum]; exact h1 l hnz
    refine ⟨⟨l.length, ⟨hlen, hle_deg⟩, rfl, fun x hx =>
      ⟨multiDeg x, ⟨multiDeg_pos_iff.mpr (hnz x hx), ?_⟩, mem_degSet.mpr rfl⟩⟩, hsum⟩
    rw [← hsum, multiDeg_list_sum]; exact List.le_sum_of_mem (List.mem_map_of_mem hx)

private lemma lt_of_mem_decomps {s : ℕ} {m : Fin s →₀ ℕ} {l : List (Fin s →₀ ℕ)}
    (hl : l ∈ decomps m) {x : Fin s →₀ ℕ} (hx : x ∈ l) : x < m := by
  obtain ⟨hlen, hnz, hsum⟩ := mem_decomps.mp hl
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  have hrest_ne : l₁ ++ l₂ ≠ [] := fun hemp => by
    have h0 := congr_arg List.length hemp
    simp only [List.length_append, List.length_nil] at h0
    simp only [List.length_append, List.length_cons] at hlen; omega
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hrest_ne
  have hy_mem : y ∈ l₁ ++ x :: l₂ := by
    rcases List.mem_append.mp hy with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem x h2)
  have hy_pos : 0 < multiDeg y := multiDeg_pos_iff.mpr (hnz y hy_mem)
  have hsum_eq : m = x + (l₁ ++ l₂).sum := by
    rw [← hsum, List.sum_append, List.sum_cons, List.sum_append]; abel
  have hrest_ne0 : (l₁ ++ l₂).sum ≠ 0 := fun h0 => by
    have hdeg0 := congr_arg multiDeg h0; rw [multiDeg_list_sum, multiDeg_zero] at hdeg0
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := multiDeg) hy); omega
  refine lt_of_le_of_ne (hsum_eq ▸ le_add_right le_rfl) fun hxm => hrest_ne0 ?_
  exact add_left_cancel (show x + (l₁ ++ l₂).sum = x + 0 by rw [← hsum_eq, hxm, add_zero])

private noncomputable def unitDecomp {s : ℕ} (m : Fin s →₀ ℕ) : List (Fin s →₀ ℕ) :=
  (List.finRange s).flatMap fun i => List.replicate (m i) (Finsupp.single i 1)

private lemma unitDecomp_length {s : ℕ} (m : Fin s →₀ ℕ) :
    (unitDecomp m).length = multiDeg m := by
  rw [unitDecomp, List.length_flatMap, multiDeg_eq_sum, Fin.sum_univ_def]
  simp only [List.length_replicate]

private lemma mem_unitDecomp_deg_one {s : ℕ} {m x : Fin s →₀ ℕ} (hx : x ∈ unitDecomp m) :
    multiDeg x = 1 := by
  rw [unitDecomp, List.mem_flatMap] at hx; obtain ⟨i, _, hrep⟩ := hx
  rw [(List.mem_replicate.mp hrep).2, multiDeg_single]

private lemma unitDecomp_sum {s : ℕ} (m : Fin s →₀ ℕ) : (unitDecomp m).sum = m := by
  rw [unitDecomp, list_sum_flatMap]
  have hrep : ∀ i : Fin s, (List.replicate (m i) (Finsupp.single i 1)).sum =
      Finsupp.single i (m i) := fun i => by
    rw [List.sum_replicate, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp_rw [hrep]; rw [← Fin.sum_univ_def, Finsupp.univ_sum_single]

private lemma decomps_nonempty {s : ℕ} {m : Fin s →₀ ℕ} (hm : 2 ≤ multiDeg m) :
    (decomps m).Nonempty :=
  ⟨unitDecomp m, mem_decomps.mpr ⟨by rw [unitDecomp_length]; exact hm,
    fun x hx => multiDeg_pos_iff.mp (by rw [mem_unitDecomp_deg_one hx]; omega), unitDecomp_sum m⟩⟩

/-- The recursively defined sequence $\delta_{\bf m}$: $\delta_{\bf m} = 1$ for
$|{\bf m}| \le 1$, and $\delta_{\bf m} = \epsilon_{\bf m} \mu_{\bf m}$ for $|{\bf m}| \ge 2$. -/
noncomputable def deltaSeq {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ) :
    (Fin s →₀ ℕ) → ℝ :=
  WellFounded.fix (InvImage.wf multiDeg wellFounded_lt) fun m rec =>
    if hm : 2 ≤ multiDeg m then
      epsL L q lam α m * (decomps m).sup' (decomps_nonempty hm) fun l =>
        (l.map fun x =>
          if hx : multiDeg x < multiDeg m then sWeight q α x ^ n * rec x hx else 0).prod
    else 1

/-- The sequence $\mu_{\bf m}$: $\mu_{\bf m} = 1$ for $|{\bf m}| \le 1$,
and for $|{\bf m}| \ge 2$ the maximum of $\prod_j s_{{\bf m}^{(j)}}^n \delta_{{\bf m}^{(j)}}$
over nontrivial decompositions ${\bf m}^{(1)} + \dots + {\bf m}^{(k)} = {\bf m}$ ($k \ge 2$). -/
noncomputable def muSeq {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    (m : Fin s →₀ ℕ) : ℝ :=
  if hm : 2 ≤ multiDeg m then
    (decomps m).sup' (decomps_nonempty hm) fun l =>
      (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod
  else 1

private lemma deltaSeq_unfold {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    (m : Fin s →₀ ℕ) :
    deltaSeq L q lam α n m =
      if hm : 2 ≤ multiDeg m then
        epsL L q lam α m * (decomps m).sup' (decomps_nonempty hm) fun l =>
          (l.map fun x => if multiDeg x < multiDeg m then
            sWeight q α x ^ n * deltaSeq L q lam α n x else 0).prod
      else 1 := by
  conv_lhs => rw [deltaSeq, WellFounded.fix_eq]
  rfl

/-- For $|{\bf m}| = 1$, $\delta_{\bf m} = 1$. -/
theorem deltaSeq_deg_one {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {m : Fin s →₀ ℕ} (hm : multiDeg m = 1) : deltaSeq L q lam α n m = 1 := by
  rw [deltaSeq_unfold]; split_ifs <;> first | rfl | omega

/-- For $|{\bf m}| \ge 2$, $\delta_{\bf m} = \epsilon_{\bf m} \mu_{\bf m}$. -/
theorem deltaSeq_eq_eps_mul_mu {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {m : Fin s →₀ ℕ} (hm : 2 ≤ multiDeg m) :
    deltaSeq L q lam α n m = epsL L q lam α m * muSeq L q lam α n m := by
  rw [deltaSeq_unfold, muSeq]; split_ifs; congr 1
  refine Finset.sup'_congr (decomps_nonempty hm) rfl fun l hl => congr_arg List.prod ?_
  exact List.map_congr_left fun x hx =>
    ite_eq_left_iff.mpr fun h => (h (multiDeg_lt_of_lt (lt_of_mem_decomps hl hx))).elim

/-- Any nontrivial decomposition ${\bf m}^{(1)} + \dots + {\bf m}^{(k)} = {\bf m}$ ($k \ge 2$)
has product at most $\mu_{\bf m}$. -/
theorem prod_le_muSeq {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {m : Fin s →₀ ℕ} (hm : 2 ≤ multiDeg m) {l : List (Fin s →₀ ℕ)}
    (hlen : 2 ≤ l.length) (hnz : ∀ x ∈ l, x ≠ 0) (hsum : l.sum = m) :
    (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod ≤
      muSeq L q lam α n m := by
  rw [muSeq]; split_ifs
  exact Finset.le_sup' (f := fun l =>
      (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod)
    (mem_decomps.mpr ⟨hlen, hnz, hsum⟩)

/-- For $|{\bf m}| \ge 2$, there exists a nontrivial decomposition achieving $\mu_{\bf m}$. -/
theorem exists_decomp_muSeq {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {m : Fin s →₀ ℕ} (hm : 2 ≤ multiDeg m) :
    ∃ l : List (Fin s →₀ ℕ), 2 ≤ l.length ∧ (∀ x ∈ l, x ≠ 0) ∧ (∀ x ∈ l, x < m) ∧
      l.sum = m ∧
      muSeq L q lam α n m =
        (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod := by
  rw [muSeq]; split_ifs
  obtain ⟨l, hl, heq⟩ := Finset.exists_mem_eq_sup' (decomps_nonempty hm)
    (fun l => (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod)
  obtain ⟨hlen, hnz, hsum⟩ := mem_decomps.mp hl
  exact ⟨l, hlen, hnz, fun x hx => lt_of_mem_decomps hl hx, hsum, heq⟩

private lemma one_le_unitDecomp_prod {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (n : ℕ) (k : Fin s →₀ ℕ) :
    1 ≤ ((unitDecomp k).map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod := by
  refine List.one_le_prod fun y hy => ?_
  rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
  rw [deltaSeq_deg_one L q lam α n (mem_unitDecomp_deg_one hx), mul_one]
  exact one_le_pow₀ (one_le_sWeight q α x)

/-- For $|{\bf m}| \ge 2$, $1 \le \mu_{\bf m}$. -/
theorem one_le_muSeq {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {m : Fin s →₀ ℕ} (hm : 2 ≤ multiDeg m) : 1 ≤ muSeq L q lam α n m :=
  (one_le_unitDecomp_prod L q lam α n m).trans
    (prod_le_muSeq L q lam α n hm (by rw [unitDecomp_length]; exact hm)
      (fun x hx => multiDeg_pos_iff.mp (by rw [mem_unitDecomp_deg_one hx]; omega))
      (unitDecomp_sum m))

/-- For all ${\bf m}$, $0 \le \delta_{\bf m}$. -/
theorem deltaSeq_nonneg {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    (m : Fin s →₀ ℕ) : 0 ≤ deltaSeq L q lam α n m := by
  by_cases hm : 2 ≤ multiDeg m
  · rw [deltaSeq_eq_eps_mul_mu L q lam α n hm, epsL_def]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (zero_le_one.trans (one_le_muSeq L q lam α n hm))
  · rw [deltaSeq_unfold]; split_ifs; exact zero_le_one

/-- For all ${\bf m}$, $0 < \delta_{\bf m}$ whenever $L(q^\lambda {\bf q}^{\bf m}) \neq 0$ for
all ${\bf m} \neq 0$. -/
theorem deltaSeq_pos {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    (hL : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0)
    (m : Fin s →₀ ℕ) : 0 < deltaSeq L q lam α n m := by
  by_cases hm : 2 ≤ multiDeg m
  · rw [deltaSeq_eq_eps_mul_mu L q lam α n hm, epsL_def]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hL m (multiDeg_pos_iff.mp (by omega)))))
      (lt_of_lt_of_le zero_lt_one (one_le_muSeq L q lam α n hm))
  · rw [deltaSeq_unfold]; split_ifs; exact zero_lt_one

/-- For $0 < {\bf k} < {\bf m}$, $s_{\bf k}^n \delta_{\bf k} \le \mu_{\bf m}$. -/
theorem sWeight_pow_mul_deltaSeq_le_muSeq {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ)
    (α : Fin s → ℂ) (n : ℕ) {k m : Fin s →₀ ℕ} (hk : k ≠ 0) (hkm : k < m) :
    sWeight q α k ^ n * deltaSeq L q lam α n k ≤ muSeq L q lam α n m := by
  have hk_pos := multiDeg_pos_iff.mpr hk
  have hlt_deg := multiDeg_lt_of_lt hkm
  have hm2 : 2 ≤ multiDeg m := by omega
  have hsub_pos : 1 ≤ multiDeg (m - k) := by rw [multiDeg_sub hkm.le]; omega
  let l : List (Fin s →₀ ℕ) := k :: unitDecomp (m - k)
  have hprod_le : (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod ≤
      muSeq L q lam α n m :=
    prod_le_muSeq L q lam α n hm2
      (by simp only [l, List.length_cons, unitDecomp_length]; omega)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hk
        · exact multiDeg_pos_iff.mp (by rw [mem_unitDecomp_deg_one hx']; omega))
      (by simp only [l, List.sum_cons, unitDecomp_sum]; exact add_tsub_cancel_of_le hkm.le)
  have hnn : 0 ≤ sWeight q α k ^ n * deltaSeq L q lam α n k :=
    mul_nonneg (pow_nonneg (sWeight_pos q α k).le n) (deltaSeq_nonneg L q lam α n k)
  exact (show _ ≤ (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod by
    simp only [l, List.map_cons, List.prod_cons]
    exact le_mul_of_one_le_right hnn (one_le_unitDecomp_prod L q lam α n (m - k))).trans hprod_le

/-- Unified product bound: for $|{\bf m}| \ge 2$, ${\bf k} \le {\bf m}$, and any list of nonzero
multi-indices summing to ${\bf m} - {\bf k}$ with either ${\bf k} \neq 0$ or at least two entries,
the product $\prod_{x \in l} s_x^n \delta_x$ is at most $\mu_{\bf m}$. -/
theorem prod_le_muSeq_of_sum_le {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {k m : Fin s →₀ ℕ} (hm : 2 ≤ multiDeg m) (hkm : k ≤ m) {l : List (Fin s →₀ ℕ)}
    (hnz : ∀ x ∈ l, x ≠ 0) (hsum : l.sum = m - k) (hcond : k ≠ 0 ∨ 2 ≤ l.length) :
    (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod ≤
      muSeq L q lam α n m := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [tsub_zero] at hsum
    exact prod_le_muSeq L q lam α n hm (hcond.resolve_left (not_not.mpr rfl)) hnz hsum
  · cases l with
    | nil => simpa using one_le_muSeq L q lam α n hm
    | cons a l' =>
      let lExt := (a :: l') ++ unitDecomp k
      have hk_pos := multiDeg_pos_iff.mpr hk
      have hprod_ext : (lExt.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod ≤
          muSeq L q lam α n m :=
        prod_le_muSeq L q lam α n hm
          (by simp only [lExt, List.length_append, List.length_cons, unitDecomp_length]; omega)
          (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hnz x h1
            · exact multiDeg_pos_iff.mp (by rw [mem_unitDecomp_deg_one h2]; omega))
          (by simp only [lExt, List.sum_append, hsum, unitDecomp_sum]
              exact tsub_add_cancel_of_le hkm)
      have hnn : 0 ≤ ((a :: l').map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod :=
        List.prod_nonneg fun y hy => by
          rw [List.mem_map] at hy; obtain ⟨x, _, rfl⟩ := hy
          exact mul_nonneg (pow_nonneg (sWeight_pos q α x).le n) (deltaSeq_nonneg L q lam α n x)
      exact (show _ ≤ (lExt.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod by
        simp only [lExt, List.map_append, List.prod_append]
        exact le_mul_of_one_le_right hnn (one_le_unitDecomp_prod L q lam α n k)).trans hprod_ext

/-- Monotonicity of $\mu_{\bf m}$: if ${\bf k} \le {\bf m}$ then $\mu_{\bf k} \le \mu_{\bf m}$. -/
theorem muSeq_mono {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {k m : Fin s →₀ ℕ} (hkm : k ≤ m) : muSeq L q lam α n k ≤ muSeq L q lam α n m := by
  by_cases hm2 : 2 ≤ multiDeg m
  · by_cases hk2 : 2 ≤ multiDeg k
    · obtain ⟨l, hlen, hnz, _, hsum, heq⟩ := exists_decomp_muSeq L q lam α n hk2
      rw [heq]
      have hsub : m - (m - k) = k := by
        ext i; have := hkm i; simp only [Finsupp.tsub_apply]; omega
      exact prod_le_muSeq_of_sum_le (k := m - k) L q lam α n hm2 tsub_le_self hnz
        (by rw [hsub, hsum]) (Or.inr hlen)
    · rw [muSeq]; split_ifs; exact one_le_muSeq L q lam α n hm2
  · have := multiDeg_le_of_le hkm
    rw [muSeq, muSeq]; split_ifs <;> first | exact le_rfl | omega

/-! ### Part 4: Lemma 2 (`lemma_maj`, Majorant Coefficient Estimate) -/

/-- Majorant coefficient estimate: every coefficient $c_{\bf m}$ (${\bf m} \neq 0$) of the formal
reduced solution $\tilde{\psi}$ is bounded in modulus by $\delta_{\bf m} C_{\bf m}$, where
$C_{\bf m}$ is the corresponding coefficient of the majorant series $\Psi$. -/
theorem lemma_maj {s n : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ)
    (ψ : MvPowerSeries (Fin s) ℂ) {nuTilde : ℝ}
    (hM : IsAdmissibleReducedPoly M) (hψ : IsReducedSolution L q lam α M ψ)
    (hL : ∀ m : Fin s →₀ ℕ, m ≠ 0 → L.eval (qPow q lam * qProd q α m) ≠ 0)
    (hnu_pos : 0 < nuTilde) (hnu_le : nuTilde ≤ 1)
    (hnu_eps : ∀ m : Fin s →₀ ℕ, multiDeg m = 1 → nuTilde * epsL L q lam α m ≤ 1) :
    ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      ‖MvPowerSeries.coeff m ψ‖ ≤
        deltaSeq L q lam α n m * MvPowerSeries.coeff m (majorantSeries M nuTilde) := by
  let Ψ := majorantSeries M nuTilde
  have hΨ0 := majorantSeries_constantCoeff M nuTilde
  have hΨ_nn := majorantSeries_coeff_nonneg M hnu_pos
  have hΨ_sol := majorantSeries_isSolution M hnu_pos hM
  intro m; induction hdeg : multiDeg m using Nat.strong_induction_on generalizing m with
  | _ r ih =>
    intro hm
    have hL_pos : 0 < ‖L.eval (qPow q lam * qProd q α m)‖ := norm_pos_iff.mpr (hL m hm)
    have hEq_ψ := congr_arg (MvPowerSeries.coeff m) hψ.2
    rw [applyMvLinearOp_coeff, coeff_evalReducedRHS] at hEq_ψ
    have hEq_Ψ := congr_arg (MvPowerSeries.coeff m) hΨ_sol
    rw [MvPowerSeries.coeff_C_mul, coeff_evalMajorantRHS] at hEq_Ψ
    have hnorm_lhs : ‖L.eval (qPow q lam * qProd q α m)‖ * ‖MvPowerSeries.coeff m ψ‖ =
        ‖∑ d ∈ M.support, M.coeff d * if zPart d ≤ m then
          ∑ l ∈ Finset.finsuppAntidiag (uIndexSet (uPart d)) (m - zPart d),
            ∏ x ∈ uIndexSet (uPart d),
              qProd q α (l x) ^ x.1.val * MvPowerSeries.coeff (l x) ψ else 0‖ := by
      rw [← norm_mul, hEq_ψ]
    by_cases hm1 : multiDeg m = 1
    · have hbound1 : ‖L.eval (qPow q lam * qProd q α m)‖ * ‖MvPowerSeries.coeff m ψ‖ ≤
          nuTilde * MvPowerSeries.coeff m Ψ := by
        rw [hnorm_lhs, hEq_Ψ]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        split_ifs with hle
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          by_cases hS : uIndexSet (uPart d) = ∅
          · simp [hS]
          · have hzero : ∃ x₀ ∈ uIndexSet (uPart d), l x₀ = 0 := by
              by_contra hall; push Not at hall
              have hcl : (uIndexSet (uPart d)).card ≤ multiDeg (m - zPart d) := by
                rw [← (Finset.mem_finsuppAntidiag.mp hl).1, multiDeg_finset_sum]
                calc (uIndexSet (uPart d)).card = ∑ _x ∈ uIndexSet (uPart d), 1 := by simp
                  _ ≤ ∑ x ∈ uIndexSet (uPart d), multiDeg (l x) :=
                      Finset.sum_le_sum fun x hx => multiDeg_pos_iff.mpr (hall x hx)
              rw [uIndexSet_card, multiDeg_sub hle, hm1] at hcl
              rcases hM d hd with hz | hu
              · have := multiDeg_pos_iff.mpr hz
                have : 0 < (uIndexSet (uPart d)).card :=
                  Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
                rw [uIndexSet_card] at this; omega
              · omega
            obtain ⟨x₀, hx₀, hl0⟩ := hzero
            rw [Finset.prod_eq_zero hx₀ (by
                  rw [hl0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hψ.1, mul_zero]),
              Finset.prod_eq_zero hx₀ (by
                  rw [hl0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ0]), norm_zero]
        · rw [norm_zero]
      have hbound2 := mul_le_mul_of_nonneg_left hbound1 (inv_nonneg.mpr hL_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul] at hbound2
      rw [deltaSeq_deg_one L q lam α n hm1, one_mul]
      calc ‖MvPowerSeries.coeff m ψ‖
          ≤ (nuTilde * epsL L q lam α m) * MvPowerSeries.coeff m Ψ := by rw [epsL_def]; linarith
        _ ≤ 1 * MvPowerSeries.coeff m Ψ := mul_le_mul_of_nonneg_right (hnu_eps m hm1) (hΨ_nn m)
        _ = MvPowerSeries.coeff m Ψ := one_mul _
    · have hm2 : 2 ≤ multiDeg m := by have := multiDeg_pos_iff.mpr hm; omega
      have hbound1 : ‖L.eval (qPow q lam * qProd q α m)‖ * ‖MvPowerSeries.coeff m ψ‖ ≤
          muSeq L q lam α n m * (nuTilde * MvPowerSeries.coeff m Ψ) := by
        rw [hnorm_lhs, hEq_Ψ, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [norm_mul, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        split_ifs with hle
        · rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          by_cases hnz : ∀ x ∈ uIndexSet (uPart d), l x ≠ 0
          · rw [norm_prod]
            have hpoint : ∀ x ∈ uIndexSet (uPart d),
                ‖qProd q α (l x) ^ x.1.val * MvPowerSeries.coeff (l x) ψ‖ ≤
                  (sWeight q α (l x) ^ n * deltaSeq L q lam α n (l x)) *
                    MvPowerSeries.coeff (l x) Ψ := fun x hx => by
              have hlt := multiDeg_lt_of_mem_finsuppAntidiag (hM d hd) hle hl hnz hx
              have hih := ih (multiDeg (l x)) (hdeg ▸ hlt) (l x) rfl (hnz x hx)
              have hq_le : ‖qProd q α (l x) ^ x.1.val‖ ≤ sWeight q α (l x) ^ n := by
                rw [norm_pow]
                exact (pow_le_pow_left₀ (norm_nonneg _) (norm_qProd_le_sWeight q α (l x)) _).trans
                  (pow_le_pow_right₀ (one_le_sWeight q α (l x)) (Nat.le_of_lt_succ x.1.isLt))
              rw [norm_mul, mul_assoc]
              exact mul_le_mul hq_le hih (norm_nonneg _) (pow_nonneg (sWeight_pos q α _).le n)
            have hprod_le : ∏ x ∈ uIndexSet (uPart d),
                ‖qProd q α (l x) ^ x.1.val * MvPowerSeries.coeff (l x) ψ‖ ≤
                (∏ x ∈ uIndexSet (uPart d), sWeight q α (l x) ^ n * deltaSeq L q lam α n (l x)) *
                (∏ x ∈ uIndexSet (uPart d), MvPowerSeries.coeff (l x) Ψ) := by
              rw [← Finset.prod_mul_distrib]
              exact finset_prod_le_prod_of_nonneg _ (fun _ _ => norm_nonneg _) hpoint
            have hmu_le : ∏ x ∈ uIndexSet (uPart d),
                (sWeight q α (l x) ^ n * deltaSeq L q lam α n (l x)) ≤ muSeq L q lam α n m := by
              let lst : List (Fin s →₀ ℕ) := (uIndexSet (uPart d)).toList.map l
              rw [← finset_toList_map_prod, show ((uIndexSet (uPart d)).toList.map fun x =>
                  sWeight q α (l x) ^ n * deltaSeq L q lam α n (l x)) =
                  lst.map (fun y => sWeight q α y ^ n * deltaSeq L q lam α n y) by
                simp [lst, List.map_map, Function.comp_def]]
              refine prod_le_muSeq_of_sum_le L q lam α n hm2 hle
                (fun y hy => by
                  rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy
                  exact hnz x (Finset.mem_toList.mp hx))
                (by rw [finset_toList_map_sum]; exact (Finset.mem_finsuppAntidiag.mp hl).1)
                (by rcases hM d hd with hz | hu
                    · exact Or.inl hz
                    · right; rw [List.length_map, Finset.length_toList, uIndexSet_card]; exact hu)
            exact hprod_le.trans (mul_le_mul_of_nonneg_right hmu_le
              (Finset.prod_nonneg fun x _ => hΨ_nn (l x)))
          · push Not at hnz; obtain ⟨x₀, hx₀, hl0⟩ := hnz
            rw [Finset.prod_eq_zero hx₀ (by
                  rw [hl0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hψ.1, mul_zero]),
              Finset.prod_eq_zero hx₀ (by
                  rw [hl0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΨ0]),
              norm_zero, mul_zero]
        · rw [norm_zero, mul_zero]
      have hbound2 : ‖L.eval (qPow q lam * qProd q α m)‖ * ‖MvPowerSeries.coeff m ψ‖ ≤
          muSeq L q lam α n m * MvPowerSeries.coeff m Ψ :=
        hbound1.trans (mul_le_mul_of_nonneg_left (by nlinarith [hΨ_nn m])
          (zero_le_one.trans (one_le_muSeq L q lam α n hm2)))
      have hbound3 := mul_le_mul_of_nonneg_left hbound2 (inv_nonneg.mpr hL_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul] at hbound3
      rw [deltaSeq_eq_eps_mul_mu L q lam α n hm2, epsL_def, mul_assoc]
      exact hbound3

end

end Papers.arxiv_2209_09365

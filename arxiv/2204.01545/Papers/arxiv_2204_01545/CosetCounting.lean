module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Vincenzo Pallozzi
   Lavorante, "A General Construction of Permutation Polynomials of $\Bbb F_{q^2}$",
   arXiv:2204.01545, https://arxiv.org/abs/2204.01545. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01545.Construction

/-!
# Coset Class Bijection and Enumeration (Section 2, Equations (2.14)–(2.16) and Lemma 2.5)

This module continues the formalization of Section 2 of Hou and Pallozzi Lavorante, *A General
Construction of Permutation Polynomials of $\mathbb{F}_{q^2}$*, under standard Lean axioms:

1. **Coset-class invariance bijection (`cosetPolyClassEquivZero`, `natCard_cosetPolyClass_eq`,
   Equation (2.14))**: constructing the explicit bijection $L(X) \mapsto a L(b X)$ from
   $\mathcal{L}_k(t, \tau; \lambda)$ onto $\mathcal{L}_0(t, \tau; 1)$ for $b \in A_k$ and
   $a \in E^\times$ solving $a^{1 - q} = \lambda b^{-(t - \tau)}$, proving that
   $|\mathcal{L}_k(t, \tau; \lambda)| = l(t, \tau)$ is independent of $k$ and $\lambda$.
2. **Algorithm 2.4 parameter count (`algCosetChoiceCount`, `algShiftChoiceCount`,
   `algValidTauSet`, `algTotalChoiceCount`, `algTotalChoiceCount_eq`, Equations (2.15)–(2.16))**:
   exact enumeration $d! ((q + 1) / d)^d (\sum_{t, \tau} m(t, \tau) l(t, \tau))^d$ of valid
   Algorithm 2.4 parameter tuples.
3. **Closed formula for $l(t, 0)$ (`natCard_cosetPolyClass_zero_eq`, Lemma 2.5)**: exact
   inclusion-exclusion formula in $\mathbb{Z}$ for $l(t, 0) = |\mathcal{L}_k(t, 0; \lambda)|$
   when $0 \le t < (q + 1) / d$.
-/

@[expose] public section

namespace Papers.arxiv_2204_01545

open Finset Polynomial FiniteField

/-! ### 1. Coset Class Bijection (Equation (2.14)) -/

section CosetBijection

/-- The Frobenius map $a \mapsto a^q$ on a finite field $E$ with $|E| = q^2$ is a quadratic
involution. -/
theorem isQuadraticInvolution_of_apply_eq_pow' {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) :
    IsQuadraticInvolution σ where
  involutive a := by
    let _ : Fintype E := Fintype.ofFinite E
    rw [hσ, hσ, ← pow_mul, ← sq, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  ne_id heq := by
    classical
    let _ : Fintype E := Fintype.ofFinite E
    have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
    let g : E[X] := X ^ q - X
    have hg0 : g ≠ 0 := X_pow_sub_X_ne_zero (by omega)
    have hgdeg : g.natDegree = q := natDegree_X_pow_sub_X (by omega)
    have hcard_le : Fintype.card E ≤ g.natDegree := by
      have hsub : (Finset.univ : Finset E) ⊆ g.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def]
        have hx := DFunLike.congr_fun heq x
        rw [hσ, RingHom.id_apply] at hx
        simp [g, hx]
      calc
        Fintype.card E = (Finset.univ : Finset E).card := rfl
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ g.roots.card := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := card_roots' g
    rw [hgdeg, ← Nat.card_eq_fintype_card, hq] at hcard_le
    nlinarith

/-- Hilbert's Theorem 90 for the quadratic Frobenius involution: every $\mu \in E$ with
$\mu^{q + 1} = 1$ has the form $\sigma(a) a^{-1}$ for some $a \in E^\times$. -/
theorem exists_unit_map_mul_inv_eq {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {μ : E} (hμ : μ ^ (q + 1) = 1) :
    ∃ a : E, a ≠ 0 ∧ σ a * a⁻¹ = μ := by
  have hσ_qi : IsQuadraticInvolution σ := isQuadraticInvolution_of_apply_eq_pow' hq hσ
  have hσ_invol : Function.Involutive σ := hσ_qi.involutive
  have hcard_fix : Nat.card (σ.eqLocusField (RingHom.id E)) = q := by
    have hsq : Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 = q ^ 2 :=
      (IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)).symm.trans hq
    exact Nat.pow_left_inj (by decide) |>.mp hsq
  have hnorm : σ.relNorm hσ_invol μ = 1 := by
    ext
    rw [RingHom.coe_relNorm_apply, OneMemClass.coe_one, hσ, mul_comm, ← pow_succ]
    exact hμ
  obtain ⟨u, hu⟩ := (IsQuadraticInvolution.relNorm_eq_one_iff (σ := σ) μ).mp hnorm
  rw [hcard_fix] at hu
  refine ⟨(u : E), u.ne_zero, ?_⟩
  rw [hσ, show q = q - 1 + 1 by have := two_le_of_natCard_eq_sq hq; omega, pow_succ, hu,
    mul_assoc, mul_inv_cancel₀ u.ne_zero, mul_one]

private lemma coeff_finset_sum {E ι : Type*} [Semiring E] (s : Finset ι) (f : ι → E[X]) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ih => simp [Finset.sum_insert ha]

private lemma coeff_C_mul_comp_C_mul_X {E : Type*} [Field E] (a b : E) (P : E[X]) (i : ℕ) :
    (C a * P.comp (C b * X)).coeff i = a * b ^ i * P.coeff i := by
  have hcomp : P.comp (C b * X) =
      ∑ j ∈ range (P.natDegree + 1), monomial j (P.coeff j * b ^ j) := by
    conv_lhs => rw [P.as_sum_range]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
  rw [coeff_C_mul, hcomp, coeff_finset_sum]
  simp_rw [coeff_monomial, Finsupp.single_apply]
  by_cases hi : i < P.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp [mul_comm, mul_assoc]
    · intro j _ hji
      exact ite_eq_right hji
    · intro hmem
      exact (hmem (mem_range.mpr hi)).elim
  · rw [Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (by rw [mem_range] at hj; omega)),
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]

private lemma natDegree_C_mul_comp_C_mul_X {E : Type*} [Field E] {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (P : E[X]) :
    (C a * P.comp (C b * X)).natDegree = P.natDegree := by
  by_cases hP : P = 0
  · simp [hP]
  · refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_C_mul_comp_C_mul_X, coeff_eq_zero_of_natDegree_lt hj, mul_zero]
    · rw [coeff_C_mul_comp_C_mul_X]
      exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hb)) (leadingCoeff_ne_zero.mpr hP)

private lemma mapReverse_C_mul_comp_C_mul_X {E : Type*} [Field E] {σ : E →+* E}
    {a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hb_norm : b * σ b = 1)
    {P : E[X]} (hP_rev : P.mapReverse σ = C c * P) :
    (C a * P.comp (C b * X)).mapReverse σ =
      C (σ a * a⁻¹ * b ^ (-(P.natDegree : ℤ)) * c) * (C a * P.comp (C b * X)) := by
  have hσb : σ b = b⁻¹ := eq_inv_of_mul_eq_one_right hb_norm
  have hdeg : (C a * P.comp (C b * X)).natDegree = P.natDegree :=
    natDegree_C_mul_comp_C_mul_X ha hb P
  ext i
  rw [coeff_mapReverse, hdeg]
  by_cases hi : i ≤ P.natDegree
  · rw [ite_eq_left hi, coeff_C_mul_comp_C_mul_X, coeff_C_mul, coeff_C_mul_comp_C_mul_X,
      map_mul, map_mul, map_pow, hσb]
    have hPi := congrArg (fun p : E[X] ↦ p.coeff i) hP_rev
    rw [coeff_mapReverse, ite_eq_left hi, coeff_C_mul] at hPi
    rw [hPi]
    have hinv_pow : (b⁻¹) ^ (P.natDegree - i) = b ^ (-(P.natDegree : ℤ)) * b ^ i := by
      rw [inv_pow, ← zpow_natCast b (P.natDegree - i), ← zpow_neg, ← zpow_natCast b i,
        ← zpow_add₀ hb]
      congr 1
      omega
    rw [hinv_pow]
    calc
      σ a * (b ^ (-(P.natDegree : ℤ)) * b ^ i) * (c * P.coeff i)
        = (σ a * b ^ (-(P.natDegree : ℤ)) * c * (b ^ i * P.coeff i)) * (a⁻¹ * a) := by
            rw [inv_mul_cancel₀ ha, mul_one]; ring
      _ = σ a * a⁻¹ * b ^ (-(P.natDegree : ℤ)) * c * (a * b ^ i * P.coeff i) := by ring
  · rw [ite_eq_right hi, coeff_C_mul, coeff_C_mul_comp_C_mul_X,
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]

/-- Rescaling $L(X) \mapsto a L(b X)$ with $b \in A_{k_1 - k_2}$ and
$\sigma(a) a^{-1} = \lambda_1^{-1} \lambda_2 b^{t - \tau}$ maps
$\mathcal{L}_{k_1}(t, \tau; \lambda_1)$ into $\mathcal{L}_{k_2}(t, \tau; \lambda_2)$. -/
theorem scale_comp_mem_cosetPolyClass {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    {k₁ k₂ : ZMod d} {t τ : ℕ} {lam₁ lam₂ a b : E}
    (ha : a ≠ 0) (hb : b ∈ cosetOfUnity (q + 1) d ε (k₁ - k₂))
    (ha_rel : σ a * a⁻¹ = lam₁⁻¹ * lam₂ * b ^ ((t : ℤ) - (τ : ℤ)))
    {L : E[X]} (hL : L ∈ cosetPolyClass q d ε σ k₁ t τ lam₁) :
    C a * L.comp (C b * X) ∈ cosetPolyClass q d ε σ k₂ t τ lam₂ := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hb_ne : b ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hb.1)
  have hb_norm : b * σ b = 1 := by rw [hσ, mul_comm, ← pow_succ]; exact hb.1
  have hb_cast : b ∈ cosetOfUnity (q + 1) d ε (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ZMod d) := by
    convert hb using 2
    push_cast
    simp
  have hb_div : b ^ ((q + 1) / d) = ε ^ k₁.val * (ε ^ k₂.val)⁻¹ := by
    have h := (mem_cosetOfUnity_intCast hε ((k₁.val : ℤ) - (k₂.val : ℤ))).mp hb_cast
    rw [h.2, zpow_sub₀ (hε.ne_zero hd_pos.ne'), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rcases hL with ⟨hτ_lt, hτ_range, hL_body⟩
  refine ⟨hτ_lt, hτ_range, ?_⟩
  by_cases hτ0 : τ = 0
  · subst hτ0
    rw [ite_eq_left rfl] at hL_body ⊢
    rcases hL_body with ⟨hL_ne, hL_deg, hL_rev, hL_cop⟩
    have hL'_ne : C a * L.comp (C b * X) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : E[X] ↦ p.coeff L.natDegree) h0
      rw [coeff_C_mul_comp_C_mul_X, coeff_zero] at hc
      exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hb_ne)) (leadingCoeff_ne_zero.mpr hL_ne) hc
    have hL'_deg : (C a * L.comp (C b * X)).natDegree = t := by
      rw [natDegree_C_mul_comp_C_mul_X ha hb_ne L, hL_deg]
    have hL'_rev : (C a * L.comp (C b * X)).mapReverse σ =
        C lam₂ * (C a * L.comp (C b * X)) := by
      rw [mapReverse_C_mul_comp_C_mul_X ha hb_ne hb_norm hL_rev, hL_deg]
      have hlam₁_ne : lam₁ ≠ 0 := by
        intro h0
        rw [h0, C_0, zero_mul] at hL_rev
        have hd_rev := congrArg (fun p : E[X] ↦ p.coeff 0) hL_rev
        rw [coeff_mapReverse, ite_eq_left (Nat.zero_le _), Nat.sub_zero, coeff_zero] at hd_rev
        exact leadingCoeff_ne_zero.mpr hL_ne (map_eq_zero_iff σ σ.injective |>.mp hd_rev)
      have hc_eq : σ a * a⁻¹ * b ^ (-(t : ℤ)) * lam₁ = lam₂ := by
        rw [ha_rel]
        calc
          lam₁⁻¹ * lam₂ * b ^ (t : ℤ) * b ^ (-(t : ℤ)) * lam₁
            = (lam₁⁻¹ * lam₁) * (b ^ (t : ℤ) * b ^ (-(t : ℤ))) * lam₂ := by ring
          _ = lam₂ := by
              rw [inv_mul_cancel₀ hlam₁_ne, ← zpow_add₀ hb_ne, add_neg_cancel, zpow_zero,
                one_mul, one_mul]
      rw [hc_eq]
    have hL'_cop : IsCoprime (C a * L.comp (C b * X)) (X ^ ((q + 1) / d) - C (ε ^ k₂.val)) := by
      rw [isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε k₂]
      intro y hy
      have hby_mem : b * y ∈ cosetOfUnity (q + 1) d ε k₁ := by
        refine ⟨by rw [mul_pow, hb.1, hy.1, mul_one], ?_⟩
        rw [mul_pow, hb_div, hy.2, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ (hε.ne_zero hd_pos.ne')), mul_one]
      have hL_by :=
        (isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε k₁).mp hL_cop (b * y) hby_mem
      simp only [eval_mul, eval_C, eval_comp, eval_X]
      exact mul_ne_zero ha hL_by
    exact ⟨hL'_ne, hL'_deg, hL'_rev, hL'_cop⟩
  · rw [ite_eq_right hτ0] at hL_body ⊢
    rcases hL_body with ⟨hL_cop, P, Q, hP0, hQ0, hL_decomp, hPdeg, hPrev, hQdeg, hQrev⟩
    have hτ_bounds : (q + 1) / d - t ≤ τ ∧ τ ≤ t := hτ_range.resolve_left hτ0
    have hlam₁_ne : lam₁ ≠ 0 := by
      intro h0
      rw [h0, C_0, zero_mul] at hPrev
      have hd_rev := congrArg (fun p : E[X] ↦ p.coeff 0) hPrev
      rw [coeff_mapReverse, ite_eq_left (Nat.zero_le _), Nat.sub_zero, coeff_zero] at hd_rev
      exact leadingCoeff_ne_zero.mpr hP0 (map_eq_zero_iff σ σ.injective |>.mp hd_rev)
    let P' : E[X] := C a * P.comp (C b * X)
    let aQ : E := a * b ^ ((q + 1) / d - τ)
    have haQ : aQ ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hb_ne)
    let Q' : E[X] := C aQ * Q.comp (C b * X)
    have hP'0 : P' ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : E[X] ↦ p.coeff P.natDegree) h0
      rw [coeff_C_mul_comp_C_mul_X, coeff_zero] at hc
      exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hb_ne)) (leadingCoeff_ne_zero.mpr hP0) hc
    have hQ'0 : Q' ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : E[X] ↦ p.coeff Q.natDegree) h0
      rw [coeff_C_mul_comp_C_mul_X, coeff_zero] at hc
      exact mul_ne_zero (mul_ne_zero haQ (pow_ne_zero _ hb_ne)) (leadingCoeff_ne_zero.mpr hQ0) hc
    have hL'_decomp : C a * L.comp (C b * X) = P' + X ^ ((q + 1) / d - τ) * Q' := by
      dsimp only [P', Q', aQ]
      rw [hL_decomp, add_comp, mul_comp, pow_comp, X_comp, mul_pow, ← C_pow, C_mul]
      ring
    have hP'_deg : P'.natDegree = t - τ := by
      rw [natDegree_C_mul_comp_C_mul_X ha hb_ne P, hPdeg]
    have hQ'_deg : Q'.natDegree = τ + t - (q + 1) / d := by
      rw [natDegree_C_mul_comp_C_mul_X haQ hb_ne Q, hQdeg]
    have hP'_rev : P'.mapReverse σ = C lam₂ * P' := by
      dsimp only [P']
      rw [mapReverse_C_mul_comp_C_mul_X ha hb_ne hb_norm hPrev, hPdeg, ha_rel]
      congr 2
      have hexp : ((t - τ : ℕ) : ℤ) = (t : ℤ) - (τ : ℤ) := Nat.cast_sub hτ_bounds.2
      rw [hexp]
      calc
        lam₁⁻¹ * lam₂ * b ^ ((t : ℤ) - (τ : ℤ)) * b ^ (-((t : ℤ) - (τ : ℤ))) * lam₁
          = (lam₁⁻¹ * lam₁) * (b ^ ((t : ℤ) - (τ : ℤ)) * b ^ (-((t : ℤ) - (τ : ℤ)))) * lam₂ := by
              ring
        _ = lam₂ := by
            rw [inv_mul_cancel₀ hlam₁_ne, ← zpow_add₀ hb_ne, add_neg_cancel, zpow_zero,
              one_mul, one_mul]
    have hQ'_rev : Q'.mapReverse σ = C (lam₂ * ε ^ k₂.val) * Q' := by
      have hσb : σ b = b⁻¹ := eq_inv_of_mul_eq_one_right hb_norm
      have haQ_rel : σ aQ * aQ⁻¹ =
          lam₁⁻¹ * lam₂ * b ^ ((t : ℤ) - (τ : ℤ) - 2 * (((q + 1) / d - τ : ℕ) : ℤ)) := by
        calc
          σ aQ * aQ⁻¹
            = (σ a * (b⁻¹) ^ ((q + 1) / d - τ)) * (a⁻¹ * (b ^ ((q + 1) / d - τ))⁻¹) := by
                dsimp only [aQ]
                rw [map_mul, map_pow, hσb, mul_inv]
          _ = (σ a * a⁻¹) * ((b⁻¹) ^ ((q + 1) / d - τ) * (b ^ ((q + 1) / d - τ))⁻¹) := by ring
          _ = lam₁⁻¹ * lam₂ * b ^ ((t : ℤ) - (τ : ℤ) - 2 * (((q + 1) / d - τ : ℕ) : ℤ)) := by
                rw [ha_rel, inv_pow, ← zpow_natCast b, ← zpow_neg,
                  mul_assoc (lam₁⁻¹ * lam₂), ← zpow_add₀ hb_ne, ← zpow_add₀ hb_ne]
                congr 2
                ring
      dsimp only [Q']
      rw [mapReverse_C_mul_comp_C_mul_X haQ hb_ne hb_norm hQrev, hQdeg, haQ_rel]
      congr 2
      have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
      have hexp1 : ((τ + t - (q + 1) / d : ℕ) : ℤ) =
          (τ : ℤ) + (t : ℤ) - (((q + 1) / d : ℕ) : ℤ) := by omega
      have hexp2 : (((q + 1) / d - τ : ℕ) : ℤ) = (((q + 1) / d : ℕ) : ℤ) - (τ : ℤ) :=
        Nat.cast_sub (by omega)
      have hb_pow_div : b ^ (((q + 1) / d : ℕ) : ℤ) = ε ^ k₁.val * (ε ^ k₂.val)⁻¹ := by
        rw [zpow_natCast, hb_div]
      rw [hexp1, hexp2, mul_assoc (lam₁⁻¹ * lam₂), ← zpow_add₀ hb_ne]
      have hpow_comb :
          b ^ ((t : ℤ) - (τ : ℤ) - 2 * ((((q + 1) / d : ℕ) : ℤ) - (τ : ℤ)) +
            -((τ : ℤ) + (t : ℤ) - (((q + 1) / d : ℕ) : ℤ))) =
            (b ^ (((q + 1) / d : ℕ) : ℤ))⁻¹ := by
        rw [← zpow_neg]
        congr 1
        ring
      rw [hpow_comb, hb_pow_div, mul_inv, inv_inv]
      calc
        lam₁⁻¹ * lam₂ * ((ε ^ k₁.val)⁻¹ * ε ^ k₂.val) * (lam₁ * ε ^ k₁.val)
          = (lam₁⁻¹ * lam₁) * ((ε ^ k₁.val)⁻¹ * ε ^ k₁.val) * (lam₂ * ε ^ k₂.val) := by ring
        _ = lam₂ * ε ^ k₂.val := by
            rw [inv_mul_cancel₀ hlam₁_ne, inv_mul_cancel₀ (pow_ne_zero _ hε_ne), one_mul, one_mul]
    have hL'_cop : IsCoprime (C a * L.comp (C b * X)) (X ^ ((q + 1) / d) - C (ε ^ k₂.val)) := by
      rw [isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε k₂]
      intro y hy
      have hby_mem : b * y ∈ cosetOfUnity (q + 1) d ε k₁ := by
        refine ⟨by rw [mul_pow, hb.1, hy.1, mul_one], ?_⟩
        rw [mul_pow, hb_div, hy.2, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ (hε.ne_zero hd_pos.ne')), mul_one]
      have hL_by :=
        (isCoprime_X_pow_sub_C_iff_forall_mem_cosetOfUnity hdvd hd hε k₁).mp hL_cop (b * y) hby_mem
      simp only [eval_mul, eval_C, eval_comp, eval_X]
      exact mul_ne_zero ha hL_by
    exact ⟨hL'_cop, P', Q', hP'0, hQ'0, hL'_decomp, hP'_deg, hP'_rev, hQ'_deg, hQ'_rev⟩

/-- **Equation (2.14)**: for $k \in \mathbb{Z} / d\mathbb{Z}$ and $\lambda \in \mu_{q + 1}(E)$,
scaling and variable rescaling $L(X) \mapsto a L(b X)$ gives an explicit bijection
$\mathcal{L}_k(t, \tau; \lambda) \simeq \mathcal{L}_0(t, \tau; 1)$. -/
noncomputable def cosetPolyClassEquivZero
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    (k : ZMod d) (t τ : ℕ) {lam : E} (hlam : lam ^ (q + 1) = 1) :
    cosetPolyClass q d ε σ k t τ lam ≃ cosetPolyClass q d ε σ 0 t τ 1 := by
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hm_pos : 0 < (q + 1) / d :=
    Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hmd; omega
  have hb_ex : ∃ b : E, b ∈ cosetOfUnity (q + 1) d ε k := by
    have hpos : 0 < Nat.card (cosetOfUnity (q + 1) d ε k) := by
      rw [natCard_cosetOfUnity hdvd hd hε k]
      exact hm_pos
    obtain ⟨⟨b, hb⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨b, hb⟩
  let b : E := Classical.choose hb_ex
  have hb : b ∈ cosetOfUnity (q + 1) d ε k := Classical.choose_spec hb_ex
  have hb_ne : b ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hb.1)
  have hlam_ne : lam ≠ 0 := fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hlam)
  let μ : E := lam⁻¹ * b ^ ((t : ℤ) - (τ : ℤ))
  have hμ_pow : μ ^ (q + 1) = 1 := by
    dsimp only [μ]
    rw [mul_pow, inv_pow, hlam, inv_one, one_mul, ← zpow_natCast (b ^ _) (q + 1), ← zpow_mul,
      mul_comm ((t : ℤ) - (τ : ℤ)), zpow_mul, zpow_natCast, hb.1, one_zpow]
  have ha_ex : ∃ a : E, a ≠ 0 ∧ σ a * a⁻¹ = μ := exists_unit_map_mul_inv_eq hq hσ hμ_pow
  let a : E := Classical.choose ha_ex
  have ha_spec := Classical.choose_spec ha_ex
  have ha : a ≠ 0 := ha_spec.1
  have ha_rel : σ a * a⁻¹ = lam⁻¹ * 1 * b ^ ((t : ℤ) - (τ : ℤ)) := by
    rw [ha_spec.2]
    dsimp only [μ]
    ring
  have hb_sub0 : b ∈ cosetOfUnity (q + 1) d ε (k - 0) := by simpa using hb
  have hneg_k : -k = ((-(k.val : ℤ) : ℤ) : ZMod d) := by
    simp
  have hbinv_mem : b⁻¹ ∈ cosetOfUnity (q + 1) d ε (0 - k) := by
    rw [zero_sub, hneg_k, mem_cosetOfUnity_intCast hε (-(k.val : ℤ))]
    refine ⟨by rw [inv_pow, hb.1, inv_one], ?_⟩
    rw [inv_pow, hb.2, ← zpow_natCast ε k.val, zpow_neg]
  have hainv_rel : σ a⁻¹ * (a⁻¹)⁻¹ = (1 : E)⁻¹ * lam * (b⁻¹) ^ ((t : ℤ) - (τ : ℤ)) := by
    have hinv_eq : (σ a)⁻¹ * a = (σ a * a⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
    rw [map_inv₀, inv_inv, inv_one, one_mul, inv_zpow, ← zpow_neg, hinv_eq, ha_spec.2]
    dsimp only [μ]
    rw [mul_inv, inv_inv, ← zpow_neg]
  exact
    { toFun := fun ⟨L, hL⟩ ↦
        ⟨C a * L.comp (C b * X),
          scale_comp_mem_cosetPolyClass hq hd hε hσ ha hb_sub0 ha_rel hL⟩
      invFun := fun ⟨M, hM⟩ ↦
        ⟨C a⁻¹ * M.comp (C b⁻¹ * X),
          scale_comp_mem_cosetPolyClass hq hd hε hσ (inv_ne_zero ha) hbinv_mem hainv_rel hM⟩
      left_inv := fun ⟨L, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [mul_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp,
          ← mul_assoc (C b), ← C_mul, mul_inv_cancel₀ hb_ne, C_1, one_mul, comp_X,
          ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
      right_inv := fun ⟨M, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [mul_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp,
          ← mul_assoc (C b⁻¹), ← C_mul, inv_mul_cancel₀ hb_ne, C_1, one_mul, comp_X,
          ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul] }

/-- Invariance of $|\mathcal{L}_k(t, \tau; \lambda)| = |\mathcal{L}_0(t, \tau; 1)|$ for all
$k \in \mathbb{Z} / d\mathbb{Z}$ and $\lambda \in \mu_{q + 1}(E)$. -/
theorem natCard_cosetPolyClass_eq
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    (k : ZMod d) (t τ : ℕ) {lam : E} (hlam : lam ^ (q + 1) = 1) :
    Nat.card (cosetPolyClass q d ε σ k t τ lam) =
      Nat.card (cosetPolyClass q d ε σ 0 t τ 1) :=
  Nat.card_congr (cosetPolyClassEquivZero hq hd hε hσ k t τ hlam)

end CosetBijection

/-! ### 2. Algorithm 2.4 Parameter Enumeration (Equations (2.15)–(2.16)) -/

section AlgorithmEnumeration

/-- The coset polynomial count $l(t, \tau) = |\mathcal{L}_0(t, \tau; 1)|$. -/
noncomputable def algCosetChoiceCount {E : Type*} [Field E] (q d : ℕ) (ε : E)
    (σ : E →+* E) (t τ : ℕ) : ℕ :=
  Nat.card (cosetPolyClass q d ε σ 0 t τ 1)

/-- Definitional unfolding of `algCosetChoiceCount`. -/
theorem algCosetChoiceCount_def {E : Type*} [Field E] (q d : ℕ) (ε : E)
    (σ : E →+* E) (t τ : ℕ) :
    algCosetChoiceCount q d ε σ t τ = Nat.card (cosetPolyClass q d ε σ 0 t τ 1) :=
  rfl

/-- The shift count $m(t, \tau) = |\{0 \le s < (q + 1) / d - t :
\gcd(r - 2 s - t + \tau, (q + 1) / d) = 1\}|$ (Equation (2.16)). -/
def algShiftChoiceCount (q d r t τ : ℕ) : ℕ :=
  ((Finset.range ((q + 1) / d - t)).filter fun s : ℕ ↦
    Int.gcd ((r : ℤ) - 2 * (s : ℤ) - (t : ℤ) + (τ : ℤ)) ((q + 1) / d) = 1).card

/-- Definitional unfolding of `algShiftChoiceCount`. -/
theorem algShiftChoiceCount_def (q d r t τ : ℕ) :
    algShiftChoiceCount q d r t τ =
      ((Finset.range ((q + 1) / d - t)).filter fun s : ℕ ↦
        Int.gcd ((r : ℤ) - 2 * (s : ℤ) - (t : ℤ) + (τ : ℤ)) ((q + 1) / d) = 1).card :=
  rfl

/-- The finite set $\{0\} \cup [(q + 1) / d - t, t]$ of admissible $\tau$ values for a given
degree $t$. -/
def algValidTauSet (q d t : ℕ) : Finset ℕ :=
  insert 0 (Finset.Icc ((q + 1) / d - t) t)

/-- Membership characterization for `algValidTauSet`. -/
@[simp, grind =]
theorem mem_algValidTauSet_iff {q d t τ : ℕ} :
    τ ∈ algValidTauSet q d t ↔ τ = 0 ∨ ((q + 1) / d - t ≤ τ ∧ τ ≤ t) := by
  simp [algValidTauSet]

/-- The total number of valid parameter choices in Algorithm 2.4 (Equation (2.15)):
$$d! \Bigl(\frac{q + 1}{d}\Bigr)^d \Bigl(\sum_{0 \le t < (q + 1) / d}
\sum_{\tau \in \{0\} \cup [(q + 1) / d - t, t]} m(t, \tau) l(t, \tau)\Bigr)^d.$$ -/
noncomputable def algTotalChoiceCount {E : Type*} [Field E] (q d r : ℕ) (ε : E)
    (σ : E →+* E) : ℕ :=
  Nat.factorial d * ((q + 1) / d) ^ d *
    (∑ t ∈ Finset.range ((q + 1) / d),
      ∑ τ ∈ algValidTauSet q d t,
        algShiftChoiceCount q d r t τ * algCosetChoiceCount q d ε σ t τ) ^ d

/-- Definitional unfolding of `algTotalChoiceCount`. -/
theorem algTotalChoiceCount_def {E : Type*} [Field E] (q d r : ℕ) (ε : E)
    (σ : E →+* E) :
    algTotalChoiceCount q d r ε σ =
      Nat.factorial d * ((q + 1) / d) ^ d *
        (∑ t ∈ Finset.range ((q + 1) / d),
          ∑ τ ∈ algValidTauSet q d t,
            algShiftChoiceCount q d r t τ * algCosetChoiceCount q d ε σ t τ) ^ d :=
  rfl

private lemma finite_cosetPolyClass_zero {E : Type*} [Field E] [Finite E]
    (q d : ℕ) (ε : E) (σ : E →+* E) (t τ : ℕ) :
    Finite (cosetPolyClass q d ε σ 0 t τ 1) := by
  have hdeg_le (L : cosetPolyClass q d ε σ 0 t τ 1) : L.1.natDegree ≤ t := by
    rcases L.2 with ⟨_, hrange, hbody⟩
    by_cases hτ0 : τ = 0
    · subst hτ0
      rw [ite_eq_left rfl] at hbody
      exact hbody.2.1.le
    · rw [ite_eq_right hτ0] at hbody
      rcases hbody with ⟨_, P, Q, _, _, hL_eq, hPdeg, _, hQdeg, _⟩
      have hbounds : (q + 1) / d - t ≤ τ ∧ τ ≤ t := hrange.resolve_left hτ0
      rw [hL_eq]
      refine le_trans (natDegree_add_le _ _) (max_le (by omega) ?_)
      refine le_trans (natDegree_mul_le) ?_
      rw [natDegree_X_pow, hQdeg]
      omega
  let emb : cosetPolyClass q d ε σ 0 t τ 1 ↪ (Fin (t + 1) → E) :=
    ⟨fun L i ↦ L.1.coeff i.1, fun L₁ L₂ h ↦ by
      apply Subtype.ext
      ext n
      by_cases hn : n ≤ t
      · exact congrFun h ⟨n, Nat.lt_succ_of_le hn⟩
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_le L₁) (by omega)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_le L₂) (by omega))]⟩
  exact Finite.of_injective emb emb.injective

/-- **Equation (2.15)**: the cardinality of the set of all valid Algorithm 2.4 parameter tuples
$(s_k, t_k, \tau_k, \pi, \lambda_k, L_k)_{k \in \mathbb{Z} / d\mathbb{Z}}$ equals
`algTotalChoiceCount q d r ε σ`. -/
theorem algTotalChoiceCount_eq
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) (r : ℕ) :
    Nat.card
      (Σ (params :
          (ZMod d → {x : ℕ × ℕ × ℕ //
            x.1 + x.2.1 < (q + 1) / d ∧
            (x.2.2 = 0 ∨ ((q + 1) / d - x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ x.2.1)) ∧
            Int.gcd ((r : ℤ) - 2 * (x.1 : ℤ) - (x.2.1 : ℤ) + (x.2.2 : ℤ))
              ((q + 1) / d) = 1}) ×
          Equiv.Perm (ZMod d)),
        ∀ k : ZMod d,
          Σ (lam : cosetOfUnity (q + 1) d ε (params.2 k)),
            cosetPolyClass q d ε σ k (params.1 k).1.2.1 (params.1 k).1.2.2 lam.1) =
      algTotalChoiceCount q d r ε σ := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have : NeZero d := ⟨hd_pos.ne'⟩
  let Omega := Finset.univ.filter
    fun x : Fin ((q + 1) / d) × Fin ((q + 1) / d) × Fin ((q + 1) / d) ↦
      x.1.1 + x.2.1.1 < (q + 1) / d ∧
        (x.2.2.1 = 0 ∨ ((q + 1) / d - x.2.1.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.1.1)) ∧
        Int.gcd ((r : ℤ) - 2 * (x.1.1 : ℤ) - (x.2.1.1 : ℤ) + (x.2.2.1 : ℤ)) ((q + 1) / d) = 1
  let OmegaType := {x : ℕ × ℕ × ℕ //
    x.1 + x.2.1 < (q + 1) / d ∧
    (x.2.2 = 0 ∨ ((q + 1) / d - x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ x.2.1)) ∧
    Int.gcd ((r : ℤ) - 2 * (x.1 : ℤ) - (x.2.1 : ℤ) + (x.2.2 : ℤ)) ((q + 1) / d) = 1}
  let homega_equiv : OmegaType ≃ Omega :=
    { toFun := fun x ↦
        ⟨⟨⟨x.1.1, by have := x.2.1; omega⟩, ⟨x.1.2.1, by have := x.2.1; omega⟩,
          ⟨x.1.2.2, by
            have h1 := x.2.1
            rcases x.2.2.1 with h0 | ⟨_, hle⟩ <;> omega⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.1, x.2.2.1, x.2.2.2⟩⟩
      invFun := fun ⟨⟨s, t, τ⟩, hmem⟩ ↦
        let hp := (Finset.mem_filter.mp hmem).2
        ⟨⟨s.1, t.1, τ.1⟩, hp.1, hp.2.1, hp.2.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  have hfin_omega : Finite OmegaType := Finite.of_equiv _ homega_equiv.symm
  let _ : Fintype OmegaType := Fintype.ofFinite OmegaType
  have hfin_fiber (params : (ZMod d → OmegaType) × Equiv.Perm (ZMod d)) (k : ZMod d)
      (lam : cosetOfUnity (q + 1) d ε (params.2 k)) :
      Finite (cosetPolyClass q d ε σ k (params.1 k).1.2.1 (params.1 k).1.2.2 lam.1) := by
    have _ := finite_cosetPolyClass_zero q d ε σ (params.1 k).1.2.1 (params.1 k).1.2.2
    exact Finite.of_equiv _ (cosetPolyClassEquivZero hq hd hε hσ k _ _ lam.2.1).symm
  have h_inner (params : (ZMod d → OmegaType) × Equiv.Perm (ZMod d)) (k : ZMod d) :
      Nat.card (Σ (lam : cosetOfUnity (q + 1) d ε (params.2 k)),
        cosetPolyClass q d ε σ k (params.1 k).1.2.1 (params.1 k).1.2.2 lam.1) =
        ((q + 1) / d) * algCosetChoiceCount q d ε σ (params.1 k).1.2.1 (params.1 k).1.2.2 := by
    have heq_prod :
        (Σ (lam : cosetOfUnity (q + 1) d ε (params.2 k)),
          cosetPolyClass q d ε σ k (params.1 k).1.2.1 (params.1 k).1.2.2 lam.1) ≃
          cosetOfUnity (q + 1) d ε (params.2 k) ×
            cosetPolyClass q d ε σ 0 (params.1 k).1.2.1 (params.1 k).1.2.2 1 :=
      Equiv.sigmaEquivProdOfEquiv fun lam ↦
        cosetPolyClassEquivZero hq hd hε hσ k _ _ lam.2.1
    rw [Nat.card_congr heq_prod, Nat.card_prod, natCard_cosetOfUnity hdvd hd hε (params.2 k)]
    rfl
  rw [Nat.card_sigma]
  have h_fiber (params : (ZMod d → OmegaType) × Equiv.Perm (ZMod d)) :
      Nat.card (∀ k : ZMod d,
        Σ (lam : cosetOfUnity (q + 1) d ε (params.2 k)),
          cosetPolyClass q d ε σ k (params.1 k).1.2.1 (params.1 k).1.2.2 lam.1) =
        ((q + 1) / d) ^ d *
          ∏ k : ZMod d, algCosetChoiceCount q d ε σ (params.1 k).1.2.1 (params.1 k).1.2.2 := by
    rw [Nat.card_pi]
    simp_rw [h_inner]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
  simp_rw [h_fiber]
  rw [Fintype.sum_prod_type]
  have h_perm_sum (f : ZMod d → OmegaType) :
      ∑ π : Equiv.Perm (ZMod d), ((q + 1) / d) ^ d *
          ∏ k : ZMod d, algCosetChoiceCount q d ε σ (f k).1.2.1 (f k).1.2.2 =
        Nat.factorial d * ((q + 1) / d) ^ d *
          ∏ k : ZMod d, algCosetChoiceCount q d ε σ (f k).1.2.1 (f k).1.2.2 := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_perm, ZMod.card, mul_assoc]
  simp_rw [h_perm_sum, ← Finset.mul_sum]
  have h_prod_sum :
      (∑ f : ZMod d → OmegaType,
          ∏ k : ZMod d, algCosetChoiceCount q d ε σ (f k).1.2.1 (f k).1.2.2) =
        (∑ x : OmegaType, algCosetChoiceCount q d ε σ x.1.2.1 x.1.2.2) ^ d := by
    rw [← Fintype.prod_sum (fun (_ : ZMod d) (x : OmegaType) ↦
          algCosetChoiceCount q d ε σ x.1.2.1 x.1.2.2),
      Finset.prod_const, Finset.card_univ, ZMod.card]
  rw [h_prod_sum]
  congr 2
  rw [← Equiv.sum_comp homega_equiv.symm]
  have h_sum_omega :
      (∑ x : Omega, algCosetChoiceCount q d ε σ (homega_equiv.symm x).1.2.1
          (homega_equiv.symm x).1.2.2) =
        ∑ t ∈ Finset.range ((q + 1) / d),
          ∑ τ ∈ algValidTauSet q d t,
            algShiftChoiceCount q d r t τ * algCosetChoiceCount q d ε σ t τ := by
    dsimp only [homega_equiv, Equiv.coe_fn_symm_mk]
    have h1 :
        (∑ x ∈ Omega, algCosetChoiceCount q d ε σ x.2.1.1 x.2.2.1) =
          ∑ t ∈ Finset.range ((q + 1) / d),
            ∑ τ ∈ algValidTauSet q d t,
              ∑ s ∈ (Finset.range ((q + 1) / d - t)).filter (fun s : ℕ ↦
                Int.gcd ((r : ℤ) - 2 * (s : ℤ) - (t : ℤ) + (τ : ℤ)) ((q + 1) / d) = 1),
                algCosetChoiceCount q d ε σ t τ := by
      rw [← Finset.sum_sigma (f := fun (p : Σ _ : ℕ, ℕ) ↦
            ∑ s ∈ (Finset.range ((q + 1) / d - p.1)).filter (fun s : ℕ ↦
              Int.gcd ((r : ℤ) - 2 * (s : ℤ) - (p.1 : ℤ) + (p.2 : ℤ)) ((q + 1) / d) = 1),
              algCosetChoiceCount q d ε σ p.1 p.2),
        ← Finset.sum_sigma (f := fun (q_ : Σ (_ : Σ _ : ℕ, ℕ), ℕ) ↦
            algCosetChoiceCount q d ε σ q_.1.1 q_.1.2)]
      refine Finset.sum_bij
        (fun (x : Fin ((q + 1) / d) × Fin ((q + 1) / d) × Fin ((q + 1) / d)) _ ↦
          (⟨⟨x.2.1.1, x.2.2.1⟩, x.1.1⟩ :
            Σ (p : Σ _ : ℕ, ℕ), ℕ)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_sigma, Finset.mem_sigma]
        dsimp only
        refine ⟨⟨Finset.mem_range.mpr x.2.1.2, mem_algValidTauSet_iff.mpr h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3⟩⟩
      · intro x₁ _ x₂ _ h
        have ht := congrArg (fun z : Σ (p : Σ _ : ℕ, ℕ), ℕ ↦ z.1.1) h
        have hτ := congrArg (fun z : Σ (p : Σ _ : ℕ, ℕ), ℕ ↦ z.1.2) h
        have hs := congrArg Sigma.snd h
        ext <;> assumption
      · intro ⟨⟨t, τ⟩, s⟩ hmem
        rw [Finset.mem_sigma, Finset.mem_sigma] at hmem
        dsimp only at hmem
        rcases hmem with ⟨⟨ht_r, hτ_v⟩, hs_f⟩
        rw [Finset.mem_range] at ht_r
        rw [mem_algValidTauSet_iff] at hτ_v
        rw [Finset.mem_filter, Finset.mem_range] at hs_f
        refine ⟨⟨⟨s, by omega⟩, ⟨t, ht_r⟩,
          ⟨τ, by rcases hτ_v with rfl | ⟨_, hle⟩ <;> omega⟩⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hτ_v, hs_f.2⟩
      · intro x _
        rfl
    have h2 :
        (∑ x : Omega, algCosetChoiceCount q d ε σ x.1.2.1.1 x.1.2.2.1) =
          ∑ x ∈ Omega, algCosetChoiceCount q d ε σ x.2.1.1 x.2.2.1 :=
      Finset.sum_coe_sort Omega (fun x ↦ algCosetChoiceCount q d ε σ x.2.1.1 x.2.2.1)
    rw [h2]
    simpa [algShiftChoiceCount, Finset.sum_const, smul_eq_mul] using h1
  rw [h_sum_omega]

end AlgorithmEnumeration

/-! ### 3. Inclusion–Exclusion Enumeration of $l(t, 0)$ (Lemma 2.5) -/

section Lemma25Counting

private lemma finite_monicConjSelfDualSet {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) (t : ℕ) :
    Finite (monicConjSelfDualSet E σ t) := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hpos : 0 < Nat.card (monicConjSelfDualSet E σ t) := by
    rw [natCard_monicConjSelfDualSet hq hσ t]
    split_ifs
    · exact Nat.one_pos
    · exact Nat.mul_pos (Nat.succ_pos q) (pow_pos (by omega) _)
  exact (Nat.card_pos_iff.mp hpos).2

private lemma sum_finset_prod_one_sub_int {α β : Type*}
    (S : Finset α) (U : Finset β) (P : β → α → Prop)
    (dU : DecidablePred (fun x ↦ ∀ y ∈ U, ¬ P y x))
    (dY : ∀ Y : Finset β, DecidablePred (fun x ↦ ∀ y ∈ Y, P y x)) :
    (∑ x ∈ S, @ite ℤ (∀ y ∈ U, ¬ P y x) (dU x) 1 0) =
      ∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card *
        (∑ x ∈ S, @ite ℤ (∀ y ∈ Y, P y x) (dY Y x) 1 0) := by
  classical
  have hdU : (∑ x ∈ S, @ite ℤ (∀ y ∈ U, ¬ P y x) (dU x) 1 0) =
      ∑ x ∈ S, if ∀ y ∈ U, ¬ P y x then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hdY :
      (∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card *
          (∑ x ∈ S, @ite ℤ (∀ y ∈ Y, P y x) (dY Y x) 1 0)) =
        ∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card *
          (∑ x ∈ S, if ∀ y ∈ Y, P y x then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ congrArg _
      (Finset.sum_congr rfl fun _ _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))
  rw [hdU, hdY]
  clear hdU hdY
  have hprod_expand (x : α) :
      (∏ y ∈ U, (1 - if P y x then (1 : ℤ) else 0)) =
        ∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card * (if ∀ y ∈ Y, P y x then (1 : ℤ) else 0) := by
    clear dU
    induction U using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.powerset_insert,
        Finset.sum_union (Finset.disjoint_left.mpr fun Y hY1 hY2 ↦ by
          obtain ⟨Y', _, rfl⟩ := Finset.mem_image.mp hY2
          exact Finset.notMem_of_mem_powerset_of_notMem hY1 ha (Finset.mem_insert_self a Y')),
        Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ h ↦ by
          have ha1 : a ∉ Y₁ := Finset.notMem_of_mem_powerset_of_notMem hY₁ ha
          have ha2 : a ∉ Y₂ := Finset.notMem_of_mem_powerset_of_notMem hY₂ ha
          have := congrArg (fun Z ↦ Z.erase a) h
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
      have hterm_ins (Y : Finset β) (hY : Y ∈ s.powerset) :
          (-1 : ℤ) ^ (insert a Y).card * (if ∀ y ∈ insert a Y, P y x then (1 : ℤ) else 0) =
            -(if P a x then (1 : ℤ) else 0) *
              ((-1 : ℤ) ^ Y.card * (if ∀ y ∈ Y, P y x then (1 : ℤ) else 0)) := by
        have haY : a ∉ Y := Finset.notMem_of_mem_powerset_of_notMem hY ha
        rw [Finset.card_insert_of_notMem haY, pow_succ]
        by_cases hpa : P a x <;> by_cases hpY : ∀ y ∈ Y, P y x <;> simp [hpa, hpY]
      rw [Finset.sum_congr rfl hterm_ins, ← Finset.mul_sum]
      ring
  have hprod_ind (x : α) :
      (if ∀ y ∈ U, ¬ P y x then (1 : ℤ) else 0) =
        ∏ y ∈ U, (1 - if P y x then (1 : ℤ) else 0) := by
    clear hprod_expand dY
    induction U using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih (fun _ ↦ Classical.propDecidable _)]
      by_cases hpa : P a x <;> by_cases hps : ∀ y ∈ s, ¬ P y x <;> simp [hpa, hps]
  simp_rw [hprod_ind, hprod_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [← Finset.mul_sum]

private lemma monic_selfDual_scaling_card
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (_hd : d ∣ q + 1) (ε : E) {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q) (t : ℕ) :
    Nat.card (cosetPolyClassZero q d ε σ 0 t 1) =
      (q - 1) * Nat.card {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧
        IsCoprime f (X ^ ((q + 1) / d) - 1)} := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have _ : Finite (monicConjSelfDualSet E σ t) := finite_monicConjSelfDualSet hq hσ t
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hdiv : (Nat.card E - 1) / (q + 1) = q - 1 :=
    natCard_sub_one_div_add_one_of_natCard_eq_sq hq
  have hε0 : (ε ^ (0 : ZMod d).val) = 1 := by simp
  have hσ_invol : Function.Involutive σ := (isQuadraticInvolution_of_apply_eq_pow' hq hσ).involutive
  let Base := {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧
    IsCoprime f (X ^ ((q + 1) / d) - 1)}
  have hbase_fin : Finite Base := by
    let emb : Base ↪ monicConjSelfDualSet E σ t :=
      ⟨fun f ↦ ⟨f.1, f.2.1⟩,
        fun f₁ f₂ h ↦ Subtype.ext (congrArg (fun x : monicConjSelfDualSet E σ t ↦ x.1) h)⟩
    exact Finite.of_injective emb emb.injective
  let _ : Fintype Base := Fintype.ofFinite Base
  have hmu_f (f : Base) : ∃ μ : E, μ ^ (q + 1) = 1 ∧ f.1.mapReverse σ = C μ * f.1 := by
    obtain ⟨c, hc, hrev⟩ := f.2.1.2.2
    have hnorm := IsConjSelfDual.norm_unit_eq_one hσ_invol f.2.1.1.ne_zero hc hrev
    refine ⟨c, ?_, hrev⟩
    rw [pow_succ, mul_comm, ← hσ]
    exact hnorm
  let μOf : Base → E := fun f ↦ Classical.choose (hmu_f f)
  have hμOf_pow (f : Base) : (μOf f) ^ (q + 1) = 1 := (Classical.choose_spec (hmu_f f)).1
  have hμOf_rev (f : Base) : f.1.mapReverse σ = C (μOf f) * f.1 :=
    (Classical.choose_spec (hmu_f f)).2
  have hμOf_ne (f : Base) : μOf f ≠ 0 := by
    intro h0
    have hp := hμOf_pow f
    rw [h0, zero_pow (Nat.succ_ne_zero q)] at hp
    exact zero_ne_one hp
  let fwd :
      cosetPolyClassZero q d ε σ 0 t 1 →
        Σ (f : Base), {c : E // c ≠ 0 ∧ c ^ (q - 1) = (μOf f)⁻¹} :=
    fun ⟨L, hL_ne, hL_deg, hL_rev, hL_cop⟩ ↦ by
      let c : E := L.leadingCoeff
      have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hL_ne
      let f0 : E[X] := C c⁻¹ * L
      have hf0_deg : f0.natDegree = t := by
        rw [natDegree_C_mul (inv_ne_zero hc), hL_deg]
      have hf0_monic : f0.Monic := by
        rw [Monic, leadingCoeff, hf0_deg, ← hL_deg, coeff_C_mul, coeff_natDegree,
          inv_mul_cancel₀ hc]
      have hf0_sd : f0.IsConjSelfDual σ := by
        refine ⟨σ c⁻¹ * c, mul_ne_zero (map_ne_zero_iff σ σ.injective |>.mpr (inv_ne_zero hc)) hc,
          ?_⟩
        dsimp only [f0]
        rw [mapReverse_C_mul σ (inv_ne_zero hc), hL_rev, C_1, one_mul, ← mul_assoc, ← C_mul,
          mul_assoc (σ c⁻¹) c c⁻¹, mul_inv_cancel₀ hc, mul_one]
      have hf0_cop : IsCoprime f0 (X ^ ((q + 1) / d) - 1) := by
        rw [hε0, C_1] at hL_cop
        refine IsCoprime.mul_left_iff.mpr ⟨?_, hL_cop⟩
        exact ⟨C c, 0, by rw [← C_mul, mul_inv_cancel₀ hc, C_1, zero_mul, add_zero]⟩
      let f : Base := ⟨f0, ⟨hf0_monic, hf0_deg, hf0_sd⟩, hf0_cop⟩
      have hc_pow : c ^ (q - 1) = (μOf f)⁻¹ := by
        have hrev1 := hμOf_rev f
        have hrev2 : f0.mapReverse σ = C (σ c⁻¹ * c) * f0 := by
          dsimp only [f0]
          rw [mapReverse_C_mul σ (inv_ne_zero hc), hL_rev, C_1, one_mul, ← mul_assoc, ← C_mul,
            mul_assoc (σ c⁻¹) c c⁻¹, mul_inv_cancel₀ hc, mul_one]
        have hce : C (μOf f) * f0 = C (σ c⁻¹ * c) * f0 := hrev1.symm.trans hrev2
        have hft_coeff : f0.coeff t = 1 := by
          rw [← hf0_deg, coeff_natDegree, hf0_monic.leadingCoeff]
        have hcoeff := congrArg (fun p : E[X] ↦ p.coeff t) hce
        conv_lhs at hcoeff => rw [coeff_C_mul, hft_coeff, mul_one]
        conv_rhs at hcoeff => rw [coeff_C_mul, hft_coeff, mul_one]
        have hcq : c ^ (q - 1) * c = σ c := by
          rw [← pow_succ, show q - 1 + 1 = q by have := two_le_of_natCard_eq_sq hq; omega, ← hσ]
        apply mul_right_cancel₀ hc
        calc
          c ^ (q - 1) * c = σ c := hcq
          _ = (σ c⁻¹)⁻¹ := by rw [map_inv₀, inv_inv]
          _ = (μOf f * c⁻¹)⁻¹ := by
              have h2 : σ c⁻¹ * c = μOf f := hcoeff.symm
              have h3 : σ c⁻¹ = μOf f * c⁻¹ :=
                mul_right_cancel₀ hc (by rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, h2])
              rw [h3]
          _ = (μOf f)⁻¹ * c := by rw [mul_inv, inv_inv]
      exact ⟨f, ⟨c, hc, hc_pow⟩⟩
  let bwd :
      (Σ (f : Base), {c : E // c ≠ 0 ∧ c ^ (q - 1) = (μOf f)⁻¹}) →
        cosetPolyClassZero q d ε σ 0 t 1 :=
    fun ⟨f, ⟨c, hc, hc_pow⟩⟩ ↦ by
      refine ⟨C c * f.1, ?_, ?_, ?_, ?_⟩
      · exact mul_ne_zero (C_ne_zero.mpr hc) f.2.1.1.ne_zero
      · rw [natDegree_C_mul hc, f.2.1.2.1]
      · rw [mapReverse_C_mul σ hc, hμOf_rev f, C_1, one_mul, ← mul_assoc, ← C_mul]
        congr 2
        have hcq : c ^ (q - 1) * c = σ c := by
          rw [← pow_succ, show q - 1 + 1 = q by have := two_le_of_natCard_eq_sq hq; omega, ← hσ]
        rw [← hcq, hc_pow, mul_right_comm, inv_mul_cancel₀ (hμOf_ne f), one_mul]
      · rw [hε0, C_1]
        refine IsCoprime.mul_left ?_ f.2.2
        exact ⟨C c⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hc, C_1, zero_mul, add_zero]⟩
  have hequiv :
      cosetPolyClassZero q d ε σ 0 t 1 ≃
        Σ (f : Base), {c : E // c ≠ 0 ∧ c ^ (q - 1) = (μOf f)⁻¹} :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun ⟨L, hL_ne, _, _, _⟩ ↦ by
        apply Subtype.ext
        dsimp only [fwd, bwd]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hL_ne), C_1, one_mul]
      right_inv := fun ⟨f, ⟨c, hc, hpow⟩⟩ ↦ by
        have hlc : (C c * f.1).leadingCoeff = c := by
          rw [leadingCoeff, natDegree_C_mul hc, coeff_C_mul, coeff_natDegree,
            f.2.1.1.leadingCoeff, mul_one]
        generalize hres : fwd (bwd ⟨f, ⟨c, hc, hpow⟩⟩) = res
        rcases res with ⟨f', ⟨c', hc', hpow'⟩⟩
        have hf_eq : f' = f := by
          apply Subtype.ext
          have hv := congrArg (fun z : Σ (f : Base), {c : E // c ≠ 0 ∧ c ^ (q - 1) = (μOf f)⁻¹} ↦
            z.1.1) hres
          dsimp only [fwd, bwd] at hv
          rw [← hv, hlc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
        have hc_eq : c' = c := by
          have hv := congrArg (fun z : Σ (f : Base), {c : E // c ≠ 0 ∧ c ^ (q - 1) = (μOf f)⁻¹} ↦
            z.2.1) hres
          dsimp only [fwd, bwd] at hv
          rw [← hv, hlc]
        subst hf_eq
        subst hc_eq
        rfl }
  rw [Nat.card_congr hequiv, Nat.card_sigma]
  have hfib (f : Base) : Nat.card {c : E // c ≠ 0 ∧ c ^ (q - 1) = (μOf f)⁻¹} = q - 1 := by
    have hinv_pow : ((μOf f)⁻¹) ^ (q + 1) = 1 := by rw [inv_pow, hμOf_pow, inv_one]
    have h := natCard_pow_card_sub_one_div_fiber hdvd hinv_pow
    rwa [hdiv] at h
  simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    mul_comm]
  rfl

/-- **Lemma 2.5**: for $0 \le t < (q + 1) / d$, the cardinality $l(t, 0) =
|\mathcal{L}_k(t, 0; \lambda)|$ is given in $\mathbb{Z}$ by
$$l(t, 0) = (q^2 - 1) \sum_{i = 0}^{t - 1} (-1)^i \binom{(q + 1) / d}{i} q^{t - i - 1}
  + (-1)^t (q - 1) \binom{(q + 1) / d}{t}.$$ -/
theorem natCard_cosetPolyClass_zero_eq
    {E : Type*} [Field E] [Finite E] {q d : ℕ} (hq : Nat.card E = q ^ 2)
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ a : E, σ a = a ^ q)
    (k : ZMod d) {t : ℕ} (ht : t < (q + 1) / d)
    {lam : E} (hlam : lam ^ (q + 1) = 1) :
    (Nat.card (cosetPolyClass q d ε σ k t 0 lam) : ℤ) =
      ((q : ℤ) ^ 2 - 1) *
        ∑ i ∈ Finset.range t,
          (-1 : ℤ) ^ i * (Nat.choose ((q + 1) / d) i : ℤ) * (q : ℤ) ^ (t - i - 1) +
      (-1 : ℤ) ^ t * ((q : ℤ) - 1) * (Nat.choose ((q + 1) / d) t : ℤ) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have _ : Finite (monicConjSelfDualSet E σ t) := finite_monicConjSelfDualSet hq hσ t
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hm_dvd : (q + 1) / d ∣ Nat.card E - 1 := dvd_trans ⟨d, hmd.symm⟩ hdvd
  rw [natCard_cosetPolyClass_eq hq hd hε hσ k t 0 hlam]
  have hzero_eq : cosetPolyClass q d ε σ 0 t 0 1 = cosetPolyClassZero q d ε σ 0 t 1 := by
    ext L
    rw [mem_cosetPolyClass_iff, mem_cosetPolyClassZero_iff, ite_eq_left rfl]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨by omega, Or.inl rfl, h⟩⟩
  rw [hzero_eq, monic_selfDual_scaling_card hq hd ε hσ t]
  let U : Finset E := Finset.univ.filter fun y : E ↦ y ^ ((q + 1) / d) = 1
  have hU_card : U.card = (q + 1) / d := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact natCard_pow_eq_one_of_dvd hm_dvd
  have hU_pow (y : E) (hy : y ∈ U) : y ^ (q + 1) = 1 := by
    rw [← hmd, pow_mul, (Finset.mem_filter.mp hy).2, one_pow]
  have hS_fin : (monicConjSelfDualSet E σ t).Finite := Set.toFinite _
  let S : Finset E[X] := hS_fin.toFinset
  have hcard_finset_filter (P : E[X] → Prop) [DecidablePred P] :
      (Nat.card {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧ P f} : ℤ) =
        ∑ f ∈ S, if P f then (1 : ℤ) else 0 := by
    have heq_sub :
        {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧ P f} ≃
          {f : S // P f.1} :=
      { toFun := fun f ↦ ⟨⟨f.1, (Set.Finite.mem_toFinset hS_fin).mpr f.2.1⟩, f.2.2⟩
        invFun := fun f ↦ ⟨f.1.1, (Set.Finite.mem_toFinset hS_fin).mp f.1.2, f.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Nat.card_congr heq_sub, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.univ_eq_attach, Finset.card_filter,
      Finset.sum_attach S (fun f ↦ if P f then 1 else 0), Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> simp
  have hcop_iff (f : E[X]) :
      IsCoprime f (X ^ ((q + 1) / d) - 1) ↔ ∀ y ∈ U, ¬ ((X - C y) ∣ f) := by
    rw [isCoprime_X_pow_sub_one_iff hm_dvd]
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, dvd_iff_isRoot, IsRoot.def]
  have hcard_L :
      (Nat.card {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧
          IsCoprime f (X ^ ((q + 1) / d) - 1)} : ℤ) =
        ∑ f ∈ S, if ∀ y ∈ U, ¬ ((X - C y) ∣ f) then (1 : ℤ) else 0 := by
    rw [hcard_finset_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h1 : IsCoprime f (X ^ ((q + 1) / d) - 1)
    · have h2 : ∀ y ∈ U, ¬ ((X - C y) ∣ f) := (hcop_iff f).mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ ∀ y ∈ U, ¬ ((X - C y) ∣ f) := fun h ↦ h1 ((hcop_iff f).mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]
  have h_ie :
      (∑ f ∈ S, if ∀ y ∈ U, ¬ ((X - C y) ∣ f) then (1 : ℤ) else 0) =
        ∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card *
          (∑ f ∈ S, if ∀ y ∈ Y, (X - C y) ∣ f then (1 : ℤ) else 0) :=
    sum_finset_prod_one_sub_int S U (fun y f ↦ (X - C y) ∣ f) _ _
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, hcard_L, h_ie]
  have hY_term (Y : Finset E) (hY : Y ∈ U.powerset) :
      (∑ f ∈ S, if ∀ y ∈ Y, (X - C y) ∣ f then (1 : ℤ) else 0) =
        if Y.card ≤ t then (Nat.card (monicConjSelfDualSet E σ (t - Y.card)) : ℤ) else 0 := by
    have hY_sub : ∀ y ∈ Y, y ^ (q + 1) = 1 :=
      fun y hy ↦ hU_pow y (Finset.mem_powerset.mp hY hy)
    have hdvd_prod (f : E[X]) : (∀ y ∈ Y, (X - C y) ∣ f) ↔ (∏ y ∈ Y, (X - C y)) ∣ f := by
      refine ⟨fun h ↦ Finset.prod_dvd_of_coprime ?_ h,
        fun h y hy ↦ dvd_trans (Finset.dvd_prod_of_mem (fun y : E ↦ X - C y) hy) h⟩
      intro y₁ _ y₂ _ hne
      have hsub : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      refine ⟨C (y₂ - y₁)⁻¹, -C (y₂ - y₁)⁻¹, ?_⟩
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, ← C_sub, ← C_mul,
        inv_mul_cancel₀ hsub, C_1]
    have hcard_Y :
        (∑ f ∈ S, if ∀ y ∈ Y, (X - C y) ∣ f then (1 : ℤ) else 0) =
          (Nat.card {f : E[X] // f ∈ monicConjSelfDualSet E σ t ∧
            (∏ y ∈ Y, (X - C y)) ∣ f} : ℤ) := by
      rw [hcard_finset_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases h1 : ∀ y ∈ Y, (X - C y) ∣ f
      · have h2 : (∏ y ∈ Y, (X - C y)) ∣ f := (hdvd_prod f).mp h1
        rw [ite_eq_left h1, ite_eq_left h2]
      · have h2 : ¬ (∏ y ∈ Y, (X - C y)) ∣ f := fun h ↦ h1 ((hdvd_prod f).mpr h)
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hcard_Y, natCard_monicConjSelfDualSet_dvd hq hσ t hY_sub]
    split_ifs <;> rfl
  have hsum_Y :
      (∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card *
          (∑ f ∈ S, if ∀ y ∈ Y, (X - C y) ∣ f then (1 : ℤ) else 0)) =
        ∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card *
          (if Y.card ≤ t then (Nat.card (monicConjSelfDualSet E σ (t - Y.card)) : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    congr 1
    convert hY_term Y hY
  rw [hsum_Y]
  have hgroup :
      (∑ Y ∈ U.powerset, (-1 : ℤ) ^ Y.card *
          (if Y.card ≤ t then (Nat.card (monicConjSelfDualSet E σ (t - Y.card)) : ℤ) else 0)) =
        ∑ i ∈ Finset.range (U.card + 1),
          (-1 : ℤ) ^ i * (Nat.choose ((q + 1) / d) i : ℤ) *
            (if i ≤ t then (Nat.card (monicConjSelfDualSet E σ (t - i)) : ℤ) else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun Y : Finset E ↦ Y.card)
      (t := Finset.range (U.card + 1))
      (fun Y hY ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
        (Finset.mem_powerset.mp hY))))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        (∑ Y ∈ U.powerset.filter (fun Y : Finset E ↦ Y.card = i),
            (-1 : ℤ) ^ Y.card *
              (if Y.card ≤ t then (Nat.card (monicConjSelfDualSet E σ (t - Y.card)) : ℤ) else 0)) =
          ((U.powersetCard i).card : ℤ) *
            ((-1 : ℤ) ^ i *
              (if i ≤ t then (Nat.card (monicConjSelfDualSet E σ (t - i)) : ℤ) else 0)) := by
      have hconst :
          (∑ Y ∈ U.powersetCard i,
              (-1 : ℤ) ^ Y.card *
                if Y.card ≤ t then
                  (Nat.card (monicConjSelfDualSet E σ (t - Y.card)) : ℤ)
                else 0) =
            ∑ _Y ∈ U.powersetCard i,
              ((-1 : ℤ) ^ i *
                (if i ≤ t then (Nat.card (monicConjSelfDualSet E σ (t - i)) : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun Y hY ↦ ?_
        rw [(Finset.mem_powersetCard.mp hY).2]
      rw [← Finset.powersetCard_eq_filter, hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hinner, Finset.card_powersetCard, hU_card]
    ring
  rw [hgroup]
  have htrunc :
      (∑ i ∈ Finset.range (U.card + 1),
          (-1 : ℤ) ^ i * (Nat.choose ((q + 1) / d) i : ℤ) *
            (if i ≤ t then (Nat.card (monicConjSelfDualSet E σ (t - i)) : ℤ) else 0)) =
        ∑ i ∈ Finset.range (t + 1),
          (-1 : ℤ) ^ i * (Nat.choose ((q + 1) / d) i : ℤ) *
            (Nat.card (monicConjSelfDualSet E σ (t - i)) : ℤ) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : t + 1 ≤ U.card + 1))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    · intro i _ hi_not
      rw [Finset.mem_range] at hi_not
      rw [ite_eq_right (by omega), mul_zero]
  rw [htrunc, Finset.sum_range_succ, Nat.sub_self, natCard_monicConjSelfDualSet hq hσ 0,
    ite_eq_left rfl, Nat.cast_one, mul_one]
  have hprev_terms :
      (∑ i ∈ Finset.range t,
          (-1 : ℤ) ^ i * (Nat.choose ((q + 1) / d) i : ℤ) *
            (Nat.card (monicConjSelfDualSet E σ (t - i)) : ℤ)) =
        ((q : ℤ) + 1) *
          ∑ i ∈ Finset.range t,
            (-1 : ℤ) ^ i * (Nat.choose ((q + 1) / d) i : ℤ) * (q : ℤ) ^ (t - i - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [natCard_monicConjSelfDualSet hq hσ (t - i), ite_eq_right (by omega), Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    ring
  rw [hprev_terms]
  ring

end Lemma25Counting

end Papers.arxiv_2204_01545

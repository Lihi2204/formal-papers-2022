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

public import Papers.arxiv_2204_01545.Binomials

/-!
# Permutation Trinomials: Three Cases and Structural Lemmas (Section 4.1)

Formalization of Section 4.1 of Hou and Pallozzi Lavorante, *A General Construction of Permutation
Polynomials of $\mathbb{F}_{q^2}$*, under standard Lean axioms:

- **Case 2 (`cosetColPoly_trinomialCoeffMatrix_case2`, `trinomial_case2_1_tau_k`,
  `trinomial_case2_1_tau_all_zero`, `trinomial_case2_1_tau_pos_iff`,
  `trinomial_case2_2_normalize`, `trinomial_case2_2_of_j1_mul_eq_zero`,
  `trinomial_case2_2_tau_pos_iff`, `trinomial_case2_2_order_two_or_three`,
  `trinomial_case2_2_order_two`, `trinomial_case2_2_order_three`)**: Lemmas 4.1–4.3 and $\tau_k > 0$
  reductions for $h(X) = 1 + a X^{j_1 (q + 1) / d} + b X^{i_2 + j_2 (q + 1) / d}$.
- **Case 3 (`trinomial_case3_tau_pos`, `trinomial_case3_tau_all_pos_i_selfDual`,
  `trinomial_case3_tau_all_pos_ii_selfDual`, `trinomial_case3_uniform_of_div_ne_three`,
  `trinomial_case3_K0_K1`, `trinomial_case3_K0_K2`, `trinomial_case3_K1_K2`,
  `trinomial_case3_mixed_isCoprime`)**: Lemmas 4.5–4.10 and Remark 4.11 for
  $0 < i_1 < i_2 < (q + 1) / d$.
-/

@[expose] public section
namespace Papers.arxiv_2204_01545
open Finset Polynomial FiniteField
/-! ### 1. Case 2 ($i_1 = 0 < i_2 < (q + 1) / d$, $0 < j_1 < d$) -/
section TrinomialCase2

/-- **Section 4.1, Case 2 ($i_1 = 0$, $0 < i_2 < (q + 1) / d$)**: for any $k : \mathrm{Fin}\ d$,
the $k$-th column polynomial of `trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂` is
$C_k(X) = (1 + a \varepsilon^{j_1 k}) + b \varepsilon^{j_2 k} X^{i_2}$. -/
theorem cosetColPoly_trinomialCoeffMatrix_case2 {E : Type*} [CommRing E] {q d : ℕ}
    (ε a b : E) {i₁ i₂ : Fin ((q + 1) / d)} (hi₁ : i₁.1 = 0) (hi₂ : 0 < i₂.1)
    {j₁ : Fin d} (hj₁ : 0 < j₁.1) (j₂ k : Fin d) :
    cosetColPoly q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) k =
      C (1 + a * ε ^ (j₁.1 * k.1)) + C (b * ε ^ (j₂.1 * k.1)) * X ^ i₂.1 := by
  let r₀ : Fin ((q + 1) / d) := ⟨0, Nat.zero_lt_of_lt i₂.2⟩
  let c₀ : Fin d := ⟨0, Nat.zero_lt_of_lt j₁.2⟩
  have hr₀_i₂ : r₀ ≠ i₂ := fun h ↦ hi₂.ne' (congrArg Fin.val h.symm)
  have hc₀_j₁ : c₀ ≠ j₁ := fun h ↦ hj₁.ne' (congrArg Fin.val h.symm)
  have hi₁_eq_r₀ : i₁ = r₀ := Fin.ext hi₁
  rw [cosetColPoly_def, Finset.sum_eq_add r₀ i₂ hr₀_i₂
    (fun i _ hi ↦ by
      have hi0' : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
      rw [show cosetCoeffMatrix q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) i k = 0 by
        rw [cosetCoeffMatrix_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [trinomialCoeffMatrix_apply, hi0', hi₁_eq_r₀, hi.1, hi.2], monomial_zero_right])
    (fun h ↦ (h (Finset.mem_univ r₀)).elim) (fun h ↦ (h (Finset.mem_univ i₂)).elim),
    show cosetCoeffMatrix q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) r₀ k =
        1 + a * ε ^ (j₁.1 * k.1) by
      rw [cosetCoeffMatrix_apply, Finset.sum_eq_add c₀ j₁ hc₀_j₁
        (fun j _ hj ↦ by
          have hj0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
          simp [trinomialCoeffMatrix_apply, hj0, hj.2, hr₀_i₂])
        (fun h ↦ (h (Finset.mem_univ c₀)).elim) (fun h ↦ (h (Finset.mem_univ j₁)).elim)]
      simp [r₀, c₀, hi₁_eq_r₀, hj₁.ne'],
    show cosetCoeffMatrix q d ε (trinomialCoeffMatrix q d a b i₁ j₁ i₂ j₂) i₂ k =
        b * ε ^ (j₂.1 * k.1) by
      rw [cosetCoeffMatrix_apply, Finset.sum_eq_single j₂
        (fun j _ hj ↦ by simp [trinomialCoeffMatrix_apply, hi₂.ne', hi₁_eq_r₀, hr₀_i₂.symm, hj])
        (fun h ↦ (h (Finset.mem_univ j₂)).elim)]
      simp [trinomialCoeffMatrix_apply, hi₂.ne', hi₁_eq_r₀, hr₀_i₂.symm]]
  simp only [r₀, map_add, map_one, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one]

private lemma binomial_tau_zero_coeff_rel {E : Type*} [Field E] {q d : ℕ}
    {ε : E} {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q) {i₂ : ℕ} (hi₂_pos : 0 < i₂)
    {c₀ c₁ lam_k : E} (k : ZMod d)
    (hLk : (C c₀ + C c₁ * X ^ i₂ : E[X]) ∈ cosetPolyClass q d ε σ k i₂ 0 lam_k) :
    c₀ ^ q = lam_k * c₁ := by
  rcases hLk with ⟨_, _, hbody⟩; rw [ite_eq_left rfl] at hbody; rcases hbody with ⟨_, hdeg, hrev, _⟩
  have hci₂ := congrArg (fun p : E[X] ↦ p.coeff i₂) hrev
  rwa [coeff_mapReverse, hdeg, ite_eq_left le_rfl, Nat.sub_self, coeff_add, coeff_C,
    ite_eq_left rfl, coeff_C_mul_X_pow, ite_eq_right hi₂_pos.ne'.symm, add_zero, hσ,
    coeff_C_mul, coeff_add, coeff_C, ite_eq_right hi₂_pos.ne', zero_add,
    coeff_C_mul_X_pow, ite_eq_left rfl] at hci₂

/-- **Lemma 4.1 (i)**: in Case 2.1 ($1 + a \varepsilon^{j_1 k} \neq 0$ for all $k$), if
$\tau_k = 0$ for some $k \in \mathbb{Z} / d \mathbb{Z}$, then
$((1 + a^q \varepsilon^{-j_1 k}) / b)^{(q + 1) / d} = \varepsilon^{\alpha(k)}$ for some
$\alpha(k) \in \mathbb{Z} / d \mathbb{Z}$, and $\pi(k) = -j_2 k (q + 1) / d + \alpha(k)$. -/
theorem trinomial_case2_1_tau_k {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d) {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂) {a b lam_k : E} (hb : b ≠ 0) (k π_k : ZMod d)
    (hlam : lam_k ∈ cosetOfUnity (q + 1) d ε π_k)
    (hLk : (C (1 + a * ε ^ (j₁ * k.val)) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂ : E[X]) ∈
      cosetPolyClass q d ε σ k i₂ 0 lam_k) :
    ∃ α : ZMod d,
      ((1 + a ^ q * ε ^ (-((j₁ : ℤ) * (k.val : ℤ)))) / b) ^ ((q + 1) / d) = ε ^ α.val ∧
        π_k = -((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + α := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  have hlam_eq :
      lam_k = (1 + a ^ q * ε ^ (-((j₁ : ℤ) * (k.val : ℤ)))) / (b * ε ^ (j₂ * k.val)) := by
    rw [eq_div_iff (mul_ne_zero hb (pow_ne_zero _ hε_ne)),
      show 1 + a ^ q * ε ^ (-((j₁ : ℤ) * (k.val : ℤ))) = (1 + a * ε ^ (j₁ * k.val)) ^ q by
        symm; rw [← hσ, map_add, map_one, map_mul, hσ a, hσ (ε ^ (j₁ * k.val)),
          ← zpow_natCast ε (j₁ * k.val), eps_zpow_pow_q hd hε _, Nat.cast_mul]]
    exact (binomial_tau_zero_coeff_rel hσ hi₂_pos k hLk).symm
  set m := (q + 1) / d; set c : E := ((1 + a ^ q * ε ^ (-((j₁ : ℤ) * (k.val : ℤ)))) / b) ^ m
  have hlam_m : ε ^ π_k.val = c * ((ε ^ (j₂ * k.val)) ^ m)⁻¹ := by
    dsimp only [c]; rw [← hlam.2, hlam_eq, div_pow, div_pow, mul_pow, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]; ring
  obtain ⟨α, hα⟩ := exists_eps_pow_of_pow_eq_one hd_pos hε (by
    have h1 : (ε ^ π_k.val) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
    rwa [hlam_m, mul_pow, inv_pow, ← pow_mul (ε ^ (j₂ * k.val)) m d, Nat.div_mul_cancel hd,
      show (ε ^ (j₂ * k.val)) ^ (q + 1) = 1 by
        rw [← pow_mul, mul_comm (j₂ * k.val), pow_mul, eps_pow_add_one hd hε, one_pow],
      inv_one, mul_one] at h1)
  refine ⟨α, hα, ?_⟩
  have hstep : ε ^ π_k.val = ε ^ α.val * (ε ^ (j₂ * k.val * m))⁻¹ := by
    dsimp only [c] at hα; rw [div_pow, div_eq_mul_inv] at hα
    rw [← hlam.2, hlam_eq, div_pow, mul_pow, div_eq_mul_inv, mul_inv, ← pow_mul, ← mul_assoc, hα]
  rw [zmod_of_eps_pow_eq_zpow_sub hd_pos hε π_k _ _ hstep]
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]; ring

/-- **Lemma 4.1 (ii)**: in Case 2.1, if $\tau_k = 0$ for all $k \in \mathbb{Z} / d \mathbb{Z}$,
then $2 j_1 = d$, $a^{q - 1} = -1$, $((1 - a) / b)^{q + 1} = 1$, and
$\pi(k) + (r - i_2) k = (-j_2 (q + 1) / d + r - i_2) k + \delta(k) v + u$ where
$((1 - a) / b)^{(q + 1) / d} = \varepsilon^u$ and
$((1 + a) / (1 - a))^{(q + 1) / d} = \varepsilon^v$. -/
theorem trinomial_case2_1_tau_all_zero {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂) (hj₁_pos : 0 < j₁) (hj₁_lt : j₁ < d)
    {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hnonvan : ∀ k : ZMod d, 1 + a * ε ^ (j₁ * k.val) ≠ 0)
    {lam : ZMod d → E} {π : ZMod d → ZMod d}
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k : ZMod d, (C (1 + a * ε ^ (j₁ * k.val)) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂ : E[X]) ∈
      cosetPolyClass q d ε σ k i₂ 0 (lam k)) (r : ℕ) :
    2 * j₁ = d ∧ a ^ (q - 1) = -1 ∧ ((1 - a) / b) ^ (q + 1) = 1 ∧
      ∃ u v : ZMod d,
        ((1 - a) / b) ^ ((q + 1) / d) = ε ^ u.val ∧
        ((1 + a) / (1 - a)) ^ ((q + 1) / d) = ε ^ v.val ∧
        ∀ k : ZMod d,
          π k + (((r : ℤ) - (i₂ : ℤ) : ℤ) : ZMod d) * k =
            (-((j₂ : ZMod d) * (((q + 1) / d : ℕ) : ZMod d)) +
              ((r : ZMod d) - (i₂ : ZMod d))) * k +
              (if k.val % 2 = 0 then (0 : ZMod d) else 1) * v + u := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'; have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  choose α hα_pow hπ_eq using fun k : ZMod d ↦
    trinomial_case2_1_tau_k hd hε hσ hi₂_pos hb k (π k) (hlam k) (hLk k)
  have hquad_k (k : ZMod d) :
      (1 + a ^ q * ε ^ (-((j₁ : ℤ) * (k.val : ℤ)))) ^ (q + 1) = b ^ (q + 1) := by
    have h1 := congrArg (fun z : E ↦ z ^ d) (hα_pow k)
    rwa [← pow_mul, hmd, div_pow, ← pow_mul ε (α k).val d, mul_comm (α k).val d, pow_mul,
      hε.pow_eq_one, one_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)] at h1
  let P : E[X] := C a * X ^ 2 + C (1 + a ^ (q + 1) - b ^ (q + 1)) * X + C (a ^ q)
  have hP_ne : P ≠ 0 := fun h0 ↦ ha (by
    have h2 := congrArg (fun p : E[X] ↦ p.coeff 2) h0
    simp only [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h2
    norm_num at h2; exact h2)
  have hroot_k (k : ZMod d) : ε ^ (j₁ * k.val) ∈ P.roots := by
    rw [mem_roots hP_ne, IsRoot.def]; have hx_ne : ε ^ (j₁ * k.val) ≠ 0 := pow_ne_zero _ hε_ne
    have hx_q1 : (ε ^ (j₁ * k.val)) ^ (q + 1) = 1 := by
      rw [← pow_mul, mul_comm (j₁ * k.val), pow_mul, eps_pow_add_one hd hε, one_pow]
    have hq1 : (1 + a ^ q * (ε ^ (j₁ * k.val))⁻¹) ^ (q + 1) = b ^ (q + 1) := by
      convert hquad_k k using 3; rw [← zpow_natCast ε (j₁ * k.val), ← zpow_neg, Nat.cast_mul]
    generalize ε ^ (j₁ * k.val) = x at hx_ne hx_q1 hq1 ⊢
    have hxq_inv : (x ^ q)⁻¹ = x := inv_eq_of_mul_eq_one_left (by rw [← pow_succ', hx_q1])
    have hq_fac : (1 + a ^ q * x⁻¹) ^ (q + 1) = (1 + a * x) * (1 + a ^ q * x⁻¹) := by
      rw [pow_succ, ← hσ, map_add, map_one, map_mul, hσ (a ^ q), pow_sq_eq_self hq a,
        map_inv₀, hσ x, hxq_inv]
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    calc a * x ^ 2 + (1 + a ^ (q + 1) - b ^ (q + 1)) * x + a ^ q
        = a * x ^ 2 + (1 + a * a ^ q - (1 + a * x) * (1 + a ^ q * x⁻¹)) * x + a ^ q := by
            rw [pow_succ' a q, ← hq1, hq_fac]
      _ = a ^ q * (1 - x * x⁻¹) + a * a ^ q * x * (1 - x * x⁻¹) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hx_ne, sub_self, mul_zero, mul_zero, add_zero]
  let S : Finset E := (Finset.univ : Finset (ZMod d)).image fun k : ZMod d ↦ ε ^ (j₁ * k.val)
  have hS_card : S.card ≤ 2 := (Finset.card_le_card fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr (hroot_k k)).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' P).trans (by dsimp only [P]; compute_degree!)))
  have hd_ne1 : d ≠ 1 := by omega
  have hε_j₁_ne1 : ε ^ j₁ ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd hj₁_pos (hε.dvd_of_pow_eq_one j₁ h1); omega
  have hS_eq : S = {1, ε ^ j₁} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    · rw [Finset.mem_singleton.mp hx1]; exact Finset.mem_image.mpr ⟨(1 : ZMod d),
        Finset.mem_univ _, by rw [ZMod.val_one'' hd_ne1, mul_one]⟩)
    (by rw [Finset.card_pair hε_j₁_ne1.symm]; exact hS_card)).symm
  have h2j₁_mem : ε ^ (j₁ * 2) ∈ S := by
    by_cases hd2 : d = 2
    · subst hd2; rw [mul_comm, pow_mul, hε.pow_eq_one, one_pow]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    · exact Finset.mem_image.mpr ⟨((2 : ℕ) : ZMod d), Finset.mem_univ _,
        by rw [ZMod.val_natCast_of_lt (by omega : 2 < d)]⟩
  rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at h2j₁_mem
  have h2j₁_eq1 : (ε ^ j₁) ^ 2 = 1 := by
    rw [← pow_mul]; rcases h2j₁_mem with h1 | h2; · exact h1
    · exact absurd (mul_right_cancel₀ (pow_ne_zero j₁ hε_ne)
        (by rw [← pow_two, ← pow_mul, h2, one_mul])) hε_j₁_ne1
  have h2j₁_eq_d : 2 * j₁ = d := by
    rcases hε.dvd_of_pow_eq_one (2 * j₁) (by rw [mul_comm, pow_mul]; exact h2j₁_eq1) with ⟨c, hc⟩
    have : c = 1 := by nlinarith
    subst this; linarith
  have hε_j₁_neg1 : ε ^ j₁ = -1 :=
    (mul_eq_zero.mp (by linear_combination h2j₁_eq1 : (ε ^ j₁ - 1) * (ε ^ j₁ + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hε_j₁_ne1) |> fun h ↦ by linear_combination h
  have h2_ne : (2 : E) ≠ 0 :=
    two_ne_zero_of_odd_card hq (odd_of_even_dvd_add_one hd ⟨j₁, h2j₁_eq_d.symm⟩)
  have hquad0 : (1 + a ^ q) ^ (q + 1) = b ^ (q + 1) := by simpa using hquad_k 0
  have hquad1 : (1 - a ^ q) ^ (q + 1) = b ^ (q + 1) := by
    have h1 := hquad_k (1 : ZMod d)
    rwa [ZMod.val_one'' hd_ne1, Nat.cast_one, mul_one, zpow_neg, zpow_natCast, hε_j₁_neg1,
      inv_neg, inv_one, mul_neg, mul_one, ← sub_eq_add_neg] at h1
  have haq_eq_neg : a ^ q = -a := by
    have hadd1 : (1 + a ^ q) ^ (q + 1) = 1 + a + a ^ q + a ^ (q + 1) := by
      rw [pow_succ, ← hσ, map_add, map_one, hσ (a ^ q), pow_sq_eq_self hq a]; ring
    have hsub1 : (1 - a ^ q) ^ (q + 1) = 1 - a - a ^ q + a ^ (q + 1) := by
      rw [pow_succ, ← hσ, map_sub, map_one, hσ (a ^ q), pow_sq_eq_self hq a]; ring
    linear_combination (mul_eq_zero.mp (by linear_combination hquad0 - hquad1 - hadd1 + hsub1 :
      2 * (a + a ^ q) = 0)).resolve_left h2_ne
  have h1_sub_a_ne : 1 - a ≠ 0 := by
    have hnv1 := hnonvan (1 : ZMod d)
    rwa [ZMod.val_one'' hd_ne1, mul_one, hε_j₁_neg1, mul_neg, mul_one, ← sub_eq_add_neg] at hnv1
  have h1_sub_a : 1 - a = 1 + a ^ q := by rw [haq_eq_neg]; ring
  have h1_add_a : 1 + a = 1 - a ^ q := by rw [haq_eq_neg]; ring
  have h1_sub_a_pow : ((1 - a) / b) ^ (q + 1) = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb), h1_sub_a, hquad0]
  have h1_add_a_pow : ((1 + a) / (1 - a)) ^ (q + 1) = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h1_sub_a_ne), h1_add_a, h1_sub_a, hquad1, hquad0]
  obtain ⟨u, hu⟩ := exists_eps_pow_of_pow_eq_one hd_pos hε (by rw [← pow_mul, hmd, h1_sub_a_pow])
  obtain ⟨v, hv⟩ := exists_eps_pow_of_pow_eq_one hd_pos hε (by rw [← pow_mul, hmd, h1_add_a_pow])
  refine ⟨h2j₁_eq_d, mul_right_cancel₀ ha (by
    rw [← pow_succ, show q - 1 + 1 = q by omega, haq_eq_neg]; ring), h1_sub_a_pow, u, v, hu, hv,
    fun k ↦ ?_⟩
  have hα_val := hα_pow k
  rw [show 1 + a ^ q * ε ^ (-((j₁ : ℤ) * (k.val : ℤ))) = 1 - a * (-1 : E) ^ k.val by
    rw [haq_eq_neg, neg_mul, ← sub_eq_add_neg]; congr 2
    rw [zpow_neg, zpow_mul, zpow_natCast, zpow_natCast, hε_j₁_neg1, ← inv_pow, inv_neg, inv_one]
  ] at hα_val
  rw [hπ_eq k]; simp only [Int.cast_sub, Int.cast_natCast]
  by_cases hk_even : k.val % 2 = 0
  · rw [ite_eq_left hk_even, zero_mul, add_zero]
    rcases Nat.dvd_of_mod_eq_zero hk_even with ⟨m, hm⟩
    rw [hm, pow_mul, neg_one_sq, one_pow, mul_one, hu] at hα_val
    rw [ZMod.val_injective d (hε.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hα_val.symm)]; ring
  · rw [ite_eq_right hk_even, one_mul]
    rw [(Nat.not_even_iff_odd.mp fun hev ↦ hk_even (Nat.even_iff.mp hev)).neg_one_pow,
      mul_neg, mul_one, sub_neg_eq_add,
      show (1 + a) / b = ((1 - a) / b) * ((1 + a) / (1 - a)) by field_simp [hb, h1_sub_a_ne],
      mul_pow, hu, hv, mul_comm, ← zpow_natCast ε v.val, ← zpow_natCast ε u.val,
      ← zpow_add₀ hε_ne] at hα_val
    have hcast := zmod_eq_of_eps_pow_eq_zpow hd_pos hε (α k) _ hα_val.symm
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
    linear_combination hcast

/-- **Section 4.1, Case 2.1 ($\tau_k > 0$)**: if $\tau_k > 0$ for some $k$ in Case 2.1, then
$t_k = \tau_k = i_2 = (q + 1) / (2 d)$ ($2 d \mid q + 1$), and
$X^r (1 + a X^{j_1 (q^2 - 1) / d} + b X^{(2 j_2 + 1) (q^2 - 1) / (2 d)})$ permutes $E$ if and
only if $\gcd(r, (q^2 - 1) / (2 d)) = 1$ and
$x \mapsto x^r (1 + a x^{2 j_1} + b x^{2 j_2 + 1})^{(q^2 - 1) / (2 d)}$ permutes $\mu_{2 d}(E)$. -/
theorem trinomial_case2_1_tau_pos_iff {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (ε : E) (σ : E →+* E)
    {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ < (q + 1) / d)
    {a b lam_k : E} (k : ZMod d) {τ_k : ℕ} (hτ_pos : 0 < τ_k)
    (hLk : (C (1 + a * ε ^ (j₁ * k.val)) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂ : E[X]) ∈
      cosetPolyClass q d ε σ k i₂ τ_k lam_k)
    {r : ℕ} (hr : 0 < r) :
    τ_k = i₂ ∧ 2 * i₂ = (q + 1) / d ∧ 2 * d ∣ q + 1 ∧
      ((X ^ r * (1 + C a * X ^ (j₁ * ((q ^ 2 - 1) / d)) +
          C b * X ^ ((2 * j₂ + 1) * ((q ^ 2 - 1) / (2 * d))))).IsPermutation ↔
        Nat.Coprime r ((q ^ 2 - 1) / (2 * d)) ∧
          Set.BijOn
            (fun x : E ↦ x ^ r * (1 + a * x ^ (2 * j₁) + b * x ^ (2 * j₂ + 1)) ^
              ((q ^ 2 - 1) / (2 * d)))
            {x : E | x ^ (2 * d) = 1} {x : E | x ^ (2 * d) = 1}) := by
  have := hi₂_pos.ne'
  obtain ⟨hτ_eq, h2i₂, h2d⟩ := binomial_tau_pos_params hd ε σ k hi₂_lt hτ_pos hLk
  refine ⟨hτ_eq, h2i₂, h2d, ?_⟩
  let h : E[X] := 1 + C a * X ^ (2 * j₁) + C b * X ^ (2 * j₂ + 1)
  have hdiv_2d : (q ^ 2 - 1) / d = 2 * ((q ^ 2 - 1) / (2 * d)) := by
    have hq2 := two_le_of_natCard_eq_sq hq
    have hq_sq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    exact Nat.mul_right_cancel (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)) (by
      calc (q ^ 2 - 1) / d * d = q ^ 2 - 1 := Nat.div_mul_cancel (dvd_trans hd ⟨q - 1, hq_sq.symm⟩)
        _ = ((q ^ 2 - 1) / (2 * d)) * (2 * d) :=
            (Nat.div_mul_cancel (dvd_trans h2d ⟨q - 1, hq_sq.symm⟩)).symm
        _ = 2 * ((q ^ 2 - 1) / (2 * d)) * d := by ring)
  have hcomp : X ^ r * (1 + C a * X ^ (j₁ * ((q ^ 2 - 1) / d)) +
      C b * X ^ ((2 * j₂ + 1) * ((q ^ 2 - 1) / (2 * d)))) =
      X ^ r * h.comp (X ^ ((Nat.card E - 1) / (2 * d))) := by
    simp only [h, hq, hdiv_2d, add_comp, one_comp, mul_comp, C_comp, X_pow_comp, ← pow_mul,
      show j₁ * (2 * ((q ^ 2 - 1) / (2 * d))) = (q ^ 2 - 1) / (2 * d) * (2 * j₁) by ring,
      mul_comm ((2 * j₂ + 1))]
  rw [hcomp, isPermutation_X_pow_mul_comp_X_pow_div_iff hr
    (dvd_trans h2d (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)) h, hq]
  simp only [h, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]

/-- **Section 4.1, Case 2.2 (normalization $a = -1$)**: if $1 + a \varepsilon^{j_1 k_0} = 0$ for
some $k_0 \in \mathbb{Z} / d \mathbb{Z}$, choosing $\lambda \in \mu_{q + 1}(E)$ with
$\lambda^{(q + 1) / d} = \varepsilon^{k_0}$ rescales $h(X)$ to $h(\lambda X)$ with leading
binomial coefficient $-1$ while preserving permutation status of $X^r h(X^{q - 1})$. -/
theorem trinomial_case2_2_normalize {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    (r i₂ j₁ j₂ : ℕ) {a : E} (b : E) (k₀ : ZMod d) (hzero : 1 + a * ε ^ (j₁ * k₀.val) = 0) :
    ∃ lam : E, lam ≠ 0 ∧ lam ^ (q + 1) = 1 ∧ lam ^ ((q + 1) / d) = ε ^ k₀.val ∧
      (1 + C a * X ^ (j₁ * ((q + 1) / d)) + C b * X ^ (i₂ + j₂ * ((q + 1) / d))).comp
        (C lam * X) = 1 + C (-1 : E) * X ^ (j₁ * ((q + 1) / d)) +
          C (b * lam ^ i₂ * ε ^ (j₂ * k₀.val)) * X ^ (i₂ + j₂ * ((q + 1) / d)) ∧
      ((X ^ r * (1 + C a * X ^ (j₁ * ((q + 1) / d)) +
          C b * X ^ (i₂ + j₂ * ((q + 1) / d))).comp (X ^ (q - 1))).IsPermutation ↔
        (X ^ r * (1 + C (-1 : E) * X ^ (j₁ * ((q + 1) / d)) +
          C (b * lam ^ i₂ * ε ^ (j₂ * k₀.val)) *
            X ^ (i₂ + j₂ * ((q + 1) / d))).comp (X ^ (q - 1))).IsPermutation) := by
  have hdvd : q + 1 ∣ Nat.card E - 1 := add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hpos : 0 < Nat.card (cosetOfUnity (q + 1) d ε k₀) := by
    rw [natCard_cosetOfUnity hdvd hd hε k₀]
    exact Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hmd; omega
  obtain ⟨⟨lam, hlam⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  have ha_eq : a * ε ^ (j₁ * k₀.val) = -1 := eq_neg_of_add_eq_zero_right hzero
  let m := (q + 1) / d
  let h : E[X] := 1 + C a * X ^ (j₁ * m) + C b * X ^ (i₂ + j₂ * m)
  let h' : E[X] := 1 + C (-1 : E) * X ^ (j₁ * m) +
    C (b * lam ^ i₂ * ε ^ (j₂ * k₀.val)) * X ^ (i₂ + j₂ * m)
  have hh_comp : h.comp (C lam * X) = h' := by
    have hc1 : a * lam ^ (j₁ * m) = -1 := by
      rw [mul_comm j₁ m, pow_mul, hlam.2, ← pow_mul, mul_comm k₀.val j₁, ha_eq]
    have hc2 : b * lam ^ (i₂ + j₂ * m) = b * lam ^ i₂ * ε ^ (j₂ * k₀.val) := by
      rw [pow_add, mul_comm j₂ m, pow_mul, hlam.2, ← pow_mul, mul_comm k₀.val j₂, mul_assoc b]
    simp only [h, h', add_comp, one_comp, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, hc1, hc2]
  refine ⟨lam, fun h0 ↦ zero_notMem_pow_eq_one hdvd (h0 ▸ hlam.1), hlam.1, hlam.2, hh_comp, ?_⟩
  change (X ^ r * h.comp (X ^ (q - 1))).IsPermutation ↔
    (X ^ r * h'.comp (X ^ (q - 1))).IsPermutation
  rw [← hh_comp]; obtain ⟨μ, hμ_ne, hμ_pow⟩ := exists_pow_card_sub_one_div_eq hdvd hlam.1
  rw [natCard_sub_one_div_add_one_of_natCard_eq_sq hq] at hμ_pow
  have hμr_ne : μ ^ r ≠ 0 := pow_ne_zero r hμ_ne
  rw [Polynomial.isPermutation_iff, Polynomial.isPermutation_iff,
    show (fun x : E ↦ eval x (X ^ r * (h.comp (C lam * X)).comp (X ^ (q - 1)))) =
      (Equiv.mulLeft₀ (μ ^ r)⁻¹ (inv_ne_zero hμr_ne)) ∘
        (fun x : E ↦ eval x (X ^ r * h.comp (X ^ (q - 1)))) ∘ (Equiv.mulLeft₀ μ hμ_ne) from
      funext fun x ↦ by
        simp only [Function.comp_apply, Equiv.mulLeft₀_apply, eval_mul, eval_pow, eval_X,
          eval_comp, eval_C]
        rw [← hμ_pow, ← mul_pow, mul_pow μ x r, ← mul_assoc (μ ^ r)⁻¹, ← mul_assoc (μ ^ r)⁻¹,
          inv_mul_cancel₀ hμr_ne, one_mul],
    Function.Bijective.of_comp_iff' (Equiv.mulLeft₀ (μ ^ r)⁻¹ (inv_ne_zero hμr_ne)).bijective,
    Function.Bijective.of_comp_iff _ (Equiv.mulLeft₀ μ hμ_ne).bijective]

/-- **Lemma 4.2**: in Case 2.2 with $a = -1$, if $j_1 k \equiv 0 \pmod d$, then $\tau_k = 0$,
$e_k = r - 2 i_2$, and $\pi(k) = -2 j_2 k (q + 1) / d + \beta$
where $b^{(q^2 - 1) / d} = \varepsilon^\beta$. -/
theorem trinomial_case2_2_of_j1_mul_eq_zero {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q) (j₂ : ℕ) {b lam_k : E} (hb : b ≠ 0)
    (k : ZMod d) (π_k : ZMod d) {τ_k : ℕ} (hlam : lam_k ∈ cosetOfUnity (q + 1) d ε π_k)
    (hLk : (C (b * ε ^ (j₂ * k.val)) : E[X]) ∈ cosetPolyClass q d ε σ k 0 τ_k lam_k) :
    τ_k = 0 ∧ ∃ β : ZMod d, b ^ ((q ^ 2 - 1) / d) = ε ^ β.val ∧
      π_k = -2 * ((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + β := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'; have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  rcases hLk with ⟨_, hrange, hbody⟩
  have hτ0 : τ_k = 0 := by rcases hrange with rfl | ⟨hlo, hhi⟩; exacts [rfl, by omega]
  subst hτ0; rw [ite_eq_left rfl] at hbody; rcases hbody with ⟨_, _, hrev, _⟩
  rw [mapReverse_C, hσ, mul_pow, ← zpow_natCast ε (j₂ * k.val),
    eps_zpow_pow_q hd hε _, ← C_mul] at hrev
  have hcoeff := C_injective hrev; rw [zpow_natCast ε (j₂ * k.val)] at hcoeff
  have hlam_eq : lam_k = b ^ (q - 1) * ε ^ (-2 * ((j₂ : ℤ) * (k.val : ℤ))) := by
    apply mul_right_cancel₀ (mul_ne_zero hb (pow_ne_zero _ hε_ne))
    calc lam_k * (b * ε ^ (j₂ * k.val)) = b ^ q * ε ^ (-((j₂ * k.val : ℕ) : ℤ)) := hcoeff.symm
      _ = b ^ (q - 1) * ε ^ (-2 * ((j₂ : ℤ) * (k.val : ℤ))) * (b * ε ^ (j₂ * k.val)) := by
          rw [mul_assoc (b ^ (q - 1)), mul_left_comm _ b, ← mul_assoc (b ^ (q - 1)), ← pow_succ,
            show q - 1 + 1 = q by omega, ← zpow_natCast ε (j₂ * k.val), ← zpow_add₀ hε_ne]
          congr 2; push_cast; ring
  obtain ⟨β, hβ⟩ :=
    exists_eps_pow_of_pow_eq_one hd_pos hε (pow_card_sub_one_div_pow_eq_one hq hd hb)
  refine ⟨rfl, β, hβ, ?_⟩
  have hstep : ε ^ π_k.val = ε ^ β.val * (ε ^ (2 * j₂ * k.val * ((q + 1) / d)))⁻¹ := by
    rw [← hlam.2, hlam_eq, mul_pow, ← pow_mul, q_sub_one_mul_div_eq hq2 hd, hβ,
      ← zpow_natCast ε (2 * j₂ * k.val * ((q + 1) / d)), ← zpow_neg,
      ← zpow_natCast (ε ^ _) ((q + 1) / d), ← zpow_mul]
    congr 2; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [zmod_of_eps_pow_eq_zpow_sub hd_pos hε π_k _ _ hstep]; simp [Nat.cast_mul]; ring

/-- **Section 4.1, Case 2.2 ($\tau_k > 0$ when $j_1 k \not\equiv 0 \pmod d$)**: if $\tau_k > 0$
for some $k$ with $j_1 k \not\equiv 0 \pmod d$, then $t_k = \tau_k = i_2 = (q + 1) / (2 d)$ and
$2 d \mid q + 1$, giving the same permutation criterion as Case 2.1. -/
theorem trinomial_case2_2_tau_pos_iff {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (ε : E) (σ : E →+* E)
    {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂) (hi₂_lt : i₂ < (q + 1) / d)
    {b lam_k : E} (k : ZMod d) {τ_k : ℕ} (hτ_pos : 0 < τ_k)
    (hLk : (C (1 - ε ^ (j₁ * k.val)) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂ : E[X]) ∈
      cosetPolyClass q d ε σ k i₂ τ_k lam_k) {r : ℕ} (hr : 0 < r) :
    τ_k = i₂ ∧ 2 * i₂ = (q + 1) / d ∧ 2 * d ∣ q + 1 ∧
      ((X ^ r * (1 + C (-1 : E) * X ^ (j₁ * ((q ^ 2 - 1) / d)) +
          C b * X ^ ((2 * j₂ + 1) * ((q ^ 2 - 1) / (2 * d))))).IsPermutation ↔
        Nat.Coprime r ((q ^ 2 - 1) / (2 * d)) ∧ Set.BijOn
          (fun x : E ↦ x ^ r * (1 + (-1 : E) * x ^ (2 * j₁) + b * x ^ (2 * j₂ + 1)) ^
            ((q ^ 2 - 1) / (2 * d))) {x : E | x ^ (2 * d) = 1} {x : E | x ^ (2 * d) = 1}) :=
  trinomial_case2_1_tau_pos_iff hq hd ε σ hi₂_pos hi₂_lt k hτ_pos
    (by simpa only [sub_eq_add_neg, neg_one_mul] using hLk) hr

private lemma case2_2_coeff_rel_of_not_dvd {E : Type*} [Field E] {q d : ℕ} {ε : E} {σ : E →+* E}
    (hσ : ∀ x : E, σ x = x ^ q) {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂) {b : E} {lam : ZMod d → E}
    (hLk : ∀ k : ZMod d,
      (if d ∣ j₁ * k.val then (C (b * ε ^ (j₂ * k.val)) : E[X])
        else C (1 - ε ^ (j₁ * k.val)) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂) ∈
          cosetPolyClass q d ε σ k (if d ∣ j₁ * k.val then 0 else i₂) 0 (lam k))
    {k : ZMod d} (hndvd : ¬ d ∣ j₁ * k.val) :
    (1 - ε ^ (j₁ * k.val)) ^ q = lam k * (b * ε ^ (j₂ * k.val)) := by
  have hLk' := hLk k; rw [ite_eq_right hndvd, ite_eq_right hndvd] at hLk'
  exact binomial_tau_zero_coeff_rel hσ hi₂_pos k hLk'

/-- **Lemma 4.3 (order bound)**: in Case 2.2 with $a = -1$, if $\tau_k = 0$ for all
$k \in \mathbb{Z} / d \mathbb{Z}$, then $o(\varepsilon^{j_1}) = 2$ or $3$. -/
theorem trinomial_case2_2_order_two_or_three {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂) (hj₁_pos : 0 < j₁) (hj₁_lt : j₁ < d)
    {b : E} {lam : ZMod d → E} {π : ZMod d → ZMod d}
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k : ZMod d,
      (if d ∣ j₁ * k.val then (C (b * ε ^ (j₂ * k.val)) : E[X])
        else C (1 - ε ^ (j₁ * k.val)) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂) ∈
          cosetPolyClass q d ε σ k (if d ∣ j₁ * k.val then 0 else i₂) 0 (lam k)) :
    orderOf (ε ^ j₁) = 2 ∨ orderOf (ε ^ j₁) = 3 := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'
  let P : E[X] := X ^ 2 + C (b ^ (q + 1) - 2) * X + 1
  have hP_monic : P.Monic := by dsimp only [P]; monicity!
  have hP_deg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
  have hroot_k (k : ZMod d) (hndvd : ¬ d ∣ j₁ * k.val) : ε ^ (j₁ * k.val) ∈ P.roots := by
    rw [mem_roots hP_monic.ne_zero, IsRoot.def]
    have hx_ne : ε ^ (j₁ * k.val) ≠ 0 := pow_ne_zero _ hε_ne
    have hpow_q : (1 - ε ^ (j₁ * k.val)) ^ q = 1 - (ε ^ (j₁ * k.val))⁻¹ := by
      rw [← hσ, map_sub, map_one, hσ (ε ^ (j₁ * k.val)), ← zpow_natCast ε (j₁ * k.val),
        eps_zpow_pow_q hd hε _, zpow_neg, zpow_natCast]
    have hmul_pow : (lam k * (b * ε ^ (j₂ * k.val))) ^ (q + 1) = b ^ (q + 1) := by
      rw [mul_pow, mul_pow, (hlam k).1, one_mul, ← pow_mul, mul_comm (j₂ * k.val), pow_mul,
        eps_pow_add_one hd hε, one_pow, mul_one]
    have hcoeff := case2_2_coeff_rel_of_not_dvd hσ hi₂_pos hLk hndvd
    generalize ε ^ (j₁ * k.val) = x at hx_ne hpow_q hcoeff ⊢
    have hq1 : (1 - x) * (1 - x⁻¹) = b ^ (q + 1) := by
      rwa [← hcoeff, pow_succ ((1 - x) ^ q) q, pow_sq_eq_self hq, hpow_q] at hmul_pow
    simp only [P, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    calc x ^ 2 + (b ^ (q + 1) - 2) * x + 1
        = x ^ 2 + ((1 - x) * (1 - x⁻¹) - 2) * x + 1 := by rw [hq1]
      _ = (x - 1) * (x * x⁻¹ - 1) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hx_ne, sub_self, mul_zero]
  let S : Finset E := (Finset.univ : Finset (ZMod d)).image fun k : ZMod d ↦ ε ^ (j₁ * k.val)
  have hS_card : S.card ≤ 3 := (Finset.card_le_card (t := insert 1 P.roots.toFinset)
    fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_insert]
      by_cases hdvd_k : d ∣ j₁ * k.val
      · rcases hdvd_k with ⟨c, hc⟩; left; rw [hc, pow_mul, hε.pow_eq_one, one_pow]
      · right; exact Multiset.mem_toFinset.mpr (hroot_k k hdvd_k)).trans
    ((Finset.card_insert_le _ _).trans (by
      have := (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hP_deg.le); omega))
  set ω := ε ^ j₁
  have hω_pow_d : ω ^ d = 1 := by
    dsimp only [ω]; rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
  have hord_pos : 0 < orderOf ω :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd_pos, hω_pow_d⟩).orderOf_pos
  have hord_ne1 : orderOf ω ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd hj₁_pos (hε.dvd_of_pow_eq_one j₁ (orderOf_eq_one_iff.mp h1)); omega
  have hord_le : orderOf ω ≤ 3 := by
    rw [← Finset.card_range (orderOf ω), ← Finset.card_image_of_injOn
      (by simpa [Finset.coe_range] using pow_injOn_Iio_orderOf (x := ω))]
    refine (Finset.card_le_card fun x hx ↦ ?_).trans hS_card
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi_lt : i < d :=
      (Finset.mem_range.mp hi).trans_le (Nat.le_of_dvd hd_pos (orderOf_dvd_of_pow_eq_one hω_pow_d))
    exact Finset.mem_image.mpr ⟨(i : ZMod d), Finset.mem_univ _,
      by rw [ZMod.val_natCast_of_lt hi_lt, pow_mul]⟩
  omega

/-- **Lemma 4.3 (i)**: in Case 2.2 with $a = -1$ and $\tau_k = 0$ for all $k$, if
$o(\varepsilon^{j_1}) = 2$, then $2 \mid d$, $j_1 k \equiv 0 \pmod d \iff k \equiv 0 \pmod 2$,
$(2 / b)^{(q + 1) / d} = \varepsilon^\theta$, and $\pi(k) = -2 j_2 k (q + 1) / d + 2\theta$ for
even $k$ and $\pi(k) = -j_2 k (q + 1) / d + \theta$ for odd $k$. -/
theorem trinomial_case2_2_order_two {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q) {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂)
    {b : E} (hb : b ≠ 0) {lam : ZMod d → E} {π : ZMod d → ZMod d}
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k : ZMod d,
      (if d ∣ j₁ * k.val then (C (b * ε ^ (j₂ * k.val)) : E[X])
        else C (1 - ε ^ (j₁ * k.val)) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂) ∈
          cosetPolyClass q d ε σ k (if d ∣ j₁ * k.val then 0 else i₂) 0 (lam k))
    (hord2 : orderOf (ε ^ j₁) = 2) :
    2 ∣ d ∧ (∀ k : ZMod d, (d ∣ j₁ * k.val ↔ k.val % 2 = 0)) ∧
      ∃ θ : ZMod d, ((2 : E) / b) ^ ((q + 1) / d) = ε ^ θ.val ∧ ∀ k : ZMod d,
        π k =
          if k.val % 2 = 0 then
            -2 * ((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + 2 * θ
          else
            -((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + θ := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'; have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd; set ω := ε ^ j₁
  have hω_pow_d : ω ^ d = 1 := by
    dsimp only [ω]; rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
  have h2d : 2 ∣ d := hord2 ▸ orderOf_dvd_of_pow_eq_one hω_pow_d
  have hd_ne1 : d ≠ 1 := fun h1 ↦ by rw [h1] at h2d; omega
  have hω_ne1 : ω ≠ 1 := fun h1 ↦ by have := orderOf_eq_one_iff.mpr h1; omega
  have hω_neg1 : ω = -1 := by
    linear_combination (mul_eq_zero.mp (by
      linear_combination (by rw [← hord2, pow_orderOf_eq_one] : ω ^ 2 = 1) :
        (ω - 1) * (ω + 1) = 0)).resolve_left (sub_ne_zero.mpr hω_ne1)
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_odd_card hq (odd_of_even_dvd_add_one hd h2d)
  have hdvd_iff (k : ZMod d) : d ∣ j₁ * k.val ↔ k.val % 2 = 0 := by
    rw [dvd_mul_val_iff_pow_eq_one hε j₁ k, show ε ^ j₁ = ω from rfl, hω_neg1]
    by_cases hmod : k.val % 2 = 0
    · simp only [hmod, iff_true]; rcases Nat.dvd_of_mod_eq_zero hmod with ⟨m, hm⟩
      rw [hm, pow_mul, neg_one_sq, one_pow]
    · simp only [hmod, iff_false,
        (Nat.not_even_iff_odd.mp fun hev ↦ hmod (Nat.even_iff.mp hev)).neg_one_pow]
      exact fun hneg1 ↦ h2_ne (by linear_combination -hneg1)
  have hodd_k_formula (k : ZMod d) (hk_odd : k.val % 2 ≠ 0) :
      ((2 : E) / b) ^ (q + 1) = 1 ∧
        ∀ θ : ZMod d, ((2 : E) / b) ^ ((q + 1) / d) = ε ^ θ.val →
          π k = -((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + θ := by
    have hci₂ := case2_2_coeff_rel_of_not_dvd hσ hi₂_pos hLk fun h ↦ hk_odd ((hdvd_iff k).mp h)
    have h1_sub : 1 - ε ^ (j₁ * k.val) = 2 := by
      rw [pow_mul, show ε ^ j₁ = ω from rfl, hω_neg1,
        (Nat.not_even_iff_odd.mp fun hev ↦ hk_odd (Nat.even_iff.mp hev)).neg_one_pow]; ring
    rw [h1_sub, ← hσ, show (2 : E) = ((2 : ℕ) : E) by norm_num, map_natCast, Nat.cast_ofNat] at hci₂
    have hlam_eq : lam k = ((2 : E) / b) * (ε ^ (j₂ * k.val))⁻¹ := by
      rw [div_eq_mul_inv, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hε_ne), eq_mul_inv_iff_mul_eq₀ hb]
      linear_combination -hci₂
    refine ⟨by
      have h1 := (hlam k).1
      rwa [hlam_eq, mul_pow, inv_pow, ← pow_mul, mul_comm (j₂ * k.val), pow_mul,
        eps_pow_add_one hd hε, one_pow, inv_one, mul_one] at h1, fun θ hθ ↦ ?_⟩
    have hlam_m := (hlam k).2; rw [hlam_eq, mul_pow, hθ, inv_pow, ← pow_mul] at hlam_m
    rw [zmod_of_eps_pow_eq_zpow_sub hd_pos hε (π k) _ _ hlam_m.symm]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]; ring
  obtain ⟨h2b_pow, _⟩ := hodd_k_formula (1 : ZMod d) (by rw [ZMod.val_one'' hd_ne1]; decide)
  obtain ⟨θ, hθ⟩ := exists_eps_pow_of_pow_eq_one hd_pos hε (by rw [← pow_mul, hmd, h2b_pow])
  refine ⟨h2d, hdvd_iff, θ, hθ, fun k ↦ ?_⟩
  by_cases hmod : k.val % 2 = 0
  · rw [ite_eq_left hmod]; have hdvd_k : d ∣ j₁ * k.val := (hdvd_iff k).mpr hmod
    have hLk' := hLk k; rw [ite_eq_left hdvd_k, ite_eq_left hdvd_k] at hLk'
    obtain ⟨_, β, hβ, hπ_even⟩ :=
      trinomial_case2_2_of_j1_mul_eq_zero hq hd hε hσ j₂ hb k (π k) (hlam k) hLk'
    have h2q1 : (2 : E) ^ (q - 1) = 1 := mul_right_cancel₀ h2_ne (by
      rw [← pow_succ, show q - 1 + 1 = q by omega, one_mul, ← hσ,
        show (2 : E) = ((2 : ℕ) : E) by norm_num, map_natCast, Nat.cast_ofNat])
    have hθ_q : (ε ^ θ.val) ^ (q - 1) = (ε ^ β.val)⁻¹ := by
      rw [← hθ, ← pow_mul, mul_comm ((q + 1) / d), pow_mul ((2 : E) / b) (q - 1) ((q + 1) / d),
        div_pow, h2q1, one_div, inv_pow, ← pow_mul b (q - 1) ((q + 1) / d),
        q_sub_one_mul_div_eq hq2 hd, hβ]
    rw [eps_pow_sub_one_eq_zpow hq hd hε θ, ← zpow_natCast ε β.val, ← zpow_neg] at hθ_q
    have hcast := (eps_zpow_eq_iff hd_pos hε (-2 * (θ.val : ℤ)) (-(β.val : ℤ))).mp hθ_q
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val] at hcast
    rw [hπ_even]; linear_combination hcast
  · rw [ite_eq_right hmod]; exact (hodd_k_formula k hmod).2 θ hθ

/-- **Lemma 4.3 (ii)**: in Case 2.2 with $a = -1$ and $\tau_k = 0$ for all $k$, if
$o(\varepsilon^{j_1}) = 3$, then $3 \mid d$, $j_1 k \equiv 0 \pmod d \iff k \equiv 0 \pmod 3$,
and with $((1 - \varepsilon^{j_1}) / b)^{(q + 1) / d} = \varepsilon^\eta$ (using
$(1 - \omega^k)^q = 1 - \omega^{-k}$),
$\pi(k) = -(2 j_2 k + j_1) (q + 1) / d + 2\eta + (q + 1) / \gcd(2, d)$ for $k \equiv 0 \pmod 3$,
$\pi(k) = -(j_2 k + j_1) (q + 1) / d + \eta + (q + 1) / \gcd(2, d)$ for $k \equiv 1 \pmod 3$, and
$\pi(k) = -j_2 k (q + 1) / d + \eta$ for $k \equiv 2 \pmod 3$. -/
theorem trinomial_case2_2_order_three {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q) {i₂ j₁ j₂ : ℕ} (hi₂_pos : 0 < i₂)
    {b : E} (hb : b ≠ 0) {lam : ZMod d → E} {π : ZMod d → ZMod d}
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k : ZMod d,
      (if d ∣ j₁ * k.val then (C (b * ε ^ (j₂ * k.val)) : E[X])
        else C (1 - ε ^ (j₁ * k.val)) + C (b * ε ^ (j₂ * k.val)) * X ^ i₂) ∈
          cosetPolyClass q d ε σ k (if d ∣ j₁ * k.val then 0 else i₂) 0 (lam k))
    (hord3 : orderOf (ε ^ j₁) = 3) :
    3 ∣ d ∧ (∀ k : ZMod d, (d ∣ j₁ * k.val ↔ k.val % 3 = 0)) ∧
      ∃ η : ZMod d, ((1 - ε ^ j₁) / b) ^ ((q + 1) / d) = ε ^ η.val ∧ ∀ k : ZMod d,
        π k =
          if k.val % 3 = 0 then
            -(2 * (j₂ : ZMod d) * k + (j₁ : ZMod d)) * (((q + 1) / d : ℕ) : ZMod d) +
              2 * η + (((q + 1) / Nat.gcd 2 d : ℕ) : ZMod d)
          else if k.val % 3 = 1 then
            -((j₂ : ZMod d) * k + (j₁ : ZMod d)) * (((q + 1) / d : ℕ) : ZMod d) +
              η + (((q + 1) / Nat.gcd 2 d : ℕ) : ZMod d)
          else
            -((j₂ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + η := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'; have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd; set ω := ε ^ j₁
  have hω_pow_d : ω ^ d = 1 := by
    dsimp only [ω]; rw [← pow_mul, mul_comm, pow_mul, hε.pow_eq_one, one_pow]
  have h3d : 3 ∣ d := hord3 ▸ orderOf_dvd_of_pow_eq_one hω_pow_d
  have hω_cube : ω ^ 3 = 1 := by rw [← hord3, pow_orderOf_eq_one]
  have hω_ne1 : ω ≠ 1 := fun h1 ↦ by have := orderOf_eq_one_iff.mpr h1; omega
  have hω_sq_ne1 : ω ^ 2 ≠ 1 := fun h1 ↦ by
    have := orderOf_le_of_pow_eq_one (by decide : 0 < 2) h1; omega
  have hω_ne0 : ω ≠ 0 := pow_ne_zero _ hε_ne
  have hω_inv : ω ^ 2 = ω⁻¹ :=
    mul_right_cancel₀ hω_ne0 (by rw [← pow_succ, hω_cube, inv_mul_cancel₀ hω_ne0])
  have hωq : ω ^ q = ω⁻¹ := by
    dsimp only [ω]; rw [← zpow_natCast ε j₁, eps_zpow_pow_q hd hε, zpow_neg, zpow_natCast]
  have hmod_pow (k : ZMod d) : ω ^ k.val = ω ^ (k.val % 3) := by
    conv_lhs => rw [← Nat.div_add_mod k.val 3, pow_add, pow_mul, hω_cube, one_pow, one_mul]
  have hdvd_iff (k : ZMod d) : d ∣ j₁ * k.val ↔ k.val % 3 = 0 := by
    rw [dvd_mul_val_iff_pow_eq_one hε j₁ k, show ε ^ j₁ = ω from rfl, hmod_pow]
    have hlt3 : k.val % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases hrem : k.val % 3 <;> simp [hω_ne1, hω_sq_ne1]
  have hd_ne1 : d ≠ 1 := fun h1 ↦ by rw [h1] at h3d; omega
  have hneg1_pow_div := neg_one_pow_div_eq_eps hq hd hε
  have h1_sub_inv : 1 - ω⁻¹ = -ω⁻¹ * (1 - ω) := by
    calc 1 - ω⁻¹ = ω * ω⁻¹ - ω⁻¹ := by rw [mul_inv_cancel₀ hω_ne0]
      _ = -ω⁻¹ * (1 - ω) := by ring
  have hnon_zero_k (k : ZMod d) (hndvd : ¬ d ∣ j₁ * k.val) :
      lam k = (1 - ω ^ k.val) ^ q / (b * ε ^ (j₂ * k.val)) ∧ ((1 - ω) / b) ^ (q + 1) = 1 := by
    have hlam_eq : lam k = (1 - ω ^ k.val) ^ q / (b * ε ^ (j₂ * k.val)) := by
      rw [eq_div_iff (mul_ne_zero hb (pow_ne_zero _ hε_ne))]; dsimp only [ω]
      rw [← pow_mul]; exact (case2_2_coeff_rel_of_not_dvd hσ hi₂_pos hLk hndvd).symm
    refine ⟨hlam_eq, ?_⟩; have h1 := (hlam k).1
    have hq1_j₂ : (ε ^ (j₂ * k.val)) ^ (q + 1) = 1 := by
      rw [← pow_mul, mul_comm (j₂ * k.val), pow_mul, eps_pow_add_one hd hε, one_pow]
    rw [hlam_eq, div_pow, mul_pow, hq1_j₂, mul_one, div_eq_one_iff_eq (pow_ne_zero _ hb),
      ← pow_mul, mul_comm q, pow_mul, pow_succ (1 - ω ^ k.val) q, mul_pow,
      pow_sq_eq_self hq (1 - ω ^ k.val), mul_comm, ← pow_succ, hmod_pow] at h1
    have hlt3 : k.val % 3 < 3 := Nat.mod_lt _ (by decide)
    have hrem_ne0 : k.val % 3 ≠ 0 := fun hz ↦ hndvd ((hdvd_iff k).mpr hz)
    interval_cases hrem : k.val % 3
    · exact absurd rfl hrem_ne0
    · rw [pow_one] at h1; rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)]
    · rw [hω_inv, h1_sub_inv, mul_pow, neg_eq_neg_one_mul, mul_pow, inv_pow, ← pow_mul ε,
        mul_comm j₁, pow_mul ε (q + 1), eps_pow_add_one hd hε, one_pow, inv_one,
        mul_one, mul_comm, neg_one_pow_add_one hq, mul_one] at h1
      rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)]
  obtain ⟨_, h1b_pow⟩ := hnon_zero_k (1 : ZMod d) (by rw [hdvd_iff, ZMod.val_one'' hd_ne1]; decide)
  obtain ⟨η, hη⟩ := exists_eps_pow_of_pow_eq_one hd_pos hε (by rw [← pow_mul, hmd, h1b_pow])
  refine ⟨h3d, hdvd_iff, η, hη, fun k ↦ ?_⟩
  have hlt3 : k.val % 3 < 3 := Nat.mod_lt _ (by decide)
  by_cases hrem0 : k.val % 3 = 0
  · rw [ite_eq_left hrem0]; have hdvd_k : d ∣ j₁ * k.val := (hdvd_iff k).mpr hrem0
    have hLk' := hLk k; rw [ite_eq_left hdvd_k, ite_eq_left hdvd_k] at hLk'
    obtain ⟨_, β, hβ, hπ_eq⟩ :=
      trinomial_case2_2_of_j1_mul_eq_zero hq hd hε hσ j₂ hb k (π k) (hlam k) hLk'
    have h1_sub_ω_q : (1 - ω) ^ (q - 1) = -ω⁻¹ := mul_right_cancel₀ (sub_ne_zero.mpr hω_ne1.symm)
      (by rw [← pow_succ, show q - 1 + 1 = q by omega, ← hσ, map_sub, map_one, hσ ω, hωq,
        h1_sub_inv])
    have hη_q1 : (ε ^ η.val) ^ (q - 1) =
        (ε ^ β.val)⁻¹ * (-1 : E) ^ ((q + 1) / d) * (ε ^ j₁)⁻¹ ^ ((q + 1) / d) := by
      rw [← hη, ← pow_mul, mul_comm ((q + 1) / d), pow_mul ((1 - ω) / b) (q - 1) ((q + 1) / d),
        div_pow, h1_sub_ω_q, div_eq_mul_inv, mul_pow (-ω⁻¹), neg_eq_neg_one_mul, mul_pow (-1 : E),
        inv_pow (b ^ _), ← pow_mul b, q_sub_one_mul_div_eq hq2 hd, hβ]; ring
    rw [eps_pow_sub_one_eq_zpow hq hd hε η, hneg1_pow_div, ← zpow_natCast ε β.val, ← zpow_neg,
      ← zpow_natCast ε ((q + 1) / Nat.gcd 2 d), ← zpow_natCast ε j₁, ← zpow_neg,
      ← zpow_natCast (ε ^ _) ((q + 1) / d), ← zpow_mul, ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne]
      at hη_q1
    have hcast := (eps_zpow_eq_iff hd_pos hε (-2 * (η.val : ℤ))
      (-(β.val : ℤ) + (((q + 1) / Nat.gcd 2 d : ℕ) : ℤ) +
        -(j₁ : ℤ) * (((q + 1) / d : ℕ) : ℤ))).mp hη_q1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val] at hcast
    rw [hπ_eq]; linear_combination hcast
  · rw [ite_eq_right hrem0]; obtain ⟨hlam_eq, _⟩ := hnon_zero_k k fun h ↦ hrem0 ((hdvd_iff k).mp h)
    have hlam_m := (hlam k).2; rw [hlam_eq, div_pow, mul_pow] at hlam_m
    have hη_split := hη; rw [div_pow, div_eq_mul_inv] at hη_split
    by_cases hrem1 : k.val % 3 = 1
    · rw [ite_eq_left hrem1]
      rw [hmod_pow, hrem1, pow_one,
        show (1 - ω) ^ q = (1 - ω) * (-ω⁻¹) by
          rw [← hσ, map_sub, map_one, hσ ω, hωq, h1_sub_inv]; ring, mul_pow] at hlam_m
      have hpow_z : ε ^ (π k).val = ε ^ ((η.val : ℤ) + (((q + 1) / Nat.gcd 2 d : ℕ) : ℤ) -
            (j₁ : ℤ) * (((q + 1) / d : ℕ) : ℤ) -
            (j₂ : ℤ) * (k.val : ℤ) * (((q + 1) / d : ℕ) : ℤ)) := by
        dsimp only [ω] at hlam_m
        rw [← hlam_m, div_eq_mul_inv, mul_inv, neg_eq_neg_one_mul, mul_pow, inv_pow,
          ← pow_mul ε, ← pow_mul ε, hneg1_pow_div]
        have hre : (1 - ε ^ j₁) ^ ((q + 1) / d) * (ε ^ ((q + 1) / Nat.gcd 2 d) *
            (ε ^ (j₁ * ((q + 1) / d)))⁻¹) * ((b ^ ((q + 1) / d))⁻¹ *
            (ε ^ (j₂ * k.val * ((q + 1) / d)))⁻¹) = ((1 - ε ^ j₁) ^ ((q + 1) / d) *
            (b ^ ((q + 1) / d))⁻¹) * ε ^ ((q + 1) / Nat.gcd 2 d) *
            (ε ^ (j₁ * ((q + 1) / d)))⁻¹ * (ε ^ (j₂ * k.val * ((q + 1) / d)))⁻¹ := by ring
        rw [hre, hη_split, ← zpow_natCast ε η.val, ← zpow_natCast ε ((q + 1) / Nat.gcd 2 d),
          ← zpow_natCast ε (j₁ * ((q + 1) / d)), ← zpow_neg, ← zpow_natCast ε (j₂ * k.val * _),
          ← zpow_neg, ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne]; congr 1
      refine (zmod_eq_of_eps_pow_eq_zpow hd_pos hε (π k) _ hpow_z).trans ?_
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val]; ring
    · rw [ite_eq_right hrem1]
      rw [hmod_pow, show k.val % 3 = 2 by omega, hω_inv,
        show (1 - ω⁻¹) ^ q = 1 - ω by rw [← hσ, map_sub, map_one, map_inv₀, hσ ω, hωq, inv_inv]]
        at hlam_m
      have hpow_z : ε ^ (π k).val =
          ε ^ ((η.val : ℤ) - (j₂ : ℤ) * (k.val : ℤ) * (((q + 1) / d : ℕ) : ℤ)) := by
        rw [← hlam_m, div_eq_mul_inv, mul_inv, ← mul_assoc, hη_split, ← pow_mul ε,
          ← zpow_natCast ε η.val, ← zpow_natCast ε (j₂ * k.val * ((q + 1) / d)),
          ← zpow_neg, ← zpow_add₀ hε_ne]; congr 1
      refine (zmod_eq_of_eps_pow_eq_zpow hd_pos hε (π k) _ hpow_z).trans ?_
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; ring

end TrinomialCase2

/-! ### 3. Case 3 ($0 < i_1 < i_2 < (q + 1) / d$) -/

section TrinomialCase3

/-- **Lemma 4.5**: in Case 3 ($0 < i_1 < i_2 < (q + 1) / d$), if
$\tau_k \in [(q + 1) / d - t_k, t_k]$ (i.e. $\tau_k > 0$), then precisely one of two regimes
holds:
(i) $t_k = \tau_k = i_2$, $i_1 + i_2 = (q + 1) / d$,
$a = b^q \varepsilon^{-(j_1 + j_2 + 1) k}$, $e_k = r$, and $\pi(k) = 0$; or
(ii) $\tau_k = (q + 1) / d - i_2$, $2 i_2 - i_1 = (q + 1) / d$ (so when $i_2 = i_1 + 1$ and
$i_1 = 1$, $i_2 = ((q + 1) / d + 1) / 2$), $a = b^{1 - q} \varepsilon^{(2 j_2 - j_1 + 1) k}$,
$b^{(q^2 - 1) / d} = \varepsilon^\beta$, $e_k = r - 1$, and
$\pi(k) = -(2 j_2 + 1) k (q + 1) / d + \beta$. -/
theorem trinomial_case3_tau_pos {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q) {i₁ i₂ j₁ j₂ : ℕ} (hi₁_pos : 0 < i₁)
    (hi₁_lt_i₂ : i₁ < i₂) (hi₂_lt : i₂ < (q + 1) / d) {a b lam_k : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (k π_k : ZMod d) {τ_k : ℕ} (hτ_pos : 0 < τ_k) (hlam : lam_k ∈ cosetOfUnity (q + 1) d ε π_k)
    (hLk : (1 + C (a * ε ^ (j₁ * k.val)) * X ^ i₁ + C (b * ε ^ (j₂ * k.val)) * X ^ i₂ : E[X]) ∈
      cosetPolyClass q d ε σ k i₂ τ_k lam_k) :
    (τ_k = i₂ ∧ i₁ + i₂ = (q + 1) / d ∧
        a = b ^ q * ε ^ (-(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k.val : ℤ))) ∧ π_k = 0) ∨
      (τ_k = (q + 1) / d - i₂ ∧ 2 * i₂ - i₁ = (q + 1) / d ∧
        a = b ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k.val : ℤ)) ∧
        ∃ β : ZMod d, b ^ ((q ^ 2 - 1) / d) = ε ^ β.val ∧
          π_k = -(2 * (j₂ : ZMod d) + 1) * k * (((q + 1) / d : ℕ) : ZMod d) + β) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q); have : NeZero d := ⟨hd_pos.ne'⟩
  have hε_ne : ε ≠ 0 := hε.ne_zero hd_pos.ne'; have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  rcases trinomial_tau_pos_params ε σ k hi₁_pos hi₁_lt_i₂ hi₂_lt
    (mul_ne_zero ha (pow_ne_zero _ hε_ne)) hτ_pos hLk with
    ⟨hτ_eq, hsum, hlam1, hrel⟩ | ⟨hτ_eq, hdiff, hlam_eq, hrel⟩
  · left; rw [hσ, mul_pow, ← zpow_natCast ε (j₂ * k.val), eps_zpow_pow_q hd hε _] at hrel
    refine ⟨hτ_eq, hsum, ?_, ?_⟩
    · apply mul_right_cancel₀ (pow_ne_zero (j₁ * k.val) hε_ne)
      rw [mul_assoc (b ^ q), ← zpow_natCast ε (j₁ * k.val), ← zpow_add₀ hε_ne,
        show -(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k.val : ℤ)) + ((j₁ * k.val : ℕ) : ℤ) =
          -(k.val : ℤ) + -((j₂ * k.val : ℕ) : ℤ) by push_cast; ring,
        zpow_add₀ hε_ne, mul_left_comm (b ^ q), hrel, zpow_neg, zpow_natCast, zpow_natCast,
        ← mul_assoc (ε ^ k.val)⁻¹, inv_mul_cancel₀ (pow_ne_zero _ hε_ne), one_mul]
    · have h1 := hlam.2; rw [hlam1, one_pow] at h1
      exact ZMod.val_injective d
        (hε.pow_inj (ZMod.val_lt _) (by simpa using hd_pos) (by simpa using h1.symm))
  · right; rw [hσ] at hlam_eq
    rw [hσ, hlam_eq, mul_pow, mul_pow, ← zpow_natCast ε (j₂ * k.val), ← zpow_natCast ε (j₁ * k.val),
      eps_zpow_pow_q hd hε _, eps_zpow_pow_q hd hε _] at hrel
    have haq_eq : a ^ q * ε ^ (-((j₁ * k.val : ℕ) : ℤ)) =
        b ^ (q - 1) * ε ^ (-((2 * (j₂ : ℤ) + 1) * (k.val : ℤ))) := by
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ hε_ne))
        (pow_ne_zero k.val hε_ne))
      rw [show a ^ q * ε ^ (-((j₁ * k.val : ℕ) : ℤ)) * (b * ε ^ (j₂ * k.val) * ε ^ k.val) =
          a ^ q * ε ^ (-((j₁ * k.val : ℕ) : ℤ)) * ε ^ k.val * (b * ε ^ (j₂ * k.val)) by ring,
        ← zpow_natCast ε (j₂ * k.val), ← hrel, ← zpow_natCast ε k.val,
        show b ^ (q - 1) * ε ^ (-((2 * (j₂ : ℤ) + 1) * (k.val : ℤ))) *
            (b * ε ^ ((j₂ * k.val : ℕ) : ℤ) * ε ^ (k.val : ℤ)) =
          (b ^ (q - 1) * b) * (ε ^ (-((2 * (j₂ : ℤ) + 1) * (k.val : ℤ))) *
            ε ^ ((j₂ * k.val : ℕ) : ℤ) * ε ^ (k.val : ℤ)) by ring,
        ← pow_succ, show q - 1 + 1 = q by omega, ← zpow_add₀ hε_ne, ← zpow_add₀ hε_ne]
      congr 2; push_cast; ring
    have haq_q := congrArg (fun z : E ↦ z ^ q) haq_eq
    rw [mul_pow, pow_sq_eq_self hq a, eps_zpow_pow_q hd hε _, neg_neg, zpow_natCast,
      mul_pow, ← pow_mul b (q - 1) q, mul_comm (q - 1) q, pow_mul b q (q - 1),
      eps_zpow_pow_q hd hε _, neg_neg] at haq_q
    have hbq_sub : (b ^ q) ^ (q - 1) = b * (b ^ q)⁻¹ :=
      mul_right_cancel₀ (pow_ne_zero q hb) (by
        rw [← pow_succ, show q - 1 + 1 = q by omega, pow_sq_eq_self hq b,
          mul_assoc, inv_mul_cancel₀ (pow_ne_zero q hb), mul_one])
    obtain ⟨β, hβ⟩ :=
      exists_eps_pow_of_pow_eq_one hd_pos hε (pow_card_sub_one_div_pow_eq_one hq hd hb)
    refine ⟨hτ_eq, hdiff, ?_, β, hβ, ?_⟩
    · apply mul_right_cancel₀ (pow_ne_zero (j₁ * k.val) hε_ne)
      rw [haq_q, hbq_sub, sub_eq_add_neg, zpow_add₀ hb, zpow_one, zpow_neg, zpow_natCast,
        mul_assoc (b * (b ^ q)⁻¹), ← zpow_natCast ε (j₁ * k.val), ← zpow_add₀ hε_ne]
      congr 2; push_cast; ring
    · have hpow_z : ε ^ π_k.val =
          ε ^ ((β.val : ℤ) - (2 * (j₂ : ℤ) + 1) * (k.val : ℤ) * (((q + 1) / d : ℕ) : ℤ)) := by
        rw [← hlam.2, hlam_eq, mul_pow, ← zpow_natCast ε (j₁ * k.val), eps_zpow_pow_q hd hε _,
          haq_eq, mul_pow, ← pow_mul, q_sub_one_mul_div_eq hq2 hd, hβ,
          ← zpow_natCast ε β.val, ← zpow_natCast (ε ^ _) ((q + 1) / d), ← zpow_mul,
          ← zpow_add₀ hε_ne]
        congr 1; push_cast; ring
      refine (zmod_eq_of_eps_pow_eq_zpow hd_pos hε π_k _ hpow_z).trans ?_
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val]; ring

/-- **Remark after Lemma 4.5 (i)**: if regime (i) of Lemma 4.5 holds uniformly
($i_1 + i_2 = (q + 1) / d$, $j_1 + j_2 + 1 \equiv 0 \pmod d$, $a = b^q$), then
$h(X) \equiv X^{q + 1 - l} h_1(X) \pmod{X^{q + 1} - 1}$ where $l = i_1 + j_1 (q + 1) / d$ and
$h_1(X) = b + X^l + a X^{2 l}$ is $\sigma$-conjugate self-dual. -/
theorem trinomial_case3_tau_all_pos_i_selfDual {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁_pos : 0 < i₁) (hi₂_pos : 0 < i₂) (hj₁ : j₁ < d)
    (hi_sum : i₁ + i₂ = (q + 1) / d)
    (hj_rel : ((j₁ : ZMod d) + (j₂ : ZMod d) + 1) = 0)
    {a b : E} (hb : b ≠ 0) (ha_eq : a = b ^ q) :
    let l := i₁ + j₁ * ((q + 1) / d)
    let h₁ : E[X] := C b + X ^ l + C a * X ^ (2 * l)
    l < q + 1 ∧
      (X ^ (q + 1) - 1 : E[X]) ∣
        ((1 + C a * X ^ (i₁ + j₁ * ((q + 1) / d)) +
            C b * X ^ (i₂ + j₂ * ((q + 1) / d))) - X ^ (q + 1 - l) * h₁) ∧
      h₁.IsConjSelfDual σ := by
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  let m := (q + 1) / d; let l := i₁ + j₁ * m
  have hl_lt : l < q + 1 := by
    have := Nat.mul_le_mul_right m hj₁; rw [mul_comm d m, hmd] at this; dsimp only [l]; nlinarith
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd ((j₁ : ℤ) + (j₂ : ℤ) + 1) d).mp
    (by push_cast; exact hj_rel) with ⟨c, hc⟩
  have hmod1 : q + 1 - l + l ≡ 0 [MOD q + 1] := by
    rw [Nat.sub_add_cancel hl_lt.le]; exact Nat.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩
  have hmod2 : i₂ + j₂ * m ≡ q + 1 - l [MOD q + 1] := by
    rw [Nat.modEq_iff_dvd]; refine ⟨1 - c, ?_⟩; push_cast [Nat.cast_sub hl_lt.le]
    have hsumz : (i₁ : ℤ) + (i₂ : ℤ) = (m : ℤ) := by exact_mod_cast hi_sum
    have hdm : ((d * m : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := congrArg Nat.cast (mul_comm d m ▸ hmd)
    push_cast at hdm; dsimp only [l]; push_cast; linear_combination -hsumz - (m : ℤ) * hc - c * hdm
  have hmod3 : i₁ + j₁ * m ≡ q + 1 - l + 2 * l [MOD q + 1] := by
    rw [show q + 1 - l + 2 * l = (i₁ + j₁ * m) + (q + 1) by dsimp only [l]; omega]
    exact Nat.modEq_iff_dvd.mpr ⟨1, by push_cast; ring⟩
  dsimp only; refine ⟨hl_lt, ?_, ?_⟩
  · rw [show (1 + C a * X ^ (i₁ + j₁ * m) + C b * X ^ (i₂ + j₂ * m) : E[X]) -
        X ^ (q + 1 - l) * (C b + X ^ l + C a * X ^ (2 * l)) =
        (1 - X ^ (q + 1 - l + l)) + C a * (X ^ (i₁ + j₁ * m) - X ^ (q + 1 - l + 2 * l)) +
          C b * (X ^ (i₂ + j₂ * m) - X ^ (q + 1 - l)) by rw [pow_add, pow_add]; ring]
    exact dvd_add (dvd_add (by simpa only [pow_zero] using
        X_pow_sub_one_dvd_X_pow_sub_of_modEq (Nat.succ_pos q) hmod1.symm)
      (dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_of_modEq (Nat.succ_pos q) hmod3) _))
      (dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_of_modEq (Nat.succ_pos q) hmod2) _)
  · have hsd : (C b + C (1 : E) * X ^ l + C a * X ^ (2 * l) : E[X]).IsConjSelfDual σ :=
      isConjSelfDual_trinomial_two_mul (ha_eq ▸ pow_ne_zero q hb) one_ne_zero
        (by dsimp only [l]; omega) (by rw [hσ, ha_eq, pow_sq_eq_self hq b, one_mul])
        (by rw [hσ, one_pow, one_mul]) (by rw [hσ, one_mul, ha_eq])
    simpa only [map_one, one_mul] using hsd

/-- **Remark after Lemma 4.5 (ii)**: if regime (ii) of Lemma 4.5 holds uniformly ($i_1 = 1$,
$2 i_2 = (q + 1) / d + 1$, $2 j_2 - j_1 + 1 \equiv 0 \pmod d$, $a = b^{1 - q}$), then
$h(X) \equiv h_1(X) \pmod{X^{q + 1} - 1}$ where $l = i_2 + j_2 (q + 1) / d$ and
$h_1(X) = 1 + b X^l + a X^{2 l}$ is $\sigma$-conjugate self-dual. -/
theorem trinomial_case3_tau_all_pos_ii_selfDual {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {i₂ j₁ j₂ : ℕ} (hi₂_eq : 2 * i₂ = (q + 1) / d + 1)
    (hj_rel : (2 * (j₂ : ZMod d) - (j₁ : ZMod d) + 1) = 0) {a b : E} (hb : b ≠ 0)
    (ha_eq : a = b ^ (1 - (q : ℤ))) :
    let l := i₂ + j₂ * ((q + 1) / d)
    let h₁ : E[X] := 1 + C b * X ^ l + C a * X ^ (2 * l)
    (X ^ (q + 1) - 1 : E[X]) ∣ ((1 + C a * X ^ (1 + j₁ * ((q + 1) / d)) +
      C b * X ^ (i₂ + j₂ * ((q + 1) / d))) - h₁) ∧ h₁.IsConjSelfDual σ := by
  have hmd : (q + 1) / d * d = q + 1 := Nat.div_mul_cancel hd
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hi₂_pos : 0 < i₂ := by have := Nat.zero_le ((q + 1) / d); omega
  let m := (q + 1) / d; let l := i₂ + j₂ * m
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) d).mp
    (by push_cast; exact hj_rel) with ⟨c, hc⟩
  have hmod : 1 + j₁ * m ≡ 2 * l [MOD q + 1] := by
    rw [Nat.modEq_iff_dvd]; refine ⟨c, ?_⟩
    have hi2z : 2 * (i₂ : ℤ) = (m : ℤ) + 1 := by exact_mod_cast hi₂_eq
    have hdm : ((d * m : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := congrArg Nat.cast (mul_comm d m ▸ hmd)
    push_cast at hdm; dsimp only [l]; push_cast; linear_combination hi2z + (m : ℤ) * hc + c * hdm
  dsimp only; refine ⟨?_, ?_⟩
  · rw [show (1 + C a * X ^ (1 + j₁ * m) + C b * X ^ (i₂ + j₂ * m) : E[X]) -
        (1 + C b * X ^ l + C a * X ^ (2 * l)) = C a * (X ^ (1 + j₁ * m) - X ^ (2 * l)) by ring]
    exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_X_pow_sub_of_modEq (Nat.succ_pos q) hmod) _
  · have hqsub : b ^ (q - 1) * b = b ^ q := by rw [← pow_succ, show q - 1 + 1 = q by omega]
    have ha_rw : a = b * (b ^ q)⁻¹ := by
      rw [ha_eq, sub_eq_add_neg, zpow_add₀ hb, zpow_one, zpow_neg, zpow_natCast]
    have hsd := isConjSelfDual_trinomial_two_mul (l := l) (ha_eq ▸ zpow_ne_zero _ hb)
      (pow_ne_zero (q - 1) hb) (by dsimp only [l]; omega)
      (by rw [hσ, ha_rw, mul_one, mul_pow, inv_pow, pow_sq_eq_self hq b]
          exact mul_right_cancel₀ hb
            (by rw [mul_assoc (b ^ q) b⁻¹ b, inv_mul_cancel₀ hb, mul_one, hqsub]))
      (by rw [hσ]; exact hqsub.symm)
      (by rw [hσ, one_pow, ha_rw, ← mul_assoc, hqsub, mul_inv_cancel₀ (pow_ne_zero q hb)])
    rw [Polynomial.C_1] at hsd; convert hsd using 3

/-- **Lemma 4.6 (repaired)**: in Case 3 ($0 < i_1 < i_2 < (q + 1) / d$), if $(q + 1) / d \neq 3 i_1$
(in particular whenever $3 \nmid (q + 1) / d$, or when $(q + 1) / d \neq 3$ in the paper's gapless
subcase $i_1 = 1$ or $i_2 = i_1 + 1$), then no pair of the three index regimes $2 i_1 = i_2$
(Lemma 4.4), $i_1 + i_2 = (q + 1) / d$ (Lemma 4.5 (i)), and $2 i_2 - i_1 = (q + 1) / d$
(Lemma 4.5 (ii)) can hold simultaneously, so the decomposition regime is uniform across all
$k \in \mathbb{Z} / d \mathbb{Z}$. -/
theorem trinomial_case3_uniform_of_div_ne_three {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {i₁ i₂ j₁ j₂ : ℕ} (hi₁_pos : 0 < i₁) (hi₁_lt_i₂ : i₁ < i₂) (hi₂_lt : i₂ < (q + 1) / d)
    (hsep : (q + 1) / d ≠ 3 * i₁) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    {lam : ZMod d → E} {π : ZMod d → ZMod d} {τ : ZMod d → ℕ}
    (hlam : ∀ k : ZMod d, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k : ZMod d, (1 + C (a * ε ^ (j₁ * k.val)) * X ^ i₁ +
        C (b * ε ^ (j₂ * k.val)) * X ^ i₂ : E[X]) ∈
      cosetPolyClass q d ε σ k i₂ (τ k) (lam k)) :
    (∀ k : ZMod d, τ k = 0 ∧ 2 * i₁ = i₂) ∨
      (∀ k : ZMod d, 0 < τ k ∧ τ k = i₂ ∧ i₁ + i₂ = (q + 1) / d) ∨
      (∀ k : ZMod d, 0 < τ k ∧ τ k = (q + 1) / d - i₂ ∧ 2 * i₂ - i₁ = (q + 1) / d) := by
  have hbranch (k : ZMod d) : (τ k = 0 ∧ 2 * i₁ = i₂) ∨
      (0 < τ k ∧ τ k = i₂ ∧ i₁ + i₂ = (q + 1) / d) ∨
      (0 < τ k ∧ τ k = (q + 1) / d - i₂ ∧ 2 * i₂ - i₁ = (q + 1) / d) := by
    rcases Nat.eq_zero_or_pos (τ k) with h0 | hpos
    · exact Or.inl ⟨h0, (trinomial_case3_tau_zero hq hd hε hσ hi₁_pos hi₁_lt_i₂ ha k (π k)
        (hlam k) (h0 ▸ hLk k)).1⟩
    · rcases trinomial_case3_tau_pos hq hd hε hσ hi₁_pos hi₁_lt_i₂ hi₂_lt ha hb k (π k) hpos
          (hlam k) (hLk k) with ⟨htau, hsum, _⟩ | ⟨htau, hdiff, _⟩
      exacts [Or.inr (Or.inl ⟨hpos, htau, hsum⟩), Or.inr (Or.inr ⟨hpos, htau, hdiff⟩)]
  rcases hbranch 0 with ⟨_, h0⟩ | ⟨_, _, h1⟩ | ⟨_, _, h2⟩
  · exact Or.inl fun k ↦ (hbranch k).resolve_right (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> omega)
  · exact Or.inr (Or.inl fun k ↦ ((hbranch k).resolve_left (by rintro ⟨_, h⟩; omega)).resolve_right
      (by rintro ⟨_, _, h⟩; omega))
  · exact Or.inr (Or.inr fun k ↦ ((hbranch k).resolve_left (by rintro ⟨_, h⟩; omega)).resolve_left
      (by rintro ⟨_, _, h⟩; omega))

private lemma case3_mixed_cop_k {E : Type*} [Field E] {q d : ℕ} (hm3 : (q + 1) / d = 3)
    {ε : E} {σ : E →+* E} {a b : E} {j₁ j₂ : ℕ} {lam : ZMod d → E} {τ : ZMod d → ℕ}
    (hLk : ∀ k, (1 + C (a * ε ^ (j₁ * k.val)) * X ^ 1 +
        C (b * ε ^ (j₂ * k.val)) * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 (τ k) (lam k))
    (k : ZMod d) : IsCoprime
      (1 + C (a * ε ^ (j₁ * k.val)) * X ^ 1 + C (b * ε ^ (j₂ * k.val)) * X ^ 2 : E[X])
      (X ^ 3 - C (ε ^ k.val)) := by
  rcases hLk k with ⟨_, _, hbody⟩; rw [← hm3]; by_cases hτ : τ k = 0
  · rw [ite_eq_left hτ] at hbody; exact hbody.2.2.2
  · rw [ite_eq_right hτ] at hbody; exact hbody.1

private lemma case3_mixed_contra {E : Type*} [Field E] [Finite E] {d : ℕ} [NeZero d]
    {ε a b : E} (hε : IsPrimitiveRoot ε d) (hε_ne : ε ≠ 0) {j₁ j₂ : ℕ} {e2 e3 : ℤ}
    (hb2 : b = a ^ 2 * ε ^ e2) (ha3 : a ^ 3 = ε ^ e3) (k : ZMod d)
    (hcop : IsCoprime
      (1 + C (a * ε ^ (j₁ * k.val)) * X ^ 1 + C (b * ε ^ (j₂ * k.val)) * X ^ 2 : E[X])
      (X ^ 3 - C (ε ^ k.val)))
    (hm2 : ((e2 + (j₂ : ℤ) * (k.val : ℤ) - 2 * (j₁ : ℤ) * (k.val : ℤ) : ℤ) : ZMod d) = 0)
    (hm3 : ((e3 + 3 * (j₁ : ℤ) * (k.val : ℤ) + (k.val : ℤ) : ℤ) : ZMod d) = 0) : False :=
  not_isCoprime_of_sq_and_cube hε_ne (k := k)
    (by rw [hb2, mul_pow, ← pow_mul, mul_assoc, ← zpow_natCast ε (j₂ * k.val),
        ← zpow_natCast ε (j₁ * k.val * 2), ← zpow_add₀ hε_ne]; congr 1
        exact eps_zpow_mod_d hε (by
          push_cast [ZMod.natCast_zmod_val] at hm2 ⊢; linear_combination hm2))
    (by rw [mul_pow, ← pow_mul, ha3, ← zpow_natCast ε (j₁ * k.val * 3), ← zpow_add₀ hε_ne]
        exact eps_zpow_mod_d hε (by
          push_cast [ZMod.natCast_zmod_val] at hm3 ⊢; linear_combination hm3))
    hcop

private lemma case3_three_even_props {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3) (h2d : 2 ∣ d)
    {ε : E} (hε : IsPrimitiveRoot ε d) :
    ε ^ ((d / 2 : ℕ) : ℤ) = -1 ∧ ((d / 2 : ℕ) : ZMod d) + ((d / 2 : ℕ) : ZMod d) = 0 ∧
      (q ^ 2 - 1) / d = 3 * (q - 1) ∧ Even (q - 1) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have h2le := two_le_of_natCard_eq_sq hq
  have hq1 : 3 * d = q + 1 := by have := Nat.div_mul_cancel hd; rw [hm3] at this; exact this
  rcases h2d with ⟨s, hs_d⟩
  refine ⟨by rw [zpow_natCast]; exact eps_half_eq_neg_one hd_pos ⟨s, hs_d⟩ hε,
    by rw [← Nat.cast_add, show d / 2 + d / 2 = d by omega, ZMod.natCast_self],
    Nat.div_eq_of_eq_mul_left hd_pos (by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      have hq1' : 3 * (d : ℤ) = (q : ℤ) + 1 := by exact_mod_cast hq1
      linear_combination -((q : ℤ) - 1) * hq1'), ⟨3 * s - 1, by omega⟩⟩

private lemma case3_alpha_zero {E : Type*} [Field E] {q d : ℕ} [NeZero d]
    {ε c : E} (hε : IsPrimitiveRoot ε d) {m : ℕ} (hm : m = 3 * (q - 1))
    (hc : (c ^ 3) ^ (q - 1) = 1) {α : ZMod d} (hα : c ^ m = ε ^ α.val) : α = 0 :=
  ZMod.val_injective d (hε.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    (by rw [← hα, hm, pow_mul, hc, ZMod.val_zero, pow_zero]))

private lemma case3_eps_zpow_const {E : Type*} [Field E] [Finite E] {d : ℕ} [NeZero d]
    (hd_pos : 0 < d) {ε : E} (hε : IsPrimitiveRoot ε d) (c : ZMod d) (z : ℤ) (hc : (z : ZMod d) = c)
    {k k₀ : ZMod d} (hε_eq : ε ^ (z * (k.val : ℤ)) = ε ^ (z * (k₀.val : ℤ))) : c * k = c * k₀ := by
  simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hc] using
    (eps_zpow_eq_iff hd_pos hε _ _).mp hε_eq

private lemma case3_const_of_neg_zpow {E : Type*} [Field E] [Finite E] {d : ℕ} [NeZero d]
    (hd_pos : 0 < d) {ε b : E} (hε : IsPrimitiveRoot ε d) (hb : b ≠ 0) {q : ℕ}
    (c : ZMod d) (z : ℤ) (hc : (z : ZMod d) = c) {k k₀ : ZMod d}
    (hk : b ^ q * ε ^ (-z * (k.val : ℤ)) = b ^ q * ε ^ (-z * (k₀.val : ℤ))) : c * k = c * k₀ :=
  case3_eps_zpow_const hd_pos hε c z hc ((eps_zpow_eq_iff hd_pos hε _ _).mpr (by
    have hneg := (eps_zpow_eq_iff hd_pos hε _ _).mp (mul_left_cancel₀ (pow_ne_zero q hb) hk)
    push_cast at hneg ⊢; linear_combination -hneg))

private lemma case3_eps_zpow_zero {E : Type*} [Field E] [Finite E] {d : ℕ}
    {ε : E} (hε : IsPrimitiveRoot ε d) {z : ℤ} (hz : (z : ZMod d) = 0) : ε ^ z = 1 := by
  rw [← zpow_zero ε]; exact eps_zpow_mod_d hε (by push_cast; linear_combination hz)

private lemma case3_eps_zpow_half {E : Type*} [Field E] [Finite E] {d : ℕ}
    {ε : E} (hε : IsPrimitiveRoot ε d) (hhalf : ε ^ ((d / 2 : ℕ) : ℤ) = -1)
    {z : ℤ} (hz : (z : ZMod d) = ((d / 2 : ℕ) : ZMod d)) : ε ^ z = -1 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · change z = (0 : ℤ) at hz; rw [hz]; exact hhalf
  · rw [← hhalf]; exact (eps_zpow_eq_iff (Nat.pos_of_ne_zero hd0) hε z ((d / 2 : ℕ) : ℤ)).mpr
      (by simpa only [Int.cast_natCast] using hz)

private lemma case3_two_of_three_univ {d : ℕ} {τ : ZMod d → ℕ} {v₀ v₁ v₂ : ℕ}
    (hlt : ∀ k, τ k < 3) (hv : v₀ < 3 ∧ v₁ < 3 ∧ v₂ < 3 ∧ v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂)
    (he : {k : ZMod d | τ k = v₂} = ∅) :
    {k : ZMod d | τ k = v₀} ∪ {k : ZMod d | τ k = v₁} = Set.univ := by
  ext k; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have h1 := hlt k; have h2 : τ k ≠ v₂ := fun h ↦ Set.notMem_empty k (he ▸ h); omega

private lemma case3_two_cosets_eq {d : ℕ} [NeZero d] (h2d : 2 ∣ d)
    {K_A K_B : Set (ZMod d)} {cA cB u v : ZMod d}
    (hcA : cA = ((d / 2 : ℕ) : ZMod d)) (hcB : cB = ((d / 2 : ℕ) : ZMod d))
    (huv : (u = 0 ∧ v = ((d / 2 : ℕ) : ZMod d)) ∨ (u = ((d / 2 : ℕ) : ZMod d) ∧ v = 0))
    (hKA : K_A = {k : ZMod d | cA * k = u}) (hKB : K_B = {k : ZMod d | cB * k = v}) :
    (K_A = {k : ZMod d | ∃ m : ZMod d, k = 2 * m} ∧
        K_B = {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m}) ∨
      (K_A = {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m} ∧
        K_B = {k : ZMod d | ∃ m : ZMod d, k = 2 * m}) := by
  have h0 : {k : ZMod d | ((d / 2 : ℕ) : ZMod d) * k = 0} =
      {k : ZMod d | ∃ m : ZMod d, k = 2 * m} := by
    ext k; simp only [Set.mem_ofPred_eq]; refine ⟨fun hk ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · have hdvd : d ∣ (d / 2) * k.val := (ZMod.natCast_eq_zero_iff _ d).mp
        (by simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hk)
      rcases hdvd with ⟨t, ht⟩
      have hkt : k.val = 2 * t := by nlinarith [Nat.div_mul_cancel h2d, NeZero.pos d]
      exact ⟨(t : ZMod d), by rw [← ZMod.natCast_zmod_val k, hkt, Nat.cast_mul, Nat.cast_ofNat]⟩
    · rw [hm, ← mul_assoc, show ((d / 2 : ℕ) : ZMod d) * 2 = 0 by
        norm_cast; rw [Nat.div_mul_cancel h2d, ZMod.natCast_self], zero_mul]
  have h1 : {k : ZMod d | ((d / 2 : ℕ) : ZMod d) * k = ((d / 2 : ℕ) : ZMod d)} =
      {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m} := by
    ext k
    have hk1 : ((d / 2 : ℕ) : ZMod d) * k = ((d / 2 : ℕ) : ZMod d) ↔
        ((d / 2 : ℕ) : ZMod d) * (k - 1) = 0 := by rw [mul_sub_one, sub_eq_zero]
    rw [Set.mem_ofPred_eq, hk1, show ((d / 2 : ℕ) : ZMod d) * (k - 1) = 0 ↔
      ∃ m : ZMod d, k - 1 = 2 * m from Set.ext_iff.mp h0 (k - 1)]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, eq_add_of_sub_eq' hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, sub_eq_of_eq_add' hm⟩⟩
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hKA.trans (hcA ▸ h0), hKB.trans (hcB ▸ h1)⟩
  · exact Or.inr ⟨hKA.trans (hcA ▸ h1), hKB.trans (hcB ▸ h0)⟩

private lemma case3_hperm_tau0 {E : Type*} [Field E] {q d j₁ j₂ r : ℕ} {e_k : ℤ} [NeZero d]
    (hm3 : (q + 1) / d = 3) (hq1_div : (q ^ 2 - 1) / d = 3 * (q - 1)) (he : e_k = (r : ℤ) - 2)
    {ε a b : E} (hε : IsPrimitiveRoot ε d) (ha6 : (a ^ 3) ^ (q - 1) = 1)
    (h6j1 : 6 * (j₁ : ZMod d) + 2 = 0) {k π_k : ZMod d}
    (hres : 2 * 1 = 2 ∧
      b = a ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₁ : ℤ) - (j₂ : ℤ)) * (k.val : ℤ)) ∧
      ∃ α : ZMod d, a ^ ((q ^ 2 - 1) / d) = ε ^ α.val ∧
        π_k = -2 * ((j₁ : ZMod d) * k) * (((q + 1) / d : ℕ) : ZMod d) + α) :
    π_k + (e_k : ZMod d) * k = (r : ZMod d) * k := by
  obtain ⟨_, _, α, hα, hπ⟩ := hres
  rw [hπ, case3_alpha_zero hε hq1_div ha6 hα, add_zero, hm3, he]
  push_cast; linear_combination -k * h6j1

private lemma case3_hperm_tau2 {E : Type*} [Field E] {q d j₁ j₂ r : ℕ} {e_k : ℤ} [NeZero d]
    (hm3 : (q + 1) / d = 3) (hq1_div : (q ^ 2 - 1) / d = 3 * (q - 1)) (he : e_k = (r : ℤ) - 1)
    {ε a b : E} (hε : IsPrimitiveRoot ε d) (hb6 : (b ^ 3) ^ (q - 1) = 1)
    (h6j2 : 6 * (j₂ : ZMod d) + 4 = 0) {k π_k : ZMod d}
    (hres : (1 = 2 ∧ 2 * 1 + 1 = (q + 1) / d ∧
        a = b ^ q * ε ^ (-(((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k.val : ℤ))) ∧ π_k = 0) ∨
      (1 = (q + 1) / d - 2 ∧ 2 * 2 - 1 = (q + 1) / d ∧
        a = b ^ (1 - (q : ℤ)) * ε ^ ((2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k.val : ℤ)) ∧
        ∃ β : ZMod d, b ^ ((q ^ 2 - 1) / d) = ε ^ β.val ∧
          π_k = -(2 * (j₂ : ZMod d) + 1) * k * (((q + 1) / d : ℕ) : ZMod d) + β)) :
    π_k + (e_k : ZMod d) * k = (r : ZMod d) * k := by
  obtain ⟨hbad, _⟩ | ⟨_, _, _, β, hβ, hπ⟩ := hres; · omega
  rw [hπ, case3_alpha_zero hε hq1_div hb6 hβ, add_zero, hm3, he]
  push_cast; linear_combination -k * h6j2

private lemma case3_j_mul3 {d j c s a : ℕ} (hj : j < d) (hs_d : d = 2 * s)
    (hc_le : c ≤ 2) (ha : a ≤ 1)
    (hz : 3 * (j : ZMod d) + (c : ZMod d) - (a : ZMod d) * ((d / 2 : ℕ) : ZMod d) = 0) :
    c + 3 * j = a * s ∨ c + 3 * j = a * s + 2 * s ∨ c + 3 * j = a * s + 4 * s := by
  have hd_half : ((d / 2 : ℕ) : ZMod d) = (s : ZMod d) := by
    rw [hs_d, Nat.mul_div_cancel_left _ (by omega)]
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * (j : ℤ) + (c : ℤ) - (a : ℤ) * (s : ℤ)) d).mp
    (by push_cast; rw [← hd_half]; exact hz) with ⟨m, hm⟩
  rw [hs_d] at hm; push_cast at hm; have hs_pos : (0 : ℤ) < s := by omega
  have hds : (d : ℤ) = 2 * (s : ℤ) := by exact_mod_cast hs_d
  have hm1 : -2 < m := lt_of_mul_lt_mul_left (by nlinarith : (s : ℤ) * (-2) < (s : ℤ) * m) hs_pos.le
  have hm2 : m < 3 := lt_of_mul_lt_mul_left (by nlinarith : (s : ℤ) * m < (s : ℤ) * 3) hs_pos.le
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl | rfl <;>
      (zify at hj hc_le; omega)

private lemma case3_resolve_s_pair {q d j₁ j₂ a₁ a₂ : ℕ}
    (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3) (h2d : 2 ∣ d) (hj₁ : j₁ < d) (hj₂ : j₂ < d)
    (ha₁ : a₁ ≤ 1) (ha₂ : a₂ ≤ 1)
    (hz1 : 3 * (j₁ : ZMod d) + 1 - (a₁ : ZMod d) * ((d / 2 : ℕ) : ZMod d) = 0)
    (hz2 : 3 * (j₂ : ZMod d) + 2 - (a₂ : ZMod d) * ((d / 2 : ℕ) : ZMod d) = 0) :
    ∃ s : ℕ, d = 2 * s ∧ q + 1 = 6 * s ∧
      (1 + 3 * j₁ = a₁ * s ∨ 1 + 3 * j₁ = a₁ * s + 2 * s ∨ 1 + 3 * j₁ = a₁ * s + 4 * s) ∧
      (2 + 3 * j₂ = a₂ * s ∨ 2 + 3 * j₂ = a₂ * s + 2 * s ∨ 2 + 3 * j₂ = a₂ * s + 4 * s) := by
  rcases h2d with ⟨s, hs_d⟩
  exact ⟨s, hs_d, by have := Nat.div_mul_cancel hd; rw [hm3, hs_d] at this; omega,
    case3_j_mul3 (c := 1) hj₁ hs_d (by omega) ha₁ (by simpa using hz1),
    case3_j_mul3 (c := 2) hj₂ hs_d (by omega) ha₂ (by simpa using hz2)⟩

private lemma case3_tau_split_setup {E : Type*} [Field E] {q d r : ℕ}
    (hd : d ∣ q + 1) {ε : E} (hε : IsPrimitiveRoot ε d)
    {e : ZMod d → ℤ} {τ : ZMod d → ℕ} (he_cop : ∀ k, Int.gcd (e k) 3 = 1)
    (he0 : ∀ k, τ k = 0 → e k = (r : ℤ) - 2) (he1 : ∀ k, τ k = 2 → e k = (r : ℤ))
    (he2 : ∀ k, τ k = 1 → e k = (r : ℤ) - 1) :
    0 < d ∧ ε ≠ 0 ∧ (r % 3 = 0 → {k : ZMod d | τ k = 2} = ∅) ∧
      (r % 3 = 1 → {k : ZMod d | τ k = 1} = ∅) ∧ (r % 3 = 2 → {k : ZMod d | τ k = 0} = ∅) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos q)
  have nzd {z : ℤ} (hz : (3 : ℤ) ∣ z) (hcop : Int.gcd z 3 = 1) : False := by
    have := Int.dvd_coe_gcd hz (dvd_refl 3); rw [hcop] at this; omega
  exact ⟨hd_pos, hε.ne_zero hd_pos.ne',
    fun hr0 ↦ Set.eq_empty_of_forall_notMem fun k hk ↦
      nzd (he1 k hk ▸ ⟨((r / 3 : ℕ) : ℤ), by omega⟩) (he_cop k),
    fun hr1 ↦ Set.eq_empty_of_forall_notMem fun k hk ↦
      nzd (he2 k hk ▸ ⟨((r / 3 : ℕ) : ℤ), by omega⟩) (he_cop k),
    fun hr2 ↦ Set.eq_empty_of_forall_notMem fun k hk ↦
      nzd (he0 k hk ▸ ⟨((r / 3 : ℕ) : ℤ), by omega⟩) (he_cop k)⟩

/-- **Lemma 4.8**: when $K_0 \neq \emptyset$ and $K_1 \neq \emptyset$ ($(q + 1) / d = 3$,
$i_1 = 1$, $i_2 = 2$), we have $r \equiv 1 \pmod 3$, $2 \mid d$, $K_0$ and $K_1$ form the two
cosets of $2\mathbb{Z}/d\mathbb{Z}$ in $\mathbb{Z}/d\mathbb{Z}$, $a^3 = -1$, $b = \pm a^2$,
$2 j_1 - j_2 \equiv d / 2 \pmod d$, $j_1 + j_2 + 1 \equiv d / 2 \pmod d$,
$\pi(k) + e_k k = r k$ for all $k \in \mathbb{Z} / d \mathbb{Z}$, and $h(X)$ has one of the two
explicit forms with $q \equiv 11$ or $5 \pmod{18}$. -/
theorem trinomial_case3_K0_K1 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3)
    {ε : E} (hε : IsPrimitiveRoot ε d) {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < d) (hj₂ : j₂ < d) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    {r : ℕ} {e : ZMod d → ℤ} {π : ZMod d → ZMod d} {lam : ZMod d → E}
    {τ : ZMod d → ℕ} (he_cop : ∀ k, Int.gcd (e k) 3 = 1)
    (hlam : ∀ k, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k, (1 + C (a * ε ^ (j₁ * k.val)) * X ^ 1 +
        C (b * ε ^ (j₂ * k.val)) * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 (τ k) (lam k))
    (he0 : ∀ k, τ k = 0 → e k = (r : ℤ) - 2) (he1 : ∀ k, τ k = 2 → e k = (r : ℤ))
    (he2 : ∀ k, τ k = 1 → e k = (r : ℤ) - 1)
    (hK₀ : {k : ZMod d | τ k = 0}.Nonempty) (hK₁ : {k : ZMod d | τ k = 2}.Nonempty) :
    r % 3 = 1 ∧ 2 ∣ d ∧
      (({k : ZMod d | τ k = 0} = {k : ZMod d | ∃ m : ZMod d, k = 2 * m} ∧
          {k : ZMod d | τ k = 2} = {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m}) ∨
        ({k : ZMod d | τ k = 0} = {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m} ∧
          {k : ZMod d | τ k = 2} = {k : ZMod d | ∃ m : ZMod d, k = 2 * m})) ∧
      a ^ 3 = -1 ∧ (b = a ^ 2 ∨ b = -a ^ 2) ∧
      (2 * (j₁ : ZMod d) - (j₂ : ZMod d) = ((d / 2 : ℕ) : ZMod d)) ∧
      ((j₁ : ZMod d) + (j₂ : ZMod d) + 1 = ((d / 2 : ℕ) : ZMod d)) ∧
      (∀ k : ZMod d, π k + (e k : ZMod d) * k = (r : ZMod d) * k) ∧
      ((q % 18 = 11 ∧ 1 + C a * X ^ (1 + j₁ * 3) + C b * X ^ (2 + j₂ * 3) =
          (1 + C a * X ^ ((q + 1) / 3) + C b * X ^ ((q + 1) / 6) : E[X])) ∨
        (q % 18 = 5 ∧ 1 + C a * X ^ (1 + j₁ * 3) + C b * X ^ (2 + j₂ * 3) =
          (1 + C a * X ^ (2 * (q + 1) / 3) + C b * X ^ (5 * (q + 1) / 6) : E[X]))) := by
  obtain ⟨hd_pos, hε_ne, hK1_e, hK2_e, hK0_e⟩ := case3_tau_split_setup hd hε he_cop he0 he1 he2
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hr3 : r % 3 = 1 := by
    by_contra hne; rcases (by omega : r % 3 = 0 ∨ r % 3 = 2) with h0 | h2
    · obtain ⟨k₁, hk₁⟩ := hK₁; exact Set.notMem_empty k₁ (hK1_e h0 ▸ hk₁)
    · obtain ⟨k₀, hk₀⟩ := hK₀; exact Set.notMem_empty k₀ (hK0_e h2 ▸ hk₀)
  have hL0 (k : ZMod d) (hk : τ k = 0) :=
    trinomial_case3_tau_zero hq hd hε hσ zero_lt_one one_lt_two ha k (π k) (hlam k) (hk ▸ hLk k)
  have hL1 (k : ZMod d) (hk : τ k = 2) := trinomial_case3_tau_pos hq hd hε hσ zero_lt_one
    one_lt_two (by omega) ha hb k (π k) (by omega) (hlam k) (hk ▸ hLk k)
  have ⟨k₀, hk₀⟩ := hK₀; have ⟨k₁, hk₁⟩ := hK₁; obtain ⟨_, hb_k₀, _⟩ := hL0 k₀ hk₀
  obtain ⟨_, _, ha_k₁, _⟩ | ⟨hbad, _⟩ := hL1 k₁ hk₁; swap; · omega
  obtain ⟨ha3_k, hb2_k⟩ :=
    (trinomial_case3_coeff_equiv_01 hq hd hm3 hε ha hb j₁ j₂ k₀ k₁).mp ⟨hb_k₀, ha_k₁⟩
  let cA : ZMod d := 2 * (j₁ : ZMod d) - (j₂ : ZMod d)
  let cB : ZMod d := (j₁ : ZMod d) + (j₂ : ZMod d) + 1
  obtain ⟨h2d, hcA_eq, hcB_eq, huv, hKA, hKB⟩ := two_coset_partition_even_d
    (case3_two_of_three_univ (v₀ := 0) (v₁ := 2) (v₂ := 1)
      (fun k ↦ hm3 ▸ (hLk k).1) (by omega) (hK2_e hr3)) hK₀ hK₁
    (fun (hc0 : cA = 0) ↦ case3_mixed_contra hε hε_ne hb2_k ha3_k k₁ (case3_mixed_cop_k hm3 hLk k₁)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination (k₀ - k₁) * hc0)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination -(k₀ - k₁) * hc0))
    (fun (hc0 : cB = 0) ↦ case3_mixed_contra hε hε_ne hb2_k ha3_k k₀ (case3_mixed_cop_k hm3 hLk k₀)
      (by push_cast [ZMod.natCast_zmod_val]; ring)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination (k₀ - k₁) * hc0))
    (fun k hk ↦ case3_eps_zpow_const hd_pos hε cA (2 * (j₁ : ℤ) - (j₂ : ℤ)) (by push_cast; rfl)
      (mul_left_cancel₀ (zpow_ne_zero _ ha) ((hL0 k hk).2.1.symm.trans hb_k₀)))
    (fun k hk ↦ by
      obtain ⟨_, _, ha_k, _⟩ | ⟨hbad, _⟩ := hL1 k hk; swap; · omega
      exact case3_const_of_neg_zpow hd_pos hε hb cB ((j₁ : ℤ) + (j₂ : ℤ) + 1) (by push_cast; rfl)
        (by simpa only [neg_mul] using ha_k.symm.trans ha_k₁))
  obtain ⟨hε_half, h2_half, hq1_div, hq_even⟩ := case3_three_even_props hq hd hm3 h2d hε
  have ha3 : a ^ 3 = -1 := by
    rw [ha3_k]; refine case3_eps_zpow_half hε hε_half ?_; push_cast [ZMod.natCast_zmod_val]
    change -(cA * k₀) - (cB * k₁) = ((d / 2 : ℕ) : ZMod d)
    rcases huv with ⟨hu0, hv⟩ | ⟨hu, hv0⟩ <;> [rw [hu0, hv]; rw [hu, hv0]] <;>
      linear_combination -h2_half
  refine ⟨hr3, h2d, case3_two_cosets_eq h2d hcA_eq hcB_eq huv hKA hKB, ha3, by
    rcases huv with ⟨hu0, _⟩ | ⟨hu, _⟩
    · exact Or.inl (by rw [hb2_k, case3_eps_zpow_zero hε (by simpa), mul_one])
    · exact Or.inr (by rw [hb2_k, case3_eps_zpow_half hε hε_half (by simpa)]; ring),
    hcA_eq, hcB_eq, fun k ↦ ?_, ?_⟩
  · have hlt : τ k < 3 := hm3 ▸ (hLk k).1
    have hne1 : τ k ≠ 1 := fun h1 ↦ Set.notMem_empty k (hK2_e hr3 ▸ h1)
    rcases (by omega : τ k = 0 ∨ τ k = 2) with h0 | h2
    · exact case3_hperm_tau0 hm3 hq1_div (he0 k h0) hε (by rw [ha3]; exact hq_even.neg_one_pow)
        (by linear_combination 2 * hcA_eq + 2 * hcB_eq + 2 * h2_half) (hL0 k h0)
    · obtain ⟨_, _, _, hπ⟩ | ⟨hbad, _⟩ := hL1 k h2; swap; · omega
      rw [hπ, he1 k h2, Int.cast_natCast, zero_add]
  · obtain ⟨s, hs_d, hq1, h1, h2⟩ := case3_resolve_s_pair hd hm3 h2d hj₁ hj₂ (Nat.zero_le 1) le_rfl
      (by push_cast; linear_combination hcA_eq + hcB_eq + h2_half)
      (by push_cast; linear_combination 2 * hcB_eq - hcA_eq)
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> try omega
    · exact Or.inl ⟨by omega, by rw [show 1 + j₁ * 3 = (q + 1) / 3 by omega,
        show 2 + j₂ * 3 = (q + 1) / 6 by omega]⟩
    · exact Or.inr ⟨by omega, by rw [show 1 + j₁ * 3 = 2 * (q + 1) / 3 by omega,
        show 2 + j₂ * 3 = 5 * (q + 1) / 6 by omega]⟩

/-- **Lemma 4.9**: when $K_0 \neq \emptyset$ and $K_2 \neq \emptyset$ ($(q + 1) / d = 3$,
$i_1 = 1$, $i_2 = 2$), we have $r \equiv 0 \pmod 3$, $2 \mid d$, $K_0$ and $K_2$ form the two
cosets of $2\mathbb{Z}/d\mathbb{Z}$ in $\mathbb{Z}/d\mathbb{Z}$, $a^3 = \pm 1$, $b = -a^{-1}$,
$2 j_1 - j_2 \equiv d / 2 \pmod d$, $2 j_2 - j_1 + 1 \equiv d / 2 \pmod d$,
$\pi(k) + e_k k = r k$ for all $k \in \mathbb{Z} / d \mathbb{Z}$, and $h(X)$ has one of the two
explicit forms with $q \equiv 5$ or $11 \pmod{18}$. -/
theorem trinomial_case3_K0_K2 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3)
    {ε : E} (hε : IsPrimitiveRoot ε d) {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < d) (hj₂ : j₂ < d) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    {r : ℕ} {e : ZMod d → ℤ} {π : ZMod d → ZMod d} {lam : ZMod d → E}
    {τ : ZMod d → ℕ} (he_cop : ∀ k, Int.gcd (e k) 3 = 1)
    (hlam : ∀ k, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k, (1 + C (a * ε ^ (j₁ * k.val)) * X ^ 1 +
        C (b * ε ^ (j₂ * k.val)) * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 (τ k) (lam k))
    (he0 : ∀ k, τ k = 0 → e k = (r : ℤ) - 2) (he1 : ∀ k, τ k = 2 → e k = (r : ℤ))
    (he2 : ∀ k, τ k = 1 → e k = (r : ℤ) - 1)
    (hK₀ : {k : ZMod d | τ k = 0}.Nonempty) (hK₂ : {k : ZMod d | τ k = 1}.Nonempty) :
    r % 3 = 0 ∧ 2 ∣ d ∧
      (({k : ZMod d | τ k = 0} = {k : ZMod d | ∃ m : ZMod d, k = 2 * m} ∧
          {k : ZMod d | τ k = 1} = {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m}) ∨
        ({k : ZMod d | τ k = 0} = {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m} ∧
          {k : ZMod d | τ k = 1} = {k : ZMod d | ∃ m : ZMod d, k = 2 * m})) ∧
      (a ^ 3 = 1 ∨ a ^ 3 = -1) ∧ b = -a⁻¹ ∧
      (2 * (j₁ : ZMod d) - (j₂ : ZMod d) = ((d / 2 : ℕ) : ZMod d)) ∧
      (2 * (j₂ : ZMod d) - (j₁ : ZMod d) + 1 = ((d / 2 : ℕ) : ZMod d)) ∧
      (∀ k : ZMod d, π k + (e k : ZMod d) * k = (r : ZMod d) * k) ∧
      ((q % 18 = 5 ∧ 1 + C a * X ^ (1 + j₁ * 3) + C b * X ^ (2 + j₂ * 3) =
          (1 + C a * X ^ ((q + 1) / 6) + C b * X ^ (5 * (q + 1) / 6) : E[X])) ∨
        (q % 18 = 11 ∧ 1 + C a * X ^ (1 + j₁ * 3) + C b * X ^ (2 + j₂ * 3) =
          (1 + C a * X ^ (5 * (q + 1) / 6) + C b * X ^ ((q + 1) / 6) : E[X]))) := by
  obtain ⟨hd_pos, hε_ne, hK1_e, hK2_e, hK0_e⟩ := case3_tau_split_setup hd hε he_cop he0 he1 he2
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hr3 : r % 3 = 0 := by
    by_contra hne; rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with h1 | h2
    · obtain ⟨k₂, hk₂⟩ := hK₂; exact Set.notMem_empty k₂ (hK2_e h1 ▸ hk₂)
    · obtain ⟨k₀, hk₀⟩ := hK₀; exact Set.notMem_empty k₀ (hK0_e h2 ▸ hk₀)
  have hL0 (k : ZMod d) (hk : τ k = 0) :=
    trinomial_case3_tau_zero hq hd hε hσ zero_lt_one one_lt_two ha k (π k) (hlam k) (hk ▸ hLk k)
  have hL2 (k : ZMod d) (hk : τ k = 1) := trinomial_case3_tau_pos hq hd hε hσ zero_lt_one
    one_lt_two (by omega) ha hb k (π k) (by omega) (hlam k) (hk ▸ hLk k)
  have ⟨k₀, hk₀⟩ := hK₀; have ⟨k₂, hk₂⟩ := hK₂; obtain ⟨_, hb_k₀, _⟩ := hL0 k₀ hk₀
  obtain ⟨hbad, _⟩ | ⟨_, _, ha_k₂, _⟩ := hL2 k₂ hk₂; · omega
  obtain ⟨ha3_k, hb2_k⟩ :=
    (trinomial_case3_coeff_equiv_02 hq hd hm3 hε ha hb j₁ j₂ k₀ k₂).mp ⟨hb_k₀, ha_k₂⟩
  let cA : ZMod d := 2 * (j₁ : ZMod d) - (j₂ : ZMod d)
  let cB : ZMod d := 2 * (j₂ : ZMod d) - (j₁ : ZMod d) + 1
  obtain ⟨h2d, hcA_eq, hcB_eq, huv, hKA, hKB⟩ := two_coset_partition_even_d
    (case3_two_of_three_univ (v₀ := 0) (v₁ := 1) (v₂ := 2)
      (fun k ↦ hm3 ▸ (hLk k).1) (by omega) (hK1_e hr3)) hK₀ hK₂
    (fun (hc0 : cA = 0) ↦ case3_mixed_contra hε hε_ne hb2_k ha3_k k₂ (case3_mixed_cop_k hm3 hLk k₂)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination (k₀ - k₂) * hc0)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination -2 * (k₀ - k₂) * hc0))
    (fun (hc0 : cB = 0) ↦ case3_mixed_contra hε hε_ne hb2_k ha3_k k₀ (case3_mixed_cop_k hm3 hLk k₀)
      (by push_cast [ZMod.natCast_zmod_val]; ring)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination (k₀ - k₂) * hc0))
    (fun k hk ↦ case3_eps_zpow_const hd_pos hε cA (2 * (j₁ : ℤ) - (j₂ : ℤ)) (by push_cast; rfl)
      (mul_left_cancel₀ (zpow_ne_zero _ ha) ((hL0 k hk).2.1.symm.trans hb_k₀)))
    (fun k hk ↦ by
      obtain ⟨hbad, _⟩ | ⟨_, _, ha_k, _⟩ := hL2 k hk; · omega
      exact case3_eps_zpow_const hd_pos hε cB (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) (by push_cast; rfl)
        (mul_left_cancel₀ (zpow_ne_zero _ hb) (ha_k.symm.trans ha_k₂)))
  obtain ⟨hε_half, h2_half, hq1_div, hq_even⟩ := case3_three_even_props hq hd hm3 h2d hε
  obtain ⟨ha3_pm, hb_inv⟩ : (a ^ 3 = 1 ∨ a ^ 3 = -1) ∧ b = -a⁻¹ := by
    rcases huv with ⟨hu0, hw⟩ | ⟨hu, hw0⟩
    · have ha3 : a ^ 3 = -1 := by
        rw [ha3_k]; refine case3_eps_zpow_half hε hε_half ?_; push_cast [ZMod.natCast_zmod_val]
        change -2 * (cA * k₀) - (cB * k₂) = ((d / 2 : ℕ) : ZMod d); rw [hu0, hw]
        linear_combination -h2_half
      exact ⟨Or.inr ha3, mul_right_cancel₀ ha (by rw [hb2_k, case3_eps_zpow_zero hε (by simpa),
        mul_one, ← pow_succ, ha3, neg_mul, inv_mul_cancel₀ ha])⟩
    · have ha3 : a ^ 3 = 1 := by
        rw [ha3_k]; refine case3_eps_zpow_zero hε ?_; push_cast [ZMod.natCast_zmod_val]
        change -2 * (cA * k₀) - (cB * k₂) = 0; rw [hu, hw0]; linear_combination -h2_half
      exact ⟨Or.inl ha3, mul_right_cancel₀ ha (by rw [hb2_k, case3_eps_zpow_half hε hε_half
        (by simpa), show a ^ 2 * -1 * a = -(a ^ 3) by ring, ha3, neg_mul, inv_mul_cancel₀ ha])⟩
  have ha6 : (a ^ 3) ^ (q - 1) = 1 := by
    rcases ha3_pm with h1 | hm1 <;> [rw [h1, one_pow]; rw [hm1, hq_even.neg_one_pow]]
  refine ⟨hr3, h2d, case3_two_cosets_eq h2d hcA_eq hcB_eq huv hKA hKB, ha3_pm, hb_inv, hcA_eq,
    hcB_eq, fun k ↦ ?_, ?_⟩
  · have hlt : τ k < 3 := hm3 ▸ (hLk k).1
    have hne2 : τ k ≠ 2 := fun h2 ↦ Set.notMem_empty k (hK1_e hr3 ▸ h2)
    rcases (by omega : τ k = 0 ∨ τ k = 1) with h0 | h1
    · exact case3_hperm_tau0 hm3 hq1_div (he0 k h0) hε ha6
        (by linear_combination 4 * hcA_eq + 2 * hcB_eq + 3 * h2_half) (hL0 k h0)
    · exact case3_hperm_tau2 hm3 hq1_div (he2 k h1) hε (by rw [hb_inv,
          show ((-a⁻¹) ^ 3) ^ (q - 1) = (-(a ^ 3)⁻¹) ^ (q - 1) by ring, hq_even.neg_pow,
          show ((a ^ 3)⁻¹) ^ (q - 1) = ((a ^ 3) ^ (q - 1))⁻¹ by ring, ha6, inv_one])
        (by linear_combination 2 * hcA_eq + 4 * hcB_eq + 3 * h2_half) (hL2 k h1)
  · obtain ⟨s, hs_d, hq1, h1, h2⟩ := case3_resolve_s_pair hd hm3 h2d hj₁ hj₂ le_rfl le_rfl
      (by push_cast; linear_combination 2 * hcA_eq + hcB_eq + h2_half)
      (by push_cast; linear_combination hcA_eq + 2 * hcB_eq + h2_half)
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> try omega
    · exact Or.inl ⟨by omega, by rw [show 1 + j₁ * 3 = (q + 1) / 6 by omega,
        show 2 + j₂ * 3 = 5 * (q + 1) / 6 by omega]⟩
    · exact Or.inr ⟨by omega, by rw [show 1 + j₁ * 3 = 5 * (q + 1) / 6 by omega,
        show 2 + j₂ * 3 = (q + 1) / 6 by omega]⟩

/-- **Lemma 4.10**: when $K_1 \neq \emptyset$ and $K_2 \neq \emptyset$ ($(q + 1) / d = 3$,
$i_1 = 1$, $i_2 = 2$), we have $r \equiv -1 \pmod 3$, $2 \mid d$, $K_1$ and $K_2$ form the two
cosets of $2\mathbb{Z}/d\mathbb{Z}$ in $\mathbb{Z}/d\mathbb{Z}$, $b^3 = -1$, $a = \pm b^{-1}$,
$j_1 + j_2 + 1 \equiv d / 2 \pmod d$, $2 j_2 - j_1 + 1 \equiv d / 2 \pmod d$,
$\pi(k) + e_k k = r k$ for all $k \in \mathbb{Z} / d \mathbb{Z}$, and $h(X)$ has one of the two
explicit forms with $q \equiv 5$ or $11 \pmod{18}$. -/
theorem trinomial_case3_K1_K2 {E : Type*} [Field E] [Finite E] {q d : ℕ}
    (hq : Nat.card E = q ^ 2) (hd : d ∣ q + 1) (hm3 : (q + 1) / d = 3)
    {ε : E} (hε : IsPrimitiveRoot ε d) {σ : E →+* E} (hσ : ∀ x : E, σ x = x ^ q)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < d) (hj₂ : j₂ < d) {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    {r : ℕ} {e : ZMod d → ℤ} {π : ZMod d → ZMod d} {lam : ZMod d → E}
    {τ : ZMod d → ℕ} (he_cop : ∀ k, Int.gcd (e k) 3 = 1)
    (hlam : ∀ k, lam k ∈ cosetOfUnity (q + 1) d ε (π k))
    (hLk : ∀ k, (1 + C (a * ε ^ (j₁ * k.val)) * X ^ 1 +
        C (b * ε ^ (j₂ * k.val)) * X ^ 2 : E[X]) ∈ cosetPolyClass q d ε σ k 2 (τ k) (lam k))
    (he0 : ∀ k, τ k = 0 → e k = (r : ℤ) - 2) (he1 : ∀ k, τ k = 2 → e k = (r : ℤ))
    (he2 : ∀ k, τ k = 1 → e k = (r : ℤ) - 1)
    (hK₁ : {k : ZMod d | τ k = 2}.Nonempty) (hK₂ : {k : ZMod d | τ k = 1}.Nonempty) :
    r % 3 = 2 ∧ 2 ∣ d ∧
      (({k : ZMod d | τ k = 2} = {k : ZMod d | ∃ m : ZMod d, k = 2 * m} ∧
          {k : ZMod d | τ k = 1} = {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m}) ∨
        ({k : ZMod d | τ k = 2} = {k : ZMod d | ∃ m : ZMod d, k = 1 + 2 * m} ∧
          {k : ZMod d | τ k = 1} = {k : ZMod d | ∃ m : ZMod d, k = 2 * m})) ∧
      b ^ 3 = -1 ∧ (a = b⁻¹ ∨ a = -b⁻¹) ∧
      ((j₁ : ZMod d) + (j₂ : ZMod d) + 1 = ((d / 2 : ℕ) : ZMod d)) ∧
      (2 * (j₂ : ZMod d) - (j₁ : ZMod d) + 1 = ((d / 2 : ℕ) : ZMod d)) ∧
      (∀ k : ZMod d, π k + (e k : ZMod d) * k = (r : ZMod d) * k) ∧
      ((q % 18 = 5 ∧ 1 + C a * X ^ (1 + j₁ * 3) + C b * X ^ (2 + j₂ * 3) =
          (1 + C a * X ^ ((q + 1) / 6) + C b * X ^ ((q + 1) / 3) : E[X])) ∨
        (q % 18 = 11 ∧ 1 + C a * X ^ (1 + j₁ * 3) + C b * X ^ (2 + j₂ * 3) =
          (1 + C a * X ^ (5 * (q + 1) / 6) + C b * X ^ (2 * (q + 1) / 3) : E[X]))) := by
  obtain ⟨hd_pos, hε_ne, hK1_e, hK2_e, hK0_e⟩ := case3_tau_split_setup hd hε he_cop he0 he1 he2
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hr3 : r % 3 = 2 := by
    by_contra hne; rcases (by omega : r % 3 = 0 ∨ r % 3 = 1) with h0 | h1
    · obtain ⟨k₁, hk₁⟩ := hK₁; exact Set.notMem_empty k₁ (hK1_e h0 ▸ hk₁)
    · obtain ⟨k₂, hk₂⟩ := hK₂; exact Set.notMem_empty k₂ (hK2_e h1 ▸ hk₂)
  have hLp (k : ZMod d) {t : ℕ} (ht : 0 < t) (hk : τ k = t) := trinomial_case3_tau_pos hq hd hε hσ
    zero_lt_one one_lt_two (by omega) ha hb k (π k) ht (hlam k) (hk ▸ hLk k)
  have hL1 (k : ZMod d) (hk : τ k = 2) := hLp k (by decide) hk
  have hL2 (k : ZMod d) (hk : τ k = 1) := hLp k zero_lt_one hk
  have ⟨k₁, hk₁⟩ := hK₁; have ⟨k₂, hk₂⟩ := hK₂
  obtain ⟨_, _, ha_k₁, _⟩ | ⟨hbad, _⟩ := hL1 k₁ hk₁; swap; · omega
  obtain ⟨hbad, _⟩ | ⟨_, _, ha_k₂, _⟩ := hL2 k₂ hk₂; · omega
  obtain ⟨hb3_k, ha_inv_k⟩ :=
    (trinomial_case3_coeff_equiv_12 hq hd hm3 hε ha hb j₁ j₂ k₁ k₂).mp ⟨ha_k₁, ha_k₂⟩
  let cA : ZMod d := (j₁ : ZMod d) + (j₂ : ZMod d) + 1
  let cB : ZMod d := 2 * (j₂ : ZMod d) - (j₁ : ZMod d) + 1
  have ha3_k : a ^ 3 = ε ^ (-2 * (((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ)) +
      (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k₂.val : ℤ)) := by
    rw [ha_inv_k, mul_pow, inv_pow, hb3_k, ← zpow_neg, ← zpow_natCast (ε ^ _) 3, ← zpow_mul,
      ← zpow_add₀ hε_ne]; congr 1; push_cast; ring
  have hb2_k : b = a ^ 2 * ε ^ ((((j₁ : ℤ) + (j₂ : ℤ) + 1) * (k₁.val : ℤ)) -
      (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) * (k₂.val : ℤ)) := mul_right_cancel₀ (pow_ne_zero 2 hb) (by
    rw [show b * b ^ 2 = b ^ 3 by ring, hb3_k, ha_inv_k, mul_pow, ← zpow_natCast (ε ^ _) 2,
      ← zpow_mul, show ∀ x y : E, b⁻¹ ^ 2 * x * y * b ^ 2 = (b⁻¹ * b) ^ 2 * (x * y) by
        intro x y; ring,
      inv_mul_cancel₀ hb, one_pow, one_mul, ← zpow_add₀ hε_ne]; congr 1; push_cast; ring)
  obtain ⟨h2d, hcA_eq, hcB_eq, huv, hKA, hKB⟩ := two_coset_partition_even_d
    (case3_two_of_three_univ (v₀ := 2) (v₁ := 1) (v₂ := 0)
      (fun k ↦ hm3 ▸ (hLk k).1) (by omega) (hK0_e hr3)) hK₁ hK₂
    (fun (hc0 : cA = 0) ↦ case3_mixed_contra hε hε_ne hb2_k ha3_k k₂ (case3_mixed_cop_k hm3 hLk k₂)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination (k₁ - k₂) * hc0)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination (-2 * k₁ + 2 * k₂) * hc0))
    (fun (hc0 : cB = 0) ↦ case3_mixed_contra hε hε_ne hb2_k ha3_k k₁ (case3_mixed_cop_k hm3 hLk k₁)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination (k₁ - k₂) * hc0)
      (by push_cast [ZMod.natCast_zmod_val]; linear_combination (-k₁ + k₂) * hc0))
    (fun k hk ↦ by
      obtain ⟨_, _, ha_k, _⟩ | ⟨hbad, _⟩ := hL1 k hk; swap; · omega
      exact case3_const_of_neg_zpow hd_pos hε hb cA ((j₁ : ℤ) + (j₂ : ℤ) + 1) (by push_cast; rfl)
        (by simpa only [neg_mul] using ha_k.symm.trans ha_k₁))
    (fun k hk ↦ by
      obtain ⟨hbad, _⟩ | ⟨_, _, ha_k, _⟩ := hL2 k hk; · omega
      exact case3_eps_zpow_const hd_pos hε cB (2 * (j₂ : ℤ) - (j₁ : ℤ) + 1) (by push_cast; rfl)
        (mul_left_cancel₀ (zpow_ne_zero _ hb) (ha_k.symm.trans ha_k₂)))
  obtain ⟨hε_half, h2_half, hq1_div, hq_even⟩ := case3_three_even_props hq hd hm3 h2d hε
  have hb3 : b ^ 3 = -1 := by
    rw [hb3_k]; refine case3_eps_zpow_half hε hε_half ?_; push_cast [ZMod.natCast_zmod_val]
    change -(cA * k₁) - (cB * k₂) = ((d / 2 : ℕ) : ZMod d)
    rcases huv with ⟨hu0, hw⟩ | ⟨hu, hw0⟩ <;> [rw [hu0, hw]; rw [hu, hw0]] <;>
      linear_combination -h2_half
  refine ⟨hr3, h2d, case3_two_cosets_eq h2d hcA_eq hcB_eq huv hKA hKB, hb3, by
    rcases huv with ⟨hu0, _⟩ | ⟨hu, _⟩
    · exact Or.inl (by rw [ha_inv_k, case3_eps_zpow_zero hε
        (by push_cast [ZMod.natCast_zmod_val]; linear_combination -hu0), mul_one])
    · exact Or.inr (by rw [ha_inv_k, case3_eps_zpow_half hε hε_half
        (by push_cast [ZMod.natCast_zmod_val]; linear_combination -hu - h2_half)]; ring),
    hcA_eq, hcB_eq, fun k ↦ ?_, ?_⟩
  · have hlt : τ k < 3 := hm3 ▸ (hLk k).1
    rcases (by omega : τ k = 0 ∨ τ k = 2 ∨ τ k = 1) with h0 | h2 | h1
    · exact False.elim (Set.notMem_empty k (hK0_e hr3 ▸ h0))
    · obtain ⟨_, _, _, hπ⟩ | ⟨hbad, _⟩ := hL1 k h2; swap; · omega
      rw [hπ, he1 k h2, Int.cast_natCast, zero_add]
    · exact case3_hperm_tau2 hm3 hq1_div (he2 k h1) hε (by rw [hb3]; exact hq_even.neg_one_pow)
        (by linear_combination 2 * (hcA_eq + hcB_eq - h2_half) + 4 * h2_half) (hL2 k h1)
  · obtain ⟨s, hs_d, hq1, h1, h2⟩ := case3_resolve_s_pair hd hm3 h2d hj₁ hj₂ le_rfl (Nat.zero_le 1)
      (by push_cast; linear_combination 2 * hcA_eq - hcB_eq)
      (by push_cast; linear_combination hcA_eq + hcB_eq - h2_half + 2 * h2_half)
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> try omega
    · exact Or.inl ⟨by omega, by rw [show 1 + j₁ * 3 = (q + 1) / 6 by omega,
        show 2 + j₂ * 3 = (q + 1) / 3 by omega]⟩
    · exact Or.inr ⟨by omega, by rw [show 1 + j₁ * 3 = 5 * (q + 1) / 6 by omega,
        show 2 + j₂ * 3 = 2 * (q + 1) / 3 by omega]⟩

/-- **Remark 4.11**: every trinomial $h(X)$ arising in Lemmas 4.8–4.10 satisfies
$\gcd(h(X), X^{q + 1} - 1) = 1$. -/
theorem trinomial_case3_mixed_isCoprime {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hq6 : 6 ∣ q + 1) {a b : E} (h : E[X])
    (hcase :
      (a ^ 3 = -1 ∧ (b = a ^ 2 ∨ b = -a ^ 2) ∧
        (h = 1 + C a * X ^ ((q + 1) / 3) + C b * X ^ ((q + 1) / 6) ∨
          h = 1 + C a * X ^ (2 * (q + 1) / 3) + C b * X ^ (5 * (q + 1) / 6))) ∨
      ((a ^ 3 = 1 ∨ a ^ 3 = -1) ∧ b = -a⁻¹ ∧
        (h = 1 + C a * X ^ ((q + 1) / 6) + C b * X ^ (5 * (q + 1) / 6) ∨
          h = 1 + C a * X ^ (5 * (q + 1) / 6) + C b * X ^ ((q + 1) / 6))) ∨
      (b ^ 3 = -1 ∧ (a = b⁻¹ ∨ a = -b⁻¹) ∧
        (h = 1 + C a * X ^ ((q + 1) / 6) + C b * X ^ ((q + 1) / 3) ∨
          h = 1 + C a * X ^ (5 * (q + 1) / 6) + C b * X ^ (2 * (q + 1) / 3)))) :
    IsCoprime h (X ^ (q + 1) - 1 : E[X]) := by
  have h2 : (2 : E) ≠ 0 :=
    two_ne_zero_of_odd_card hq (odd_of_even_dvd_add_one hq6 (by decide : 2 ∣ 6))
  rcases hq6 with ⟨m, hm⟩
  obtain ⟨hm1, hm2, hm4, hm5⟩ : (q + 1) / 6 = m ∧ (q + 1) / 3 = 2 * m ∧
      2 * (q + 1) / 3 = 4 * m ∧ 5 * (q + 1) / 6 = 5 * m := by omega
  refine isCoprime_X_pow_sub_one_of_six_root h2 fun {K} _ _ x hxq hhx ↦ ?_
  rw [hm] at hxq
  have hx6 : (x ^ m) ^ 6 = 1 := by rw [← pow_mul, mul_comm m 6, ← hxq]
  have hx5_6 : (x ^ (5 * m)) ^ 6 = 1 := by
    rw [← pow_mul, show 5 * m * 6 = 6 * m * 5 by ring, pow_mul, hxq, one_pow]
  have hx5_2 : (x ^ (5 * m)) ^ 2 = x ^ (4 * m) := by
    rw [← pow_mul, show 5 * m * 2 = m * 6 + 4 * m by ring, pow_add, pow_mul, hx6, one_mul]
  have hneg_cube {c₁ c₂ : E} (hc₁ : c₁ ^ 3 = -1) (hc₂ : c₂ = c₁ ^ 2 ∨ c₂ = -c₁ ^ 2) {z : K}
      (hz6 : z ^ 6 = 1) (heval : 1 + algebraMap E K c₁ * z ^ 2 + algebraMap E K c₂ * z = 0) :
      ∃ Y : K, Y ^ 6 = 1 ∧ (Y ^ 2 - Y - 1 = 0 ∨ Y ^ 2 + Y - 1 = 0) := by
    have hc₁3 : (algebraMap E K c₁) ^ 3 = -1 := by rw [← map_pow, hc₁, map_neg, map_one]
    have hc₁4 : (algebraMap E K c₁) ^ 4 = -(algebraMap E K c₁) := by
      rw [pow_succ, hc₁3, neg_one_mul]
    refine ⟨algebraMap E K c₁ ^ 2 * z, by
      rw [show (algebraMap E K c₁ ^ 2 * z) ^ 6 = ((algebraMap E K c₁) ^ 3) ^ 4 * z ^ 6 by ring,
        hc₁3, hz6]; ring, ?_⟩
    rcases hc₂ with rfl | rfl <;> [left; right] <;>
      · have he' := heval; simp only [map_neg, map_pow] at he'
        linear_combination -he' + mul_pow (algebraMap E K c₁ ^ 2) z 2 +
          z ^ 2 * (pow_mul (algebraMap E K c₁) 2 2).symm + z ^ 2 * hc₁4
  have hinv_cube {c₁ c₂ : E} (hc₁ : c₁ ^ 3 = 1 ∨ c₁ ^ 3 = -1) (hc₂ : c₂ = -c₁⁻¹)
      (heval : 1 + algebraMap E K c₁ * x ^ m + algebraMap E K c₂ * x ^ (5 * m) = 0) :
      ∃ Y : K, Y ^ 6 = 1 ∧ (Y ^ 2 - Y - 1 = 0 ∨ Y ^ 2 + Y - 1 = 0) := by
    have hc₁6 : c₁ ^ 6 = 1 := by
      rw [show c₁ ^ 6 = (c₁ ^ 3) ^ 2 by ring]
      rcases hc₁ with h1 | hm1 <;> [rw [h1, one_pow]; (rw [hm1]; norm_num)]
    have hc₂5 : c₂ = -(c₁ ^ 5) := by
      have hc₁0 : c₁ ≠ 0 := fun h0 ↦ by rcases hc₁ with h1 | hm1 <;> simp [h0] at *
      rw [hc₂]; exact mul_right_cancel₀ hc₁0
        (by rw [neg_mul, inv_mul_cancel₀ hc₁0, neg_mul, show c₁ ^ 5 * c₁ = c₁ ^ 6 by ring, hc₁6])
    let Y : K := -(algebraMap E K c₁ * x ^ m)
    have hY6 : Y ^ 6 = 1 := by
      rw [show Y ^ 6 = algebraMap E K (c₁ ^ 6) * (x ^ m) ^ 6 by dsimp only [Y]; rw [map_pow]; ring,
        hc₁6, map_one, hx6, mul_one]
    have h0 : 1 - Y + Y ^ 5 = 0 := by
      have heval' := heval; rw [hc₂5, map_neg, map_pow] at heval'
      dsimp only [Y]; rw [Odd.neg_pow (by decide : Odd 5), mul_pow, ← pow_mul, mul_comm m 5]
      linear_combination heval'
    exact ⟨Y, hY6, Or.inl (by linear_combination hY6 - Y * h0)⟩
  have hb2_of_inv {c₁ c₂ : E} (hc₂ : c₂ ^ 3 = -1) (hc₁ : c₁ = c₂⁻¹ ∨ c₁ = -c₂⁻¹) :
      c₁ = c₂ ^ 2 ∨ c₁ = -c₂ ^ 2 := by
    have hc₂0 : c₂ ≠ 0 := fun h0 ↦ by simp [h0] at hc₂
    rcases hc₁ with rfl | rfl
    · exact Or.inr (mul_right_cancel₀ hc₂0 (by
        rw [inv_mul_cancel₀ hc₂0, neg_mul, ← pow_succ, hc₂, neg_neg]))
    · exact Or.inl (mul_right_cancel₀ hc₂0 (by rw [neg_mul, inv_mul_cancel₀ hc₂0, ← pow_succ, hc₂]))
  have heval_eq {e₁ e₂ : ℕ} (hh : h = 1 + C a * X ^ e₁ + C b * X ^ e₂) :
      1 + algebraMap E K a * x ^ e₁ + algebraMap E K b * x ^ e₂ = 0 := by
    rw [hh] at hhx; simpa only [map_add, map_one, map_mul, aeval_C, aeval_X_pow] using hhx
  rcases hcase with ⟨ha3, hb_pm, hh | hh⟩ | ⟨ha3_pm, hb_inv, hh | hh⟩ | ⟨hb3, ha_pm, hh | hh⟩
  · exact hneg_cube ha3 hb_pm hx6
      (by have h0 := heval_eq hh; rwa [hm2, hm1, mul_comm 2 m, pow_mul] at h0)
  · exact hneg_cube ha3 hb_pm hx5_6 (by have h0 := heval_eq hh; rwa [hm4, hm5, ← hx5_2] at h0)
  · exact hinv_cube ha3_pm hb_inv (by have h0 := heval_eq hh; rwa [hm1, hm5] at h0)
  · have h0 := heval_eq hh; rw [hm5, hm1] at h0; refine hinv_cube (c₁ := b) (c₂ := a) (by
      rcases ha3_pm with h1 | hm1
      · exact Or.inr (by rw [hb_inv, Odd.neg_pow (by decide : Odd 3), inv_pow, h1, inv_one])
      · exact Or.inl (by
          rw [hb_inv, Odd.neg_pow (by decide : Odd 3), inv_pow, hm1, inv_neg, inv_one, neg_neg]))
      (by rw [hb_inv, inv_neg, inv_inv, neg_neg]) (by linear_combination h0)
  · exact hneg_cube hb3 (hb2_of_inv hb3 ha_pm) hx6
      (by have h0 := heval_eq hh; rw [hm1, hm2, mul_comm 2 m, pow_mul] at h0; linear_combination h0)
  · exact hneg_cube hb3 (hb2_of_inv hb3 ha_pm) hx5_6
      (by have h0 := heval_eq hh; rw [hm5, hm4, ← hx5_2] at h0; linear_combination h0)
end TrinomialCase3
end Papers.arxiv_2204_01545

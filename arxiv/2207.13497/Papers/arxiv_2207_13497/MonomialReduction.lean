module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13497.TwoVarFrobenius

/-!
# Monomial Subfunction Reduction (`Proposition prop:firststep`)

Formalization of Proposition `\label{prop:firststep}` from Section 4 of
Faruk Göloğlu and Lukas Kölsch, *Counting the number of non-isotopic Taniguchi semifields*
(`arXiv:2207.13497`):

If $(N, L, M)$ is an Albert isotopism between $T(q_1, \alpha, a, b)$ and
$T(q_2, \alpha', a', b')$ with $0 < k_1 < m/2$ and $0 < k_2 \le m/2$ such that all nonzero
subfunctions of $L$ and $M$ are monomials of the same degree, then $N_2 = N_3 = L_2 = L_3 =
M_2 = M_3 = 0$, all remaining subfunctions $N_1, N_4, L_1, L_4, M_1, M_4$ are nonzero monomials
of the same Frobenius degree $p^t$, and $k_1 = k_2$.

## Main declarations

- `isotopy_monomial_reduction_firststep`: diagonalization and degree-matching of `(N, L, M)`
  (`Proposition prop:firststep`).

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Proposition `\label{prop:firststep}`: `isotopy_monomial_reduction_firststep`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section FirstStep

private lemma false_of_alpha_three_k {p m k₁ : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] {α a b : F} (hp₁ : IsTaniguchiParam p m k₁ F α a b) (hm3 : m = 3 * k₁)
    (hprod : α ^ (1 + p ^ k₁ + p ^ (2 * k₁)) = -1) : False := by
  classical
  let s : ℕ := 1 + p ^ k₁ + p ^ (2 * k₁)
  have hs_pos : 0 < s := by positivity
  have hu_pow : (-α) ^ s = 1 := by
    rcases hp₁.prime.eq_two_or_odd with hp2 | hodd
    · subst hp2
      have hchar : CharP F 2 := hp₁.charP
      rw [CharTwo.neg_eq, hprod, CharTwo.neg_eq]
    · have hp_odd : Odd p := Nat.odd_iff.mpr hodd
      have hs_odd : Odd s :=
        (odd_one.add_odd hp_odd.pow).add_odd hp_odd.pow
      rw [Odd.neg_pow hs_odd, hprod, neg_neg]
  let u : Fˣ := Units.mk0 (-α) (neg_ne_zero.mpr hp₁.alpha_ne_zero)
  have hu_s : u ^ s = 1 := Units.ext (by simpa [u] using hu_pow)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = p ^ m - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hp₁.card_eq]
  obtain ⟨e, he⟩ := hg u
  have hm_fac : p ^ m - 1 = (p ^ k₁ - 1) * s := by
    have h3k : p ^ m = p ^ k₁ * p ^ (2 * k₁) := by
      rw [hm3, show 3 * k₁ = k₁ + 2 * k₁ by omega, pow_add]
    have hp_pos : 1 ≤ p ^ k₁ := Nat.one_le_pow _ _ hp₁.prime.pos
    have hp3_pos : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp₁.prime.pos
    zify [hp_pos, hp3_pos]
    have h2k : (p : ℤ) ^ (2 * k₁) = (p : ℤ) ^ k₁ * (p : ℤ) ^ k₁ := by rw [two_mul, pow_add]
    have h3k' : (p : ℤ) ^ m = (p : ℤ) ^ k₁ * (p : ℤ) ^ (2 * k₁) := by exact_mod_cast h3k
    dsimp [s]
    rw [h3k', h2k]
    ring
  have hpow_z : g ^ (e * (s : ℤ)) = 1 := by
    dsimp only at he
    rw [zpow_mul, he, zpow_natCast, hu_s]
  have hdvd_z : (orderOf g : ℤ) ∣ e * (s : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr hpow_z
  rw [hord, hm_fac] at hdvd_z
  push_cast at hdvd_z
  have hdvd_e : ((p ^ k₁ - 1 : ℕ) : ℤ) ∣ e :=
    Int.dvd_of_mul_dvd_mul_right (by omega : (s : ℤ) ≠ 0)
      (by simpa [mul_assoc] using hdvd_z)
  obtain ⟨q, hq⟩ := hdvd_e
  have hc_pow : ((g ^ q : Fˣ) : F) ^ (p ^ k₁ - 1) = -α := by
    have hu_eq : (g ^ q) ^ (p ^ k₁ - 1) = u := by
      dsimp only at he
      rw [← zpow_natCast (g ^ q), ← zpow_mul, mul_comm q, ← hq, he]
    simpa [u] using congrArg Units.val hu_eq
  exact hp₁.not_pow_sub_one ((g ^ q : Fˣ) : F) hc_pow

/-- `Proposition prop:firststep`: if `(N, L, M)` is an isotopism between `T(p^{k₁}, α, a, b)` and
`T(p^{k₂}, α', a', b')` with `0 < k₁ < m / 2` and `0 < k₂ ≤ m / 2` such that all nonzero
subfunctions of `L` and `M` are monomials of the same degree, then `k₁ = k₂` and either
`N₂ = N₃ = L₂ = L₃ = M₂ = M₃ = 0` with all remaining subfunctions nonzero monomials of the same
Frobenius degree `p ^ t`, or `m = 4 * k₁`, `a = a' = 0`, and `N₂ = N₃ = L₁ = L₄ = M₁ = M₄ = 0`
with `N₁, L₂, L₃, M₂, M₃` of degree `p ^ t` and `N₄` of degree `p ^ (t + 2 * k₁)`. -/
theorem isotopy_monomial_reduction_firststep {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k₁ F α a b) (hp₂ : IsTaniguchiParam p m k₂ F α' a' b')
    (hk₁ : 2 * k₁ < m) (hk₂ : 2 * k₂ ≤ m)
    (γ : NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k₁ α a b)
      (TaniguchiMul F p k₂ α' a' b'))
    (hL : HasSameDegreeMonomialSubfns (p := p) (m := m) F (conjByToProd γ.left.toLinearMap))
    (hM : HasSameDegreeMonomialSubfns (p := p) (m := m) F (conjByToProd γ.right.toLinearMap)) :
    k₁ = k₂ ∧
      ((∃ (a₁ d₁ a₂ d₂ a₃ d₃ : F) (t : Fin m),
          a₁ ≠ 0 ∧ d₁ ≠ 0 ∧ a₂ ≠ 0 ∧ d₂ ≠ 0 ∧ a₃ ≠ 0 ∧ d₃ ≠ 0 ∧
          conjByToProd γ.out.toLinearMap =
            blockLinearMap (monomialLinearMap p F a₁ t.val) 0 0 (monomialLinearMap p F d₁ t.val) ∧
          conjByToProd γ.left.toLinearMap =
            blockLinearMap (monomialLinearMap p F a₂ t.val) 0 0 (monomialLinearMap p F d₂ t.val) ∧
          conjByToProd γ.right.toLinearMap =
            blockLinearMap (monomialLinearMap p F a₃ t.val) 0 0 (monomialLinearMap p F d₃ t.val)) ∨
       (m = 4 * k₁ ∧ a = 0 ∧ a' = 0 ∧
        ∃ (a₁ d₁ b₂ c₂ b₃ c₃ : F) (t : Fin m),
          a₁ ≠ 0 ∧ d₁ ≠ 0 ∧ b₂ ≠ 0 ∧ c₂ ≠ 0 ∧ b₃ ≠ 0 ∧ c₃ ≠ 0 ∧
          conjByToProd γ.out.toLinearMap =
            blockLinearMap (monomialLinearMap p F a₁ t.val) 0 0
              (monomialLinearMap p F d₁ (t.val + 2 * k₁)) ∧
          conjByToProd γ.left.toLinearMap =
            blockLinearMap 0 (monomialLinearMap p F b₂ t.val) (monomialLinearMap p F c₂ t.val) 0 ∧
          conjByToProd γ.right.toLinearMap =
            blockLinearMap 0 (monomialLinearMap p F b₃ t.val)
              (monomialLinearMap p F c₃ t.val) 0)) := by
  classical
  have hm : 0 < m := hp₁.pos_m
  have hcard : Fintype.card F = p ^ m := hp₁.card_eq
  obtain ⟨a₂, b₂, c₂, d₂, t₂, hL_eq⟩ := hL
  obtain ⟨a₃, b₃, c₃, d₃, t₃, hM_eq⟩ := hM
  obtain ⟨n₁, hn₁, -⟩ :=
    exists_unique_frob_expansion F hcard (subfn11 (conjByToProd γ.out.toLinearMap))
  obtain ⟨n₂, hn₂, -⟩ :=
    exists_unique_frob_expansion F hcard (subfn12 (conjByToProd γ.out.toLinearMap))
  obtain ⟨n₃, hn₃, -⟩ :=
    exists_unique_frob_expansion F hcard (subfn21 (conjByToProd γ.out.toLinearMap))
  obtain ⟨n₄, hn₄, -⟩ :=
    exists_unique_frob_expansion F hcard (subfn22 (conjByToProd γ.out.toLinearMap))
  have hN_eval : ∀ x y : F,
      conjByToProd γ.out.toLinearMap (x, y) =
        (∑ j : Fin m, n₁ j * x ^ (p ^ j.val) + ∑ j : Fin m, n₂ j * y ^ (p ^ j.val),
         ∑ j : Fin m, n₃ j * x ^ (p ^ j.val) + ∑ j : Fin m, n₄ j * y ^ (p ^ j.val)) := by
    intro x y
    have hsub := blockLinearMap_subfn (conjByToProd γ.out.toLinearMap)
    have hpt := DFunLike.congr_fun hsub (x, y)
    simp only [blockLinearMap_apply] at hpt
    rw [← hpt, hn₁ x, hn₂ y, hn₃ x, hn₄ y]
  have hL_eval : ∀ x y : F,
      conjByToProd γ.left.toLinearMap (x, y) =
        (a₂ * x ^ (p ^ t₂.val) + b₂ * y ^ (p ^ t₂.val),
         c₂ * x ^ (p ^ t₂.val) + d₂ * y ^ (p ^ t₂.val)) := fun x y ↦ by
    simpa [blockLinearMap_apply, monomialLinearMap_apply] using DFunLike.congr_fun hL_eq (x, y)
  have hM_eval : ∀ u v : F,
      conjByToProd γ.right.toLinearMap (u, v) =
        (a₃ * u ^ (p ^ t₃.val) + b₃ * v ^ (p ^ t₃.val),
         c₃ * u ^ (p ^ t₃.val) + d₃ * v ^ (p ^ t₃.val)) := fun u v ↦ by
    simpa [blockLinearMap_apply, monomialLinearMap_apply] using DFunLike.congr_fun hM_eq (u, v)
  have hiso_fst : ∀ x y u v : F,
      (∑ j : Fin m, n₁ j *
        (x ^ (p ^ k₁) * u + α ^ (p ^ (2 * k₁)) * x * u ^ (p ^ k₁) -
          a * (x * v ^ (p ^ k₁) - α ^ (p ^ k₁) * u * y ^ (p ^ k₁)) -
          b * (y ^ (p ^ k₁) * v + α * y * v ^ (p ^ k₁))) ^ (p ^ j.val)) +
      (∑ j : Fin m, n₂ j * (x * v ^ (p ^ (2 * k₁)) + y ^ (p ^ (2 * k₁)) * u) ^ (p ^ j.val)) =
      (a₂ * x ^ (p ^ t₂.val) + b₂ * y ^ (p ^ t₂.val)) ^ (p ^ k₂) *
        (a₃ * u ^ (p ^ t₃.val) + b₃ * v ^ (p ^ t₃.val)) +
      α' ^ (p ^ (2 * k₂)) * (a₂ * x ^ (p ^ t₂.val) + b₂ * y ^ (p ^ t₂.val)) *
        (a₃ * u ^ (p ^ t₃.val) + b₃ * v ^ (p ^ t₃.val)) ^ (p ^ k₂) -
      a' * ((a₂ * x ^ (p ^ t₂.val) + b₂ * y ^ (p ^ t₂.val)) *
        (c₃ * u ^ (p ^ t₃.val) + d₃ * v ^ (p ^ t₃.val)) ^ (p ^ k₂) -
        α' ^ (p ^ k₂) * (a₃ * u ^ (p ^ t₃.val) + b₃ * v ^ (p ^ t₃.val)) *
        (c₂ * x ^ (p ^ t₂.val) + d₂ * y ^ (p ^ t₂.val)) ^ (p ^ k₂)) -
      b' * ((c₂ * x ^ (p ^ t₂.val) + d₂ * y ^ (p ^ t₂.val)) ^ (p ^ k₂) *
        (c₃ * u ^ (p ^ t₃.val) + d₃ * v ^ (p ^ t₃.val)) +
        α' * (c₂ * x ^ (p ^ t₂.val) + d₂ * y ^ (p ^ t₂.val)) *
        (c₃ * u ^ (p ^ t₃.val) + d₃ * v ^ (p ^ t₃.val)) ^ (p ^ k₂)) := by
    intro x y u v
    have hmul := congrArg (fun z ↦ z.toProd.1) (γ.map_mul' ⟨(x, y)⟩ ⟨(u, v)⟩)
    have hN1 := congrArg Prod.fst
      (hN_eval ((⟨(x, y)⟩ : TaniguchiMul F p k₁ α a b) * ⟨(u, v)⟩).toProd.1
        ((⟨(x, y)⟩ : TaniguchiMul F p k₁ α a b) * ⟨(u, v)⟩).toProd.2)
    have hL1 := hL_eval x y
    have hM1 := hM_eval u v
    simp only [conjByToProd_apply, LinearEquiv.coe_coe] at hN1 hL1 hM1
    rw [hmul, TaniguchiMul.ext hL1, TaniguchiMul.ext hM1] at hN1
    simpa [TaniguchiMul.toProd_mul_fst] using hN1.symm
  have hiso_snd : ∀ x y u v : F,
      (∑ j : Fin m, n₃ j *
        (x ^ (p ^ k₁) * u + α ^ (p ^ (2 * k₁)) * x * u ^ (p ^ k₁) -
          a * (x * v ^ (p ^ k₁) - α ^ (p ^ k₁) * u * y ^ (p ^ k₁)) -
          b * (y ^ (p ^ k₁) * v + α * y * v ^ (p ^ k₁))) ^ (p ^ j.val)) +
      (∑ j : Fin m, n₄ j * (x * v ^ (p ^ (2 * k₁)) + y ^ (p ^ (2 * k₁)) * u) ^ (p ^ j.val)) =
      (a₂ * x ^ (p ^ t₂.val) + b₂ * y ^ (p ^ t₂.val)) *
        (c₃ * u ^ (p ^ t₃.val) + d₃ * v ^ (p ^ t₃.val)) ^ (p ^ (2 * k₂)) +
      (c₂ * x ^ (p ^ t₂.val) + d₂ * y ^ (p ^ t₂.val)) ^ (p ^ (2 * k₂)) *
        (a₃ * u ^ (p ^ t₃.val) + b₃ * v ^ (p ^ t₃.val)) := by
    intro x y u v
    have hmul := congrArg (fun z ↦ z.toProd.2) (γ.map_mul' ⟨(x, y)⟩ ⟨(u, v)⟩)
    have hN2 := congrArg Prod.snd
      (hN_eval ((⟨(x, y)⟩ : TaniguchiMul F p k₁ α a b) * ⟨(u, v)⟩).toProd.1
        ((⟨(x, y)⟩ : TaniguchiMul F p k₁ α a b) * ⟨(u, v)⟩).toProd.2)
    have hL1 := hL_eval x y
    have hM1 := hM_eval u v
    simp only [conjByToProd_apply, LinearEquiv.coe_coe] at hN2 hL1 hM1
    rw [hmul, TaniguchiMul.ext hL1, TaniguchiMul.ext hM1] at hN2
    simpa [TaniguchiMul.toProd_mul_snd] using hN2.symm
  -- Step 1: Analyze `(y, v) = (0, 0)` in the second coordinate.
  have hp_pow_ne : ∀ e : ℕ, p ^ e ≠ 0 := fun _ ↦ pow_ne_zero _ hp₁.prime.ne_zero
  have h_xu_mat :
      (∑ j : Fin m,
        (frob2Mono m (k₁ + j.val) j.val hm (n₃ j) +
          frob2Mono m j.val (k₁ + j.val) hm (n₃ j * α ^ (p ^ (2 * k₁ + j.val))))) =
      frob2Mono m t₂.val (t₃.val + 2 * k₂) hm (a₂ * c₃ ^ (p ^ (2 * k₂))) +
        frob2Mono m (t₂.val + 2 * k₂) t₃.val hm (c₂ ^ (p ^ (2 * k₂)) * a₃) := by
    refine frob2_eq_of_eval_eq hcard _ _ fun x u ↦ ?_
    rw [evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
    have h0 := hiso_snd x 0 u 0
    simp only [hp₁.add_pow_prime_pow, mul_pow, ← pow_mul, ← pow_add,
      zero_pow (hp_pow_ne _), mul_zero, zero_mul, sub_zero,
      add_zero, Finset.sum_const_zero] at h0
    convert h0 using 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
      ring
    · ring
  -- Step 2: Prove `n₃ = 0`.
  have hn₃_zero : n₃ = 0 := by
    funext j₀
    by_contra hj₀_ne
    have hfib1 := congrFun (congrFun h_xu_mat (frobMod m (k₁ + j₀.val) hm)) j₀
    have hfib2 := congrFun (congrFun h_xu_mat j₀) (frobMod m (k₁ + j₀.val) hm)
    have h_lhs1 :
        (∑ j : Fin m,
          (frob2Mono m (k₁ + j.val) j.val hm (n₃ j) +
            frob2Mono m j.val (k₁ + j.val) hm (n₃ j * α ^ (p ^ (2 * k₁ + j.val)))))
          (frobMod m (k₁ + j₀.val) hm) j₀ = n₃ j₀ :=
      eval_sum_frob2Mono_left hm hp₁.one_le_k hk₁ _ _ j₀
    have h_lhs2 :
        (∑ j : Fin m,
          (frob2Mono m (k₁ + j.val) j.val hm (n₃ j) +
            frob2Mono m j.val (k₁ + j.val) hm (n₃ j * α ^ (p ^ (2 * k₁ + j.val)))))
          j₀ (frobMod m (k₁ + j₀.val) hm) = n₃ j₀ * α ^ (p ^ (2 * k₁ + j₀.val)) :=
      eval_sum_frob2Mono_right hm hp₁.one_le_k hk₁ _ _ j₀
    rw [h_lhs1] at hfib1
    rw [h_lhs2] at hfib2
    have hneq_pair : (frobMod m (k₁ + j₀.val) hm, j₀) ≠
        (j₀, frobMod m (k₁ + j₀.val) hm) :=
      frobMod_pair_ne_swap hm hp₁.one_le_k (by omega) j₀
    have hpair1 : (frobMod m (k₁ + j₀.val) hm = t₂ ∧ j₀ = frobMod m (t₃.val + 2 * k₂) hm) ∨
        (frobMod m (k₁ + j₀.val) hm = frobMod m (t₂.val + 2 * k₂) hm ∧ j₀ = t₃) := by
      by_contra! hall
      by_cases h1 : frobMod m (k₁ + j₀.val) hm = t₂ ∧ j₀ = frobMod m (t₃.val + 2 * k₂) hm
      · exact hall.1 h1.1 h1.2
      by_cases h2 : frobMod m (k₁ + j₀.val) hm = frobMod m (t₂.val + 2 * k₂) hm ∧ j₀ = t₃
      · exact hall.2 h2.1 h2.2
      simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self] at hfib1
      rw [ite_eq_right h1, ite_eq_right h2, add_zero] at hfib1
      exact hj₀_ne hfib1
    have hpair2 : (j₀ = t₂ ∧ frobMod m (k₁ + j₀.val) hm = frobMod m (t₃.val + 2 * k₂) hm) ∨
        (j₀ = frobMod m (t₂.val + 2 * k₂) hm ∧ frobMod m (k₁ + j₀.val) hm = t₃) := by
      by_contra! hall
      by_cases h1 : j₀ = t₂ ∧ frobMod m (k₁ + j₀.val) hm = frobMod m (t₃.val + 2 * k₂) hm
      · exact hall.1 h1.1 h1.2
      by_cases h2 : j₀ = frobMod m (t₂.val + 2 * k₂) hm ∧ frobMod m (k₁ + j₀.val) hm = t₃
      · exact hall.2 h2.1 h2.2
      simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self] at hfib2
      rw [ite_eq_right h1, ite_eq_right h2, add_zero] at hfib2
      exact mul_ne_zero hj₀_ne (pow_ne_zero _ hp₁.alpha_ne_zero) hfib2
    have h_case :
        (t₂ = t₃ ∧
          ((frobMod m (k₁ + j₀.val) hm = t₂ ∧ j₀ = frobMod m (t₃.val + 2 * k₂) hm ∧
            frobMod m (k₁ + j₀.val) hm = t₃ ∧ j₀ = frobMod m (t₂.val + 2 * k₂) hm) ∨
           (j₀ = t₂ ∧ frobMod m (k₁ + j₀.val) hm = frobMod m (t₃.val + 2 * k₂) hm ∧
            j₀ = t₃ ∧ frobMod m (k₁ + j₀.val) hm = frobMod m (t₂.val + 2 * k₂) hm))) := by
      rcases hpair1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · rcases hpair2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exfalso; exact hneq_pair (Prod.ext (h1a.trans h2a.symm) (h1b.trans h2b.symm))
        · exact ⟨h1a.symm.trans h2b, Or.inl ⟨h1a, h1b, h2b, h2a⟩⟩
      · rcases hpair2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact ⟨h2a.symm.trans h1b, Or.inr ⟨h2a, h2b, h1b, h1a⟩⟩
        · exfalso; exact hneq_pair (Prod.ext (h1a.trans h2a.symm) (h1b.trans h2b.symm))
    rcases h_case with ⟨ht₂₃, halign⟩
    have hn₃_other : ∀ j : Fin m, j ≠ j₀ → n₃ j = 0 := by
      intro j hj_ne
      by_contra hnj
      have hf := congrFun (congrFun h_xu_mat (frobMod m (k₁ + j.val) hm)) j
      rw [eval_sum_frob2Mono_left hm hp₁.one_le_k hk₁ _ _ j] at hf
      have hr0 :
          (frob2Mono m t₂.val (t₃.val + 2 * k₂) hm (a₂ * c₃ ^ (p ^ (2 * k₂))) +
            frob2Mono m (t₂.val + 2 * k₂) t₃.val hm (c₂ ^ (p ^ (2 * k₂)) * a₃))
            (frobMod m (k₁ + j.val) hm) j = 0 := by
        simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self]
        have hk1_pos := hp₁.one_le_k
        rcases halign with ⟨_, h1b, h2b, h2a⟩ | ⟨h2a, h2b, h1b, _⟩
        · have hn1 : ¬ (frobMod m (k₁ + j.val) hm = t₂ ∧ j = frobMod m (t₃.val + 2 * k₂) hm) :=
            fun h ↦ hj_ne (h.2.trans h1b.symm)
          have hn2 : ¬ (frobMod m (k₁ + j.val) hm = frobMod m (t₂.val + 2 * k₂) hm ∧ j = t₃) := by
            rintro ⟨hA, hB⟩
            exact frobMod_add_pair_ne_cross (a := k₁) (b := k₁) hm (by omega) (by omega) j₀ j
              ⟨hA.trans h2a.symm, hB.trans h2b.symm⟩
          rw [ite_eq_right hn1, ite_eq_right hn2, add_zero]
        · have hn1 : ¬ (frobMod m (k₁ + j.val) hm = t₂ ∧ j = frobMod m (t₃.val + 2 * k₂) hm) := by
            rintro ⟨hA, hB⟩
            exact frobMod_add_pair_ne_cross (a := k₁) (b := k₁) hm (by omega) (by omega) j₀ j
              ⟨hA.trans h2a.symm, hB.trans h2b.symm⟩
          have hn2 : ¬ (frobMod m (k₁ + j.val) hm = frobMod m (t₂.val + 2 * k₂) hm ∧ j = t₃) :=
            fun h ↦ hj_ne (h.2.trans h1b.symm)
          rw [ite_eq_right hn1, ite_eq_right hn2, add_zero]
      rw [hr0] at hf
      exact hnj hf
    -- Step 3: Analyze `(x, u) = (0, 0)` in `hiso_snd` (dependent on `(y, v)`).
    have h_yv_mat :
        frob2Mono m (k₁ + j₀.val) j₀.val hm (-b ^ (p ^ j₀.val) * n₃ j₀) +
          frob2Mono m j₀.val (k₁ + j₀.val) hm
            (-b ^ (p ^ j₀.val) * α ^ (p ^ j₀.val) * n₃ j₀) =
        frob2Mono m t₂.val (t₃.val + 2 * k₂) hm (b₂ * d₃ ^ (p ^ (2 * k₂))) +
          frob2Mono m (t₂.val + 2 * k₂) t₃.val hm (d₂ ^ (p ^ (2 * k₂)) * b₃) := by
      refine frob2_eq_of_eval_eq hcard _ _ fun y v ↦ ?_
      rw [evalFrob2_add, evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm,
        evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
      have h0 := hiso_snd 0 y 0 v
      rw [Finset.sum_eq_single j₀] at h0
      · simp only [zero_sub, hp₁.neg_pow_prime_pow, hp₁.add_pow_prime_pow, mul_pow, ← pow_mul,
          ← pow_add, zero_pow (hp_pow_ne _), mul_zero, zero_mul,
          sub_zero, add_zero, zero_add, Finset.sum_const_zero] at h0
        convert h0 using 1 <;> ring
      · intro j _ hne; simp [hn₃_other j hne]
      · simp
    -- Step 4: Analyze `(x, v) = (0, 0)` and `(y, u) = (0, 0)` in `hiso_snd`.
    have h_yu_mat :
        frob2Mono m (k₁ + j₀.val) j₀.val hm
            (n₃ j₀ * (a ^ (p ^ j₀.val) * α ^ (p ^ (k₁ + j₀.val)))) +
          (∑ r : Fin m, frob2Mono m (2 * k₁ + r.val) r.val hm (n₄ r)) =
        frob2Mono m t₂.val (t₃.val + 2 * k₂) hm (b₂ * c₃ ^ (p ^ (2 * k₂))) +
          frob2Mono m (t₂.val + 2 * k₂) t₃.val hm (d₂ ^ (p ^ (2 * k₂)) * a₃) := by
      refine frob2_eq_of_eval_eq hcard _ _ fun y u ↦ ?_
      rw [evalFrob2_add, evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm,
        evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
      have h0 := hiso_snd 0 y u 0
      rw [Finset.sum_eq_single j₀] at h0
      · simp only [zero_sub, mul_pow, ← pow_mul, ← pow_add,
          zero_pow (hp_pow_ne _), mul_zero, zero_mul, sub_zero,
          add_zero, zero_add] at h0
        convert h0 using 1
        · simp only [evalFrob2_frob2Mono hcard hm]
          ring_nf
        · ring
      · intro j _ hne; simp [hn₃_other j hne]
      · simp
    have h_xv_mat :
        frob2Mono m j₀.val (k₁ + j₀.val) hm (-(a ^ (p ^ j₀.val)) * n₃ j₀) +
          (∑ r : Fin m, frob2Mono m r.val (2 * k₁ + r.val) hm (n₄ r)) =
        frob2Mono m t₂.val (t₃.val + 2 * k₂) hm (a₂ * d₃ ^ (p ^ (2 * k₂))) +
          frob2Mono m (t₂.val + 2 * k₂) t₃.val hm (c₂ ^ (p ^ (2 * k₂)) * b₃) := by
      refine frob2_eq_of_eval_eq hcard _ _ fun x v ↦ ?_
      rw [evalFrob2_add, evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm,
        evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
      have h0 := hiso_snd x 0 0 v
      rw [Finset.sum_eq_single j₀] at h0
      · simp only [zero_pow (hp_pow_ne _), mul_zero, zero_mul, sub_zero, zero_sub, add_zero,
          zero_add, hp₁.neg_pow_prime_pow, mul_pow, ← pow_mul, ← pow_add] at h0
        convert h0 using 1
        · congr 1
          · ring
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [evalFrob2_frob2Mono hcard hm]
            ring
        · ring
      · intro j _ hne; simp [hn₃_other j hne]
      · simp
    have h_yu_fib := congrFun (congrFun h_yu_mat j₀) (frobMod m (k₁ + j₀.val) hm)
    have h_rhs_yu_ne :
        (frob2Mono m t₂.val (t₃.val + 2 * k₂) hm (b₂ * c₃ ^ (p ^ (2 * k₂))) +
          frob2Mono m (t₂.val + 2 * k₂) t₃.val hm (d₂ ^ (p ^ (2 * k₂)) * a₃))
          j₀ (frobMod m (k₁ + j₀.val) hm) ≠ 0 := by
      have hkj_ne : frobMod m (k₁ + j₀.val) hm ≠ j₀ :=
        frobMod_add_ne_self hm hp₁.one_le_k (by omega) j₀
      have g1 := congrFun (congrFun h_yv_mat (frobMod m (k₁ + j₀.val) hm)) j₀
      have g2 := congrFun (congrFun h_yv_mat j₀) (frobMod m (k₁ + j₀.val) hm)
      simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, hkj_ne, hkj_ne.symm,
        and_self, ↓reduceIte, add_zero, zero_add] at g1 g2
      have hfib1' := hfib1
      have hfib2' := hfib2
      rcases halign with ⟨h1a, h1b, h2b, h2a⟩ | ⟨h2a, h2b, h1b, h1a⟩
      · simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self] at hfib1' hfib2' g1 g2 ⊢
        rw [← h1b, ← h2a, ← h1a, ← h2b] at hfib1' hfib2' g1 g2 ⊢
        simp only [hkj_ne, hkj_ne.symm, and_self, ↓reduceIte, add_zero, zero_add]
          at hfib1' hfib2' g1 g2 ⊢
        have ha₃_ne : a₃ ≠ 0 := right_ne_zero_of_mul
          (hfib2'.symm ▸ mul_ne_zero hj₀_ne (pow_ne_zero _ hp₁.alpha_ne_zero))
        have hd₂_ne : d₂ ≠ 0 := (pow_ne_zero_iff (hp_pow_ne _)).mp (left_ne_zero_of_mul
          (g2.symm ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp₁.b_ne_zero))
            (pow_ne_zero _ hp₁.alpha_ne_zero)) hj₀_ne))
        exact mul_ne_zero (pow_ne_zero _ hd₂_ne) ha₃_ne
      · simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self] at hfib1' hfib2' g1 g2 ⊢
        rw [← h2b, ← h1a, ← h2a, ← h1b] at hfib1' hfib2' g1 g2 ⊢
        simp only [hkj_ne, hkj_ne.symm, and_self, ↓reduceIte, add_zero, zero_add]
          at hfib1' hfib2' g1 g2 ⊢
        have hc₃_ne : c₃ ≠ 0 := (pow_ne_zero_iff (hp_pow_ne _)).mp (right_ne_zero_of_mul
          (hfib2'.symm ▸ mul_ne_zero hj₀_ne (pow_ne_zero _ hp₁.alpha_ne_zero)))
        have hb₂_ne : b₂ ≠ 0 := left_ne_zero_of_mul
          (g2.symm ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp₁.b_ne_zero))
            (pow_ne_zero _ hp₁.alpha_ne_zero)) hj₀_ne)
        exact mul_ne_zero hb₂_ne (pow_ne_zero _ hc₃_ne)
    simp only [Pi.add_apply, Finset.sum_apply, frob2Mono_apply, frobMod_val_self] at h_yu_fib
    have hexists_r₀ : ∃ r₀ : Fin m,
        (j₀ = frobMod m (2 * k₁ + r₀.val) hm ∧ frobMod m (k₁ + j₀.val) hm = r₀) ∧ n₄ r₀ ≠ 0 := by
      by_contra! hall
      have hsum0 : ∑ r : Fin m,
          (if j₀ = frobMod m (2 * k₁ + r.val) hm ∧ frobMod m (k₁ + j₀.val) hm = r then n₄ r
           else 0) = 0 := Finset.sum_eq_zero fun r _ ↦ by
        by_cases hcond : j₀ = frobMod m (2 * k₁ + r.val) hm ∧ frobMod m (k₁ + j₀.val) hm = r
        · simp [hcond, hall r hcond]
        · simp [hcond]
      have hfst0 : ¬ (j₀ = frobMod m (k₁ + j₀.val) hm ∧ frobMod m (k₁ + j₀.val) hm = j₀) :=
        fun h ↦ hneq_pair (Prod.ext h.1.symm h.1)
      rw [ite_eq_right hfst0, zero_add, hsum0] at h_yu_fib
      exact h_rhs_yu_ne
        (by simpa only [Pi.add_apply, frob2Mono_apply, frobMod_val_self] using h_yu_fib.symm)
    obtain ⟨r₀, ⟨hr₀_a, hr₀_b⟩, hr₀_ne⟩ := hexists_r₀
    have hm3 : m = 3 * k₁ := by
      rw [fin_eq_frobMod_iff] at hr₀_a
      rw [frobMod_eq_fin_iff] at hr₀_b
      have hsum2 : (3 * k₁ + j₀.val) % m = j₀.val % m := by
        calc
          (3 * k₁ + j₀.val) % m = (2 * k₁ + (k₁ + j₀.val)) % m := by congr 1; omega
          _ = (2 * k₁ + r₀.val) % m := mod_add_eq' (Nat.mod_eq_of_lt hk₁) hr₀_b
          _ = j₀.val % m := hr₀_a.symm.trans (Nat.mod_eq_of_lt j₀.isLt).symm
      have hd3 : m ∣ (3 * k₁ + j₀.val) - j₀.val := dvd_sub_of_mod_eq (by omega) hsum2
      have heq3 : 3 * k₁ + j₀.val - j₀.val = 3 * k₁ := by omega
      rw [heq3] at hd3
      exact three_k_eq_zero_mod_implies_eq hp₁.one_le_k hk₁ (Nat.mod_eq_zero_of_dvd hd3)
    -- At `m = 3 * k₁`, evaluating the 4 `(h_xu, h_yv, h_yu, h_xv)` equations at `(r₀, j₀)` and
    -- `(j₀, r₀)` forces `α ^ (1 + p ^ k₁ + p ^ (2 * k₁)) = -1`, contradicting `not_pow_sub_one`.
    have hr₀_ne_j₀ : r₀ ≠ j₀ := hr₀_b ▸ frobMod_add_ne_self hm hp₁.one_le_k (by omega) j₀
    have hnot_1k_2k : frobMod m (2 * k₁ + j₀.val) hm ≠ r₀ := by
      intro h
      rw [← hr₀_b, frobMod_add_eq_add_iff hm hk₁ (by omega)] at h
      have := hp₁.one_le_k; omega
    have hr₀_eq_frob : frobMod m (k₁ + j₀.val) hm = r₀ := hr₀_b
    have hj₀_eq_frob : frobMod m (2 * k₁ + r₀.val) hm = j₀ := hr₀_a.symm
    have h_yv_1 := congrFun (congrFun h_yv_mat r₀) j₀
    have h_yv_2 := congrFun (congrFun h_yv_mat j₀) r₀
    have h_yu_1 := congrFun (congrFun h_yu_mat r₀) j₀
    have h_yu_2 := congrFun (congrFun h_yu_mat j₀) r₀
    have h_xv_1 := congrFun (congrFun h_xv_mat r₀) j₀
    have h_xv_2 := congrFun (congrFun h_xv_mat j₀) r₀
    have hyu_lhs1 :
        (frob2Mono m (k₁ + j₀.val) j₀.val hm
            (n₃ j₀ * (a ^ (p ^ j₀.val) * α ^ (p ^ (k₁ + j₀.val)))) +
          (∑ r : Fin m, frob2Mono m (2 * k₁ + r.val) r.val hm (n₄ r))) r₀ j₀ =
        n₃ j₀ * (a ^ (p ^ j₀.val) * α ^ (p ^ (k₁ + j₀.val))) := by
      simp only [Pi.add_apply, Finset.sum_apply, frob2Mono_apply, frobMod_val_self, hr₀_eq_frob,
        and_self, ↓reduceIte]
      have h0 : ∑ r : Fin m,
          (if r₀ = frobMod m (2 * k₁ + r.val) hm ∧ j₀ = r then n₄ r else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun ⟨hA, hB⟩ ↦
          hnot_1k_2k (hB ▸ hA.symm)
      rw [h0, add_zero]
    have hyu_lhs2 :
        (frob2Mono m (k₁ + j₀.val) j₀.val hm
            (n₃ j₀ * (a ^ (p ^ j₀.val) * α ^ (p ^ (k₁ + j₀.val)))) +
          (∑ r : Fin m, frob2Mono m (2 * k₁ + r.val) r.val hm (n₄ r))) j₀ r₀ = n₄ r₀ := by
      have h1 : frob2Mono m (k₁ + j₀.val) j₀.val hm
          (n₃ j₀ * (a ^ (p ^ j₀.val) * α ^ (p ^ (k₁ + j₀.val)))) j₀ r₀ = 0 := by
        simp [hr₀_eq_frob, hr₀_ne_j₀.symm]
      have h2 := eval_sum_frob2Mono_single_left (a := 2 * k₁) hm n₄ r₀
      rw [hj₀_eq_frob] at h2
      rw [Pi.add_apply, Pi.add_apply, h1, zero_add, h2]
    have hxv_lhs1 :
        (frob2Mono m j₀.val (k₁ + j₀.val) hm (-(a ^ (p ^ j₀.val)) * n₃ j₀) +
          (∑ r : Fin m, frob2Mono m r.val (2 * k₁ + r.val) hm (n₄ r))) r₀ j₀ = n₄ r₀ := by
      have h1 : frob2Mono m j₀.val (k₁ + j₀.val) hm (-(a ^ (p ^ j₀.val)) * n₃ j₀) r₀ j₀ = 0 := by
        simp [hr₀_ne_j₀]
      have h2 := eval_sum_frob2Mono_single_right (a := 2 * k₁) hm n₄ r₀
      rw [hj₀_eq_frob] at h2
      rw [Pi.add_apply, Pi.add_apply, h1, zero_add, h2]
    have hxv_lhs2 :
        (frob2Mono m j₀.val (k₁ + j₀.val) hm (-(a ^ (p ^ j₀.val)) * n₃ j₀) +
          (∑ r : Fin m, frob2Mono m r.val (2 * k₁ + r.val) hm (n₄ r))) j₀ r₀ =
        -(a ^ (p ^ j₀.val)) * n₃ j₀ := by
      simp only [Pi.add_apply, Finset.sum_apply, frob2Mono_apply, frobMod_val_self, hr₀_eq_frob,
        and_self, ↓reduceIte]
      have h0 : ∑ r : Fin m,
          (if j₀ = r ∧ r₀ = frobMod m (2 * k₁ + r.val) hm then n₄ r else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun ⟨hA, hB⟩ ↦
          hnot_1k_2k (hA ▸ hB.symm)
      rw [h0, add_zero]
    rw [hyu_lhs1] at h_yu_1
    rw [hyu_lhs2] at h_yu_2
    rw [hxv_lhs1] at h_xv_1
    rw [hxv_lhs2] at h_xv_2
    have h_yv_lhs1 :
        (frob2Mono m (k₁ + j₀.val) j₀.val hm (-b ^ (p ^ j₀.val) * n₃ j₀) +
          frob2Mono m j₀.val (k₁ + j₀.val) hm
            (-b ^ (p ^ j₀.val) * α ^ (p ^ j₀.val) * n₃ j₀)) r₀ j₀ =
        -b ^ (p ^ j₀.val) * n₃ j₀ := by
      simp [hr₀_eq_frob, hr₀_ne_j₀]
    have h_yv_lhs2 :
        (frob2Mono m (k₁ + j₀.val) j₀.val hm (-b ^ (p ^ j₀.val) * n₃ j₀) +
          frob2Mono m j₀.val (k₁ + j₀.val) hm
            (-b ^ (p ^ j₀.val) * α ^ (p ^ j₀.val) * n₃ j₀)) j₀ r₀ =
        -b ^ (p ^ j₀.val) * α ^ (p ^ j₀.val) * n₃ j₀ := by
      simp [hr₀_eq_frob, hr₀_ne_j₀.symm]
    rw [h_yv_lhs1] at h_yv_1
    rw [h_yv_lhs2] at h_yv_2
    rw [hr₀_eq_frob] at hfib1 hfib2
    have heq_cross :
        n₃ j₀ * (-b ^ (p ^ j₀.val) * n₃ j₀) =
          (n₃ j₀ * (a ^ (p ^ j₀.val) * α ^ (p ^ (k₁ + j₀.val)))) * n₄ r₀ ∧
        (n₃ j₀ * α ^ (p ^ (2 * k₁ + j₀.val))) * (-b ^ (p ^ j₀.val) * α ^ (p ^ j₀.val) * n₃ j₀) =
          n₄ r₀ * (-(a ^ (p ^ j₀.val)) * n₃ j₀) := by
      rcases halign with ⟨h1a, h1b, h2b, h2a⟩ | ⟨h2a, h2b, h1b, h1a⟩
      · rw [hr₀_eq_frob] at h1a h2b
        simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self]
          at hfib1 h_yv_1 h_yu_1 h_xv_1 hfib2 h_yv_2 h_yu_2 h_xv_2
        rw [← h1b, ← h2a, ← h1a, ← h2b]
          at hfib1 h_yv_1 h_yu_1 h_xv_1 hfib2 h_yv_2 h_yu_2 h_xv_2
        simp only [hr₀_ne_j₀, hr₀_ne_j₀.symm, and_self, ↓reduceIte, add_zero, zero_add]
          at hfib1 h_yv_1 h_yu_1 h_xv_1 hfib2 h_yv_2 h_yu_2 h_xv_2
        exact ⟨by rw [h_yv_1, h_yu_1, hfib1, h_xv_1]; ring,
          by rw [h_yv_2, hfib2, h_yu_2, h_xv_2]; ring⟩
      · rw [hr₀_eq_frob] at h2b h1a
        simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self]
          at hfib1 h_yv_1 h_yu_1 h_xv_1 hfib2 h_yv_2 h_yu_2 h_xv_2
        rw [← h2b, ← h1a, ← h2a, ← h1b]
          at hfib1 h_yv_1 h_yu_1 h_xv_1 hfib2 h_yv_2 h_yu_2 h_xv_2
        simp only [hr₀_ne_j₀, hr₀_ne_j₀.symm, and_self, ↓reduceIte, add_zero, zero_add]
          at hfib1 h_yv_1 h_yu_1 h_xv_1 hfib2 h_yv_2 h_yu_2 h_xv_2
        exact ⟨by rw [h_yv_1, h_yu_1, hfib1, h_xv_1]; ring,
          by rw [h_yv_2, hfib2, h_yu_2, h_xv_2]; ring⟩
    rcases heq_cross with ⟨heq1, heq2⟩
    have hprod_j :
        α ^ (p ^ j₀.val) * α ^ (p ^ (k₁ + j₀.val)) * α ^ (p ^ (2 * k₁ + j₀.val)) = -1 := by
      have hnz : b ^ (p ^ j₀.val) * (n₃ j₀ * n₃ j₀) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hp₁.b_ne_zero) (mul_ne_zero hj₀_ne hj₀_ne)
      have hmul :
          (b ^ (p ^ j₀.val) * (n₃ j₀ * n₃ j₀)) *
            (α ^ (p ^ j₀.val) * α ^ (p ^ (k₁ + j₀.val)) * α ^ (p ^ (2 * k₁ + j₀.val))) =
          (b ^ (p ^ j₀.val) * (n₃ j₀ * n₃ j₀)) * (-1) := by
        linear_combination -heq1 - α ^ (p ^ (k₁ + j₀.val)) * heq2
      exact mul_left_cancel₀ hnz hmul
    have hprod_m : α ^ (1 + p ^ k₁ + p ^ (2 * k₁)) = -1 := by
      have hpow := congrArg (fun z : F ↦ z ^ (p ^ (m - j₀.val))) hprod_j
      rw [hp₁.neg_pow_prime_pow] at hpow
      have hsum0 : j₀.val + (m - j₀.val) = m := by omega
      have hsum1 : k₁ + j₀.val + (m - j₀.val) = k₁ + m := by omega
      have hsum2 : 2 * k₁ + j₀.val + (m - j₀.val) = 2 * k₁ + m := by omega
      have h0 : (α ^ (p ^ j₀.val)) ^ (p ^ (m - j₀.val)) = α := by
        rw [← pow_mul, ← pow_add, hsum0, hp₁.pow_prime_pow_m]
      have h1 : (α ^ (p ^ (k₁ + j₀.val))) ^ (p ^ (m - j₀.val)) = α ^ (p ^ k₁) := by
        rw [← pow_mul, ← pow_add, hsum1, pow_add, pow_mul, hp₁.pow_prime_pow_m]
      have h2 : (α ^ (p ^ (2 * k₁ + j₀.val))) ^ (p ^ (m - j₀.val)) = α ^ (p ^ (2 * k₁)) := by
        rw [← pow_mul, ← pow_add, hsum2, pow_add, pow_mul, hp₁.pow_prime_pow_m]
      rw [mul_pow, mul_pow, h0, h1, h2] at hpow
      simpa [pow_add, pow_one] using hpow
    exact false_of_alpha_three_k hp₁ hm3 hprod_m
  -- Step 5: Now `n₃ = 0`. Compare `N₄(x v^{q₁^2} + y^{q₁^2} u)` with `RHS₂`.
  have h_xv_n4 :
      (∑ r : Fin m, frob2Mono m r.val (2 * k₁ + r.val) hm (n₄ r)) =
      frob2Mono m t₂.val (t₃.val + 2 * k₂) hm (a₂ * d₃ ^ (p ^ (2 * k₂))) +
        frob2Mono m (t₂.val + 2 * k₂) t₃.val hm (c₂ ^ (p ^ (2 * k₂)) * b₃) := by
    refine frob2_eq_of_eval_eq hcard _ _ fun x v ↦ ?_
    rw [evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
    have h0 := hiso_snd x 0 0 v
    simp only [hn₃_zero, Pi.zero_apply, Finset.sum_const_zero, mul_pow, ← pow_mul, ← pow_add,
      zero_pow (hp_pow_ne _), mul_zero, zero_mul, add_zero, zero_add] at h0
    convert h0 using 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [evalFrob2_frob2Mono hcard hm]
      ring
    · ring
  have h_yu_n4 :
      (∑ r : Fin m, frob2Mono m (2 * k₁ + r.val) r.val hm (n₄ r)) =
      frob2Mono m t₂.val (t₃.val + 2 * k₂) hm (b₂ * c₃ ^ (p ^ (2 * k₂))) +
        frob2Mono m (t₂.val + 2 * k₂) t₃.val hm (d₂ ^ (p ^ (2 * k₂)) * a₃) := by
    refine frob2_eq_of_eval_eq hcard _ _ fun y u ↦ ?_
    rw [evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
    have h0 := hiso_snd 0 y u 0
    simp only [hn₃_zero, Pi.zero_apply, Finset.sum_const_zero, mul_pow, ← pow_mul, ← pow_add,
      zero_pow (hp_pow_ne _), mul_zero, zero_mul, add_zero, zero_add] at h0
    convert h0 using 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [evalFrob2_frob2Mono hcard hm]
      ring
    · ring
  -- Since `N₄ ≠ 0`, there is some `r₀ : Fin m` with `n₄ r₀ ≠ 0`.
  have hexists_r₀ : ∃ r₀ : Fin m, n₄ r₀ ≠ 0 := by
    by_contra! hall
    have hsnd0 : ∀ x y : F, (conjByToProd γ.out.toLinearMap (x, y)).2 = 0 := fun x y ↦ by
      rw [hN_eval, hn₃_zero]
      simp [hall]
    obtain ⟨w, hw⟩ := γ.out.surjective ⟨(0, 1)⟩
    have h1 := congrArg (fun z ↦ z.toProd.2) hw
    have h2 := hsnd0 w.toProd.1 w.toProd.2
    simp only [conjByToProd_apply, LinearEquiv.coe_coe] at h2
    rw [h2] at h1
    exact zero_ne_one h1
  obtain ⟨r₀, hr₀_ne⟩ := hexists_r₀
  have h_r₀_xv := eval_sum_frob2Mono_single_right (a := 2 * k₁) hm n₄ r₀
  have h_r₀_yu := eval_sum_frob2Mono_single_left (a := 2 * k₁) hm n₄ r₀
  have fxv := congrFun (congrFun h_xv_n4 r₀) (frobMod m (2 * k₁ + r₀.val) hm)
  have fyu := congrFun (congrFun h_yu_n4 (frobMod m (2 * k₁ + r₀.val) hm)) r₀
  rw [h_r₀_xv] at fxv
  rw [h_r₀_yu] at fyu
  have hneq_r₀ : (r₀, frobMod m (2 * k₁ + r₀.val) hm) ≠
      (frobMod m (2 * k₁ + r₀.val) hm, r₀) := by
    intro heq
    have h1' := congrArg Prod.fst heq
    rw [fin_eq_frobMod_iff] at h1'
    have hdvd : m ∣ (2 * k₁ + r₀.val) - r₀.val := dvd_sub_of_mod_eq_val (by omega) r₀.isLt h1'.symm
    have hsub : 2 * k₁ + r₀.val - r₀.val = 2 * k₁ := by omega
    rw [hsub] at hdvd
    have hk1_pos := hp₁.one_le_k
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  by_cases h_align1 : r₀ = t₂ ∧ frobMod m (2 * k₁ + r₀.val) hm = frobMod m (t₃.val + 2 * k₂) hm
  · have h_k_eq : k₁ = k₂ ∧ t₂ = t₃ ∧ r₀ = t₂ ∧
        a₂ * d₃ ^ (p ^ (2 * k₂)) = n₄ r₀ ∧ d₂ ^ (p ^ (2 * k₂)) * a₃ = n₄ r₀ := by
      rcases h_align1 with ⟨hr₀_t₂, hdeg_eq⟩
      have hr₀_eq_t₂ : r₀ = t₂ := hr₀_t₂
      subst hr₀_eq_t₂
      rw [frobMod_eq_iff] at hdeg_eq
      have h_not_yu1 : ¬ (frobMod m (2 * k₁ + r₀.val) hm = r₀ ∧
          r₀ = frobMod m (t₃.val + 2 * k₂) hm) := fun h ↦ hneq_r₀ (Prod.ext h.1.symm h.1)
      by_cases h_align2 : frobMod m (2 * k₁ + r₀.val) hm = frobMod m (r₀.val + 2 * k₂) hm ∧
          r₀ = t₃
      · rcases h_align2 with ⟨_, ht₃_eq⟩
        have hr₀_t₃ : r₀ = t₃ := ht₃_eq
        subst hr₀_t₃
        rw [Nat.add_comm r₀.val (2 * k₂)] at hdeg_eq
        have hk_eq : k₁ = k₂ := by
          have hk1_pos := hp₁.one_le_k
          have hk2_pos := hp₂.one_le_k
          rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
          · exfalso
            have hd := dvd_sub_of_mod_eq (by omega) hdeg_eq.symm
            have hs1 : 2 * k₂ + r₀.val - (2 * k₁ + r₀.val) = 2 * (k₂ - k₁) := by omega
            rw [hs1] at hd
            have := Nat.le_of_dvd (by omega) hd
            omega
          · exact heq
          · exfalso
            have hd := dvd_sub_of_mod_eq (by omega) hdeg_eq
            have hs1 : 2 * k₁ + r₀.val - (2 * k₂ + r₀.val) = 2 * (k₁ - k₂) := by omega
            rw [hs1] at hd
            have := Nat.le_of_dvd (by omega) hd
            omega
        have hfrob_eq : frobMod m (2 * k₁ + r₀.val) hm = frobMod m (r₀.val + 2 * k₂) hm := by
          rw [frobMod_eq_iff, ← hk_eq]; congr 1; omega
        have hnot_alt' : ¬ (r₀ = frobMod m (r₀.val + 2 * k₂) hm ∧
            frobMod m (r₀.val + 2 * k₂) hm = r₀) :=
          fun h ↦ hneq_r₀ (Prod.ext (hfrob_eq.trans h.2).symm (hfrob_eq.trans h.2))
        have h_not_yu1' : ¬ (frobMod m (r₀.val + 2 * k₂) hm = r₀ ∧
            r₀ = frobMod m (r₀.val + 2 * k₂) hm) :=
          fun h ↦ hneq_r₀ (Prod.ext (hfrob_eq.trans h.1).symm (hfrob_eq.trans h.1))
        simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, hfrob_eq, and_self, ↓reduceIte,
          eq_false hnot_alt', eq_false h_not_yu1', add_zero, zero_add] at fxv fyu
        exact ⟨hk_eq, rfl, rfl, fxv.symm, fyu.symm⟩
      · exfalso
        simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, eq_false h_not_yu1,
          eq_false h_align2, ↓reduceIte, add_zero] at fyu
        exact hr₀_ne fyu
    rcases h_k_eq with ⟨hk_eq, ht_eq, hr₀_eq, ha₂d₃, hd₂a₃⟩
    subst hk_eq ht_eq hr₀_eq
    -- Deduce `a₂, d₂, a₃, d₃ ≠ 0` and `b₂ = c₂ = b₃ = c₃ = 0`, and `n₄ r = 0` for `r ≠ r₀`.
    have ha₂d₃_ne : a₂ * d₃ ^ (p ^ (2 * k₁)) ≠ 0 := ha₂d₃.symm ▸ hr₀_ne
    have hd₂a₃_ne : d₂ ^ (p ^ (2 * k₁)) * a₃ ≠ 0 := hd₂a₃.symm ▸ hr₀_ne
    have ha₂_ne : a₂ ≠ 0 := left_ne_zero_of_mul ha₂d₃_ne
    have hd₃_ne : d₃ ≠ 0 := (pow_ne_zero_iff (hp_pow_ne _)).mp (right_ne_zero_of_mul ha₂d₃_ne)
    have hd₂_ne : d₂ ≠ 0 := (pow_ne_zero_iff (hp_pow_ne _)).mp (left_ne_zero_of_mul hd₂a₃_ne)
    have ha₃_ne : a₃ ≠ 0 := right_ne_zero_of_mul hd₂a₃_ne
    have hneq_r₀' : (r₀, frobMod m (r₀.val + 2 * k₁) hm) ≠
        (frobMod m (r₀.val + 2 * k₁) hm, r₀) := by
      intro heq
      have h1' := congrArg Prod.fst heq
      rw [fin_eq_frobMod_iff] at h1'
      have hdvd : m ∣ (r₀.val + 2 * k₁) - r₀.val :=
        dvd_sub_of_mod_eq_val (by omega) r₀.isLt h1'.symm
      have hsub : r₀.val + 2 * k₁ - r₀.val = 2 * k₁ := by omega
      rw [hsub] at hdvd
      have hk1_pos := hp₁.one_le_k
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hneq_conj1 : ¬ (r₀ = frobMod m (r₀.val + 2 * k₁) hm ∧
        frobMod m (r₀.val + 2 * k₁) hm = r₀) := fun h ↦ hneq_r₀' (Prod.ext h.1 h.2)
    have hneq_conj2 : ¬ (frobMod m (r₀.val + 2 * k₁) hm = r₀ ∧
        r₀ = frobMod m (r₀.val + 2 * k₁) hm) := fun h ↦ hneq_r₀'.symm (Prod.ext h.1 h.2)
    have h_xu0_mat :
        frob2Mono m r₀.val (r₀.val + 2 * k₁) hm (a₂ * c₃ ^ (p ^ (2 * k₁))) +
          frob2Mono m (r₀.val + 2 * k₁) r₀.val hm (c₂ ^ (p ^ (2 * k₁)) * a₃) = 0 := by
      ext r c
      have h0 := congrFun (congrFun h_xu_mat.symm r) c
      simpa [hn₃_zero, frob2Mono_apply] using h0
    have hc₃_zero : c₃ = 0 := by
      have hf := congrFun (congrFun h_xu0_mat r₀) (frobMod m (r₀.val + 2 * k₁) hm)
      simp only [Pi.add_apply, Pi.zero_apply, frob2Mono_apply, frobMod_val_self, and_self,
        ↓reduceIte, eq_false hneq_conj1, add_zero] at hf
      rcases mul_eq_zero.mp hf with ha2 | hc3
      · exact absurd ha2 ha₂_ne
      · exact (pow_eq_zero_iff (hp_pow_ne _)).mp hc3
    have hc₂_zero : c₂ = 0 := by
      have hf := congrFun (congrFun h_xu0_mat (frobMod m (r₀.val + 2 * k₁) hm)) r₀
      simp only [Pi.add_apply, Pi.zero_apply, frob2Mono_apply, frobMod_val_self, and_self,
        ↓reduceIte, eq_false hneq_conj2, zero_add] at hf
      rcases mul_eq_zero.mp hf with hc2 | ha3
      · exact (pow_eq_zero_iff (hp_pow_ne _)).mp hc2
      · exact absurd ha3 ha₃_ne
    have h_yv0_mat :
        frob2Mono m r₀.val (r₀.val + 2 * k₁) hm (b₂ * d₃ ^ (p ^ (2 * k₁))) +
          frob2Mono m (r₀.val + 2 * k₁) r₀.val hm (d₂ ^ (p ^ (2 * k₁)) * b₃) = 0 := by
      refine frob2_eq_of_eval_eq hcard _ _ fun y v ↦ ?_
      rw [evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm, evalFrob2_zero]
      have h0 := hiso_snd 0 y 0 v
      simp only [hn₃_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        zero_pow (hp_pow_ne _), mul_zero, add_zero] at h0
      convert h0.symm using 1
      simp only [mul_pow, ← pow_mul, ← pow_add]
      ring
    have hb₂_zero : b₂ = 0 := by
      have hf := congrFun (congrFun h_yv0_mat r₀) (frobMod m (r₀.val + 2 * k₁) hm)
      simp only [Pi.add_apply, Pi.zero_apply, frob2Mono_apply, frobMod_val_self, and_self,
        ↓reduceIte, eq_false hneq_conj1, add_zero] at hf
      rcases mul_eq_zero.mp hf with hb2 | hd3
      · exact hb2
      · exact absurd ((pow_eq_zero_iff (hp_pow_ne _)).mp hd3) hd₃_ne
    have hb₃_zero : b₃ = 0 := by
      have hf := congrFun (congrFun h_yv0_mat (frobMod m (r₀.val + 2 * k₁) hm)) r₀
      simp only [Pi.add_apply, Pi.zero_apply, frob2Mono_apply, frobMod_val_self, and_self,
        ↓reduceIte, eq_false hneq_conj2, zero_add] at hf
      rcases mul_eq_zero.mp hf with hd2 | hb3
      · exact absurd ((pow_eq_zero_iff (hp_pow_ne _)).mp hd2) hd₂_ne
      · exact hb3
    have hn₄_other : ∀ r : Fin m, r ≠ r₀ → n₄ r = 0 := by
      intro r hr_ne
      have h0 := congrFun (congrFun h_xv_n4 r) (frobMod m (2 * k₁ + r.val) hm)
      rw [eval_sum_frob2Mono_single_right hm n₄ r] at h0
      have hne_r : ¬ (r = r₀ ∧ frobMod m (2 * k₁ + r.val) hm = frobMod m (r₀.val + 2 * k₁) hm) :=
        fun h ↦ hr_ne h.1
      simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, eq_false hne_r, hc₂_zero,
        zero_pow (hp_pow_ne _), zero_mul, ↓reduceIte, ite_self] at h0
      simpa using h0
    -- Step 6: Compare `hiso_fst` to show `n₂ = 0` and `n₁` is a monomial at `r₀`.
    have h_xu1_mat :
        (∑ r : Fin m,
          (frob2Mono m (k₁ + r.val) r.val hm (n₁ r) +
            frob2Mono m r.val (k₁ + r.val) hm (n₁ r * α ^ (p ^ (2 * k₁ + r.val))))) =
        frob2Mono m (k₁ + r₀.val) r₀.val hm (a₂ ^ (p ^ k₁) * a₃) +
          frob2Mono m r₀.val (k₁ + r₀.val) hm (α' ^ (p ^ (2 * k₁)) * a₂ * a₃ ^ (p ^ k₁)) := by
      refine frob2_eq_of_eval_eq hcard _ _ fun x' u' ↦ ?_
      rw [evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm,
        evalFrob2_frob2Mono hcard hm]
      have h0 := hiso_fst x' 0 u' 0
      simp only [zero_pow (hp_pow_ne _), hb₂_zero, hc₂_zero,
        hb₃_zero, hc₃_zero, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, add_zero,
        mul_pow, ← pow_mul, ← pow_add] at h0
      convert h0 using 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
        simp only [hp₁.add_pow_prime_pow, mul_pow, ← pow_mul, ← pow_add]
        ring
      · ring
    have hn₁_other : ∀ r : Fin m, r ≠ r₀ → n₁ r = 0 := by
      intro r hr_ne
      have hf := congrFun (congrFun h_xu1_mat (frobMod m (k₁ + r.val) hm)) r
      rw [eval_sum_frob2Mono_left hm hp₁.one_le_k hk₁ n₁
        (fun i ↦ n₁ i * α ^ (p ^ (2 * k₁ + i.val))) r] at hf
      have hk1_pos := hp₁.one_le_k
      have hneq_r₀_1 : ¬ (frobMod m (k₁ + r.val) hm = r₀ ∧
          r = frobMod m (k₁ + r₀.val) hm) :=
        fun h ↦ frobMod_add_pair_ne_cross (a := k₁) (b := k₁) hm (by omega) (by omega)
          r₀ r h
      simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, eq_false hr_ne, and_false,
        ↓reduceIte, eq_false hneq_r₀_1, add_zero] at hf
      exact hf
    have h_xv1_mat :
        frob2Mono m r₀.val (k₁ + r₀.val) hm (n₁ r₀ * (-a) ^ (p ^ r₀.val)) +
          (∑ r : Fin m, frob2Mono m r.val (2 * k₁ + r.val) hm (n₂ r)) =
        frob2Mono m r₀.val (k₁ + r₀.val) hm (-a' * (a₂ * d₃ ^ (p ^ k₁))) := by
      refine frob2_eq_of_eval_eq hcard _ _ fun x v ↦ ?_
      rw [evalFrob2_add, evalFrob2_sum, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
      have h0 := hiso_fst x 0 0 v
      simp only [zero_pow (hp_pow_ne _), hb₂_zero, hc₂_zero,
        hb₃_zero, hc₃_zero, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add] at h0
      rw [Finset.sum_eq_single r₀] at h0
      · convert h0 using 1
        · simp only [evalFrob2_frob2Mono hcard hm, mul_pow, ← pow_mul, ← pow_add]
          ring_nf
        · simp only [mul_pow, ← pow_mul, ← pow_add]
          ring
      · intro r _ hne; simp [hn₁_other r hne]
      · simp
    have hn₂_zero : n₂ = 0 := by
      funext r
      by_cases hr_eq : r = frobMod m (k₁ + r₀.val) hm
      · subst hr_eq
        have h_yu1_mat :
            frob2Mono m (k₁ + r₀.val) r₀.val hm (n₁ r₀ * (a * α ^ (p ^ k₁)) ^ (p ^ r₀.val)) +
              (∑ i : Fin m, frob2Mono m (2 * k₁ + i.val) i.val hm (n₂ i)) =
            frob2Mono m (k₁ + r₀.val) r₀.val hm (a' * α' ^ (p ^ k₁) * a₃ * d₂ ^ (p ^ k₁)) := by
          refine frob2_eq_of_eval_eq hcard _ _ fun y u ↦ ?_
          rw [evalFrob2_add, evalFrob2_sum, evalFrob2_frob2Mono hcard hm,
            evalFrob2_frob2Mono hcard hm]
          have h0 := hiso_fst 0 y u 0
          simp only [zero_pow (hp_pow_ne _), hb₂_zero, hc₂_zero,
            hb₃_zero, hc₃_zero, mul_zero, zero_mul, sub_zero, zero_sub,
            add_zero, zero_add] at h0
          rw [Finset.sum_eq_single r₀] at h0
          · convert h0 using 1
            · simp only [evalFrob2_frob2Mono hcard hm, mul_pow, ← pow_mul, ← pow_add]
              ring_nf
            · simp only [mul_pow, ← pow_mul, ← pow_add, add_comm r₀.val k₁]
              ring
          · intro i _ hne; simp [hn₁_other i hne]
          · simp
        let r₁ := frobMod m (k₁ + r₀.val) hm
        have hr₁_ne_r₀ : r₁ ≠ r₀ := frobMod_add_ne_self hm hp₁.one_le_k (by omega) r₀
        have hf := congrFun (congrFun h_yu1_mat (frobMod m (2 * k₁ + r₁.val) hm)) r₁
        rw [Pi.add_apply, Pi.add_apply, eval_sum_frob2Mono_single_left hm n₂ r₁] at hf
        simp only [frob2Mono_apply, frobMod_val_self, eq_false hr₁_ne_r₀, and_false, ↓reduceIte,
          zero_add] at hf
        exact hf
      · have hf := congrFun (congrFun h_xv1_mat r) (frobMod m (2 * k₁ + r.val) hm)
        rw [Pi.add_apply, Pi.add_apply, eval_sum_frob2Mono_single_right hm n₂ r] at hf
        have hno2 : ¬ (r = r₀ ∧
            frobMod m (2 * k₁ + r.val) hm = frobMod m (k₁ + r₀.val) hm) := by
          rintro ⟨rfl, hB⟩
          rw [frobMod_eq_iff] at hB
          have hdvd : m ∣ (2 * k₁ + r.val) - (k₁ + r.val) := dvd_sub_of_mod_eq (by omega) hB
          have hs1 : 2 * k₁ + r.val - (k₁ + r.val) = k₁ := by omega
          rw [hs1] at hdvd
          have hk1_pos := hp₁.one_le_k
          have := Nat.le_of_dvd hk1_pos hdvd
          omega
        simp only [frob2Mono_apply, frobMod_val_self, eq_false hno2, ↓reduceIte, zero_add] at hf
        simpa using hf
    have hn₁_eq : n₁ r₀ = a₂ ^ (p ^ k₁) * a₃ := by
      have hf := congrFun (congrFun h_xu1_mat (frobMod m (k₁ + r₀.val) hm)) r₀
      rw [eval_sum_frob2Mono_left hm hp₁.one_le_k hk₁ n₁
        (fun i ↦ n₁ i * α ^ (p ^ (2 * k₁ + i.val))) r₀] at hf
      have hneq_r₀_2 : ¬ (frobMod m (k₁ + r₀.val) hm = r₀ ∧ r₀ = frobMod m (k₁ + r₀.val) hm) :=
        fun h ↦ frobMod_add_ne_self hm hp₁.one_le_k (by omega) r₀ h.1
      simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, and_self, ↓reduceIte,
        eq_false hneq_r₀_2, add_zero] at hf
      exact hf
    have hn₁_ne : n₁ r₀ ≠ 0 := hn₁_eq ▸ mul_ne_zero (pow_ne_zero _ ha₂_ne) ha₃_ne
    refine ⟨rfl, Or.inl ⟨n₁ r₀, n₄ r₀, a₂, d₂, a₃, d₃, r₀, hn₁_ne, hr₀_ne, ha₂_ne, hd₂_ne,
      ha₃_ne, hd₃_ne, ?_, ?_, ?_⟩⟩
    · refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
      have hsum1 : ∑ j : Fin m, n₁ j * x ^ (p ^ j.val) = n₁ r₀ * x ^ (p ^ r₀.val) :=
        Finset.sum_eq_single r₀ (fun i _ hne ↦ by simp [hn₁_other i hne])
          (fun h ↦ absurd (Finset.mem_univ r₀) h)
      have hsum4 : ∑ j : Fin m, n₄ j * y ^ (p ^ j.val) = n₄ r₀ * y ^ (p ^ r₀.val) :=
        Finset.sum_eq_single r₀ (fun i _ hne ↦ by simp [hn₄_other i hne])
          (fun h ↦ absurd (Finset.mem_univ r₀) h)
      rw [hN_eval, hn₃_zero, hsum1, hsum4]
      simp [hn₂_zero, blockLinearMap_apply, monomialLinearMap_apply]
    · rw [hL_eq, hb₂_zero, hc₂_zero]
      exact LinearMap.ext fun ⟨x, y⟩ ↦ by simp [blockLinearMap_apply, monomialLinearMap_apply]
    · rw [hM_eq, hb₃_zero, hc₃_zero]
      exact LinearMap.ext fun ⟨x, y⟩ ↦ by simp [blockLinearMap_apply, monomialLinearMap_apply]
  ·   have h_alt : r₀ = frobMod m (t₂.val + 2 * k₂) hm ∧
          frobMod m (2 * k₁ + r₀.val) hm = t₃ := by
        by_cases h_try : r₀ = frobMod m (t₂.val + 2 * k₂) hm ∧
            frobMod m (2 * k₁ + r₀.val) hm = t₃
        · exact h_try
        · exfalso
          simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, eq_false h_align1,
            eq_false h_try, ↓reduceIte, add_zero] at fxv
          exact hr₀_ne fxv
      have h_alt_yu : frobMod m (2 * k₁ + r₀.val) hm = t₂ ∧
          r₀ = frobMod m (t₃.val + 2 * k₂) hm := by
        by_cases h_try : frobMod m (2 * k₁ + r₀.val) hm = t₂ ∧
            r₀ = frobMod m (t₃.val + 2 * k₂) hm
        · exact h_try
        · exfalso
          have h_no2 : ¬ (frobMod m (2 * k₁ + r₀.val) hm = frobMod m (t₂.val + 2 * k₂) hm ∧
              r₀ = t₃) :=
            fun h ↦ hneq_r₀.symm (Prod.ext (h.1.trans h_alt.1.symm) (h.2.trans h_alt.2.symm))
          simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, eq_false h_try,
            eq_false h_no2, ↓reduceIte, add_zero] at fyu
          exact hr₀_ne fyu
      have ht_eq : t₂ = t₃ := h_alt_yu.1.symm.trans h_alt.2
      subst ht_eq
      have h1' := h_alt.1
      have h2' := h_alt_yu.1
      rw [fin_eq_frobMod_iff] at h1'
      rw [frobMod_eq_fin_iff] at h2'
      have hsum : (2 * k₁ + r₀.val + (t₂.val + 2 * k₂)) % m = (t₂.val + r₀.val) % m :=
        mod_add_eq' h2' h1'.symm
      have hdvd : m ∣ (2 * k₁ + r₀.val + (t₂.val + 2 * k₂)) - (t₂.val + r₀.val) :=
        dvd_sub_of_mod_eq (by omega) hsum
      have hs1 : 2 * k₁ + r₀.val + (t₂.val + 2 * k₂) - (t₂.val + r₀.val) =
          2 * (k₁ + k₂) := by omega
      rw [hs1] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hk1_pos := hp₁.one_le_k
      have hk2_pos := hp₂.one_le_k
      have hk2_le1 : k₂ ≤ m - 1 := hp₂.2.2.2.2.1
      have hk2_ne_m : 2 * k₂ ≠ m := hp₂.2.2.2.2.2.1
      rcases q with _ | _ | q
      · exfalso; simp only [Nat.mul_zero] at hq; omega
      · simp only [Nat.zero_add, Nat.mul_one] at hq
        have h_r0_ne_t2 : r₀ ≠ t₂ := fun h ↦
          hneq_r₀ (Prod.ext (h.trans h_alt_yu.1.symm) (h_alt_yu.1.trans h.symm))
        have hnot_fxv :
            ¬ (r₀ = t₂ ∧ frobMod m (2 * k₁ + r₀.val) hm = frobMod m (t₂.val + 2 * k₂) hm) :=
          fun h ↦ h_r0_ne_t2 h.1
        have hnot_fyu :
            ¬ (frobMod m (2 * k₁ + r₀.val) hm = frobMod m (t₂.val + 2 * k₂) hm ∧ r₀ = t₂) :=
          fun h ↦ h_r0_ne_t2 h.2
        simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self] at fxv fyu
        rw [ite_eq_right hnot_fxv, ite_eq_left h_alt, zero_add] at fxv
        rw [ite_eq_left h_alt_yu, ite_eq_right hnot_fyu, add_zero] at fyu
        have hc₂b₃_ne : c₂ ^ (p ^ (2 * k₂)) * b₃ ≠ 0 := by rw [← fxv]; exact hr₀_ne
        have hb₂c₃_ne : b₂ * c₃ ^ (p ^ (2 * k₂)) ≠ 0 := by rw [← fyu]; exact hr₀_ne
        have hc₂_ne : c₂ ≠ 0 := (pow_ne_zero_iff (hp_pow_ne _)).mp (left_ne_zero_of_mul hc₂b₃_ne)
        have hb₃_ne : b₃ ≠ 0 := right_ne_zero_of_mul hc₂b₃_ne
        have hb₂_ne : b₂ ≠ 0 := left_ne_zero_of_mul hb₂c₃_ne
        have hc₃_ne : c₃ ≠ 0 := (pow_ne_zero_iff (hp_pow_ne _)).mp (right_ne_zero_of_mul hb₂c₃_ne)
        have h_xu0 :
            frob2Mono m t₂.val (t₂.val + 2 * k₂) hm (a₂ * c₃ ^ (p ^ (2 * k₂))) +
              frob2Mono m (t₂.val + 2 * k₂) t₂.val hm (c₂ ^ (p ^ (2 * k₂)) * a₃) = 0 := by
          ext r c
          have h0 := congrFun (congrFun h_xu_mat.symm r) c
          simpa [hn₃_zero, frob2Mono_apply] using h0
        have ha₃_z : a₃ = 0 := by
          have hf := congrFun (congrFun h_xu0 r₀) (frobMod m (2 * k₁ + r₀.val) hm)
          simp only [Pi.add_apply, Pi.zero_apply, frob2Mono_apply, frobMod_val_self, h_alt.1.symm,
            h_alt.2, and_self, ↓reduceIte, eq_false h_r0_ne_t2, false_and, zero_add] at hf
          rcases mul_eq_zero.mp hf with hc2 | ha3
          · exact absurd ((pow_eq_zero_iff (hp_pow_ne _)).mp hc2) hc₂_ne
          · exact ha3
        have ha₂_z : a₂ = 0 := by
          have hf := congrFun (congrFun h_xu0 (frobMod m (2 * k₁ + r₀.val) hm)) r₀
          simp only [Pi.add_apply, Pi.zero_apply, frob2Mono_apply, frobMod_val_self, h_alt.1.symm,
            h_alt.2, and_self, ↓reduceIte, eq_false h_r0_ne_t2.symm, false_and, add_zero] at hf
          rcases mul_eq_zero.mp hf with ha2 | hc3
          · exact ha2
          · exact absurd ((pow_eq_zero_iff (hp_pow_ne _)).mp hc3) hc₃_ne
        have h_yv0 :
            frob2Mono m t₂.val (t₂.val + 2 * k₂) hm (b₂ * d₃ ^ (p ^ (2 * k₂))) +
              frob2Mono m (t₂.val + 2 * k₂) t₂.val hm (d₂ ^ (p ^ (2 * k₂)) * b₃) = 0 := by
          refine frob2_eq_of_eval_eq hcard _ _ fun y v ↦ ?_
          rw [evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm,
            evalFrob2_zero]
          have h0 := hiso_snd 0 y 0 v
          simp only [hn₃_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
            zero_pow (hp_pow_ne _), mul_zero, add_zero] at h0
          convert h0.symm using 1
          simp only [mul_pow, ← pow_mul, ← pow_add]; ring
        have hd₂_z : d₂ = 0 := by
          have hf := congrFun (congrFun h_yv0 r₀) (frobMod m (2 * k₁ + r₀.val) hm)
          simp only [Pi.add_apply, Pi.zero_apply, frob2Mono_apply, frobMod_val_self, h_alt.1.symm,
            h_alt.2, and_self, ↓reduceIte, eq_false h_r0_ne_t2, false_and, zero_add] at hf
          rcases mul_eq_zero.mp hf with hd2 | hb3
          · exact (pow_eq_zero_iff (hp_pow_ne _)).mp hd2
          · exact absurd hb3 hb₃_ne
        have hd₃_z : d₃ = 0 := by
          have hf := congrFun (congrFun h_yv0 (frobMod m (2 * k₁ + r₀.val) hm)) r₀
          simp only [Pi.add_apply, Pi.zero_apply, frob2Mono_apply, frobMod_val_self, h_alt.1.symm,
            h_alt.2, and_self, ↓reduceIte, eq_false h_r0_ne_t2.symm, false_and, add_zero] at hf
          rcases mul_eq_zero.mp hf with hb2 | hd3
          · exact absurd hb2 hb₂_ne
          · exact (pow_eq_zero_iff (hp_pow_ne _)).mp hd3
        by_cases hk12 : k₁ = k₂
        · subst hk12
          have hm4 : m = 4 * k₁ := by omega
          have hr₀_eq : r₀ = frobMod m (t₂.val + 2 * k₁) hm := h_alt.1
          have hn₄_other : ∀ r : Fin m, r ≠ r₀ → n₄ r = 0 := by
            intro r hne
            have hf := congrFun (congrFun h_xv_n4 r) (frobMod m (2 * k₁ + r.val) hm)
            rw [eval_sum_frob2Mono_single_right hm n₄ r] at hf
            simp only [ha₂_z, zero_mul, Pi.add_apply, frob2Mono_apply, frobMod_val_self,
              ← hr₀_eq, eq_false hne, false_and, ↓reduceIte, ite_self, add_zero] at hf
            exact hf
          have h_xu_mat0 :
              (∑ j : Fin m,
                (frob2Mono m (k₁ + j.val) j.val hm (n₁ j) +
                  frob2Mono m j.val (k₁ + j.val) hm (n₁ j * α ^ (p ^ (2 * k₁ + j.val))))) =
              frob2Mono m (t₂.val + k₁) t₂.val hm (-b' * c₂ ^ (p ^ k₁) * c₃) +
                frob2Mono m t₂.val (t₂.val + k₁) hm (-b' * α' * c₂ * c₃ ^ (p ^ k₁)) := by
            refine frob2_eq_of_eval_eq hcard _ _ fun x u ↦ ?_
            rw [evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm,
              evalFrob2_frob2Mono hcard hm]
            have h0 := hiso_fst x 0 u 0
            simp only [ha₂_z, ha₃_z, hd₂_z, hd₃_z, zero_pow (hp_pow_ne _), mul_zero, zero_mul,
              sub_zero, add_zero, Finset.sum_const_zero] at h0
            convert h0 using 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
              simp only [hp₁.add_pow_prime_pow, mul_pow, ← pow_mul, ← pow_add]; ring
            · ring
          have h_yv_mat0 :
              (∑ j : Fin m,
                (frob2Mono m (k₁ + j.val) j.val hm (n₁ j * (-b) ^ (p ^ j.val)) +
                  frob2Mono m j.val (k₁ + j.val) hm
                    (n₁ j * (-b * α) ^ (p ^ j.val)))) =
              frob2Mono m (t₂.val + k₁) t₂.val hm (b₂ ^ (p ^ k₁) * b₃) +
                frob2Mono m t₂.val (t₂.val + k₁) hm (α' ^ (p ^ (2 * k₁)) * b₂ * b₃ ^ (p ^ k₁)) := by
            refine frob2_eq_of_eval_eq hcard _ _ fun y v ↦ ?_
            rw [evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm,
              evalFrob2_frob2Mono hcard hm]
            have h0 := hiso_fst 0 y 0 v
            simp only [ha₂_z, ha₃_z, hd₂_z, hd₃_z, zero_pow (hp_pow_ne _), mul_zero, zero_mul,
              sub_zero, zero_add, add_zero, Finset.sum_const_zero] at h0
            convert h0 using 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
              simp only [zero_sub, hp₁.neg_pow_prime_pow, hp₁.add_pow_prime_pow, mul_pow,
                ← pow_mul, ← pow_add]; ring
            · simp only [mul_pow, ← pow_mul, ← pow_add]; ring
          have hneq_tk : frobMod m (t₂.val + k₁) hm ≠ t₂ := by
            simpa [Nat.add_comm] using frobMod_add_ne_self hm hk1_pos (by omega) t₂
          have hn₁_yv_eq : n₁ t₂ * (-b) ^ (p ^ t₂.val) = b₂ ^ (p ^ k₁) * b₃ := by
            have hf := congrFun (congrFun h_yv_mat0 (frobMod m (t₂.val + k₁) hm)) t₂
            have hl := eval_sum_frob2Mono_left hm hk1_pos hk₁
              (fun j ↦ n₁ j * (-b) ^ (p ^ j.val))
              (fun j ↦ n₁ j * (-b * α) ^ (p ^ j.val)) t₂
            rw [Nat.add_comm k₁ t₂.val] at hl
            rw [hl] at hf
            simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, and_self, ↓reduceIte,
              eq_false hneq_tk, false_and, add_zero] at hf
            exact hf
          have hn₁_t₂_ne : n₁ t₂ ≠ 0 :=
            left_ne_zero_of_mul (hn₁_yv_eq.symm ▸ mul_ne_zero (pow_ne_zero _ hb₂_ne) hb₃_ne)
          have h_yu_mat0 :
              (∑ j : Fin m,
                (frob2Mono m (k₁ + j.val) j.val hm (n₁ j * (a * α ^ (p ^ k₁)) ^ (p ^ j.val)) +
                  frob2Mono m (2 * k₁ + j.val) j.val hm (n₂ j))) =
              frob2Mono m t₂.val (t₂.val + k₁) hm (-a' * b₂ * c₃ ^ (p ^ k₁)) := by
            refine frob2_eq_of_eval_eq hcard _ _ fun y u ↦ ?_
            rw [evalFrob2_sum, evalFrob2_frob2Mono hcard hm]
            have h0 := hiso_fst 0 y u 0
            simp only [ha₂_z, ha₃_z, hd₂_z, hd₃_z, zero_pow (hp_pow_ne _), mul_zero, zero_mul,
              sub_zero, add_zero] at h0
            convert h0 using 1
            · simp only [evalFrob2_add]
              rw [Finset.sum_add_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [evalFrob2_frob2Mono hcard hm]
                simp only [mul_pow, ← pow_mul, ← pow_add]; ring
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [evalFrob2_frob2Mono hcard hm]
                simp only [zero_add, mul_pow, ← pow_mul, ← pow_add]; ring
            · ring
          have ha'_z : a' = 0 := by
            have hf := congrFun (congrFun h_yu_mat0 t₂) (frobMod m (t₂.val + k₁) hm)
            simp only [Finset.sum_apply, Pi.add_apply, frob2Mono_apply, frobMod_val_self,
              and_self, ↓reduceIte] at hf
            have hsum0 :
                (∑ j : Fin m,
                  ((if t₂ = frobMod m (k₁ + j.val) hm ∧ frobMod m (t₂.val + k₁) hm = j then
                      n₁ j * (a * α ^ (p ^ k₁)) ^ (p ^ j.val) else 0) +
                   (if t₂ = frobMod m (2 * k₁ + j.val) hm ∧ frobMod m (t₂.val + k₁) hm = j then
                      n₂ j else 0))) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hn1 : ¬ (t₂ = frobMod m (k₁ + j.val) hm ∧ frobMod m (t₂.val + k₁) hm = j) := by
                rintro ⟨hA, hB⟩
                rw [fin_eq_frobMod_iff] at hA; rw [frobMod_eq_fin_iff] at hB
                have hsum' : (t₂.val + k₁ + (k₁ + j.val)) % m = (j.val + t₂.val) % m :=
                  mod_add_eq' hB hA.symm
                have hd' := dvd_sub_of_mod_eq (by omega) hsum'
                have hs' : t₂.val + k₁ + (k₁ + j.val) - (j.val + t₂.val) = 2 * k₁ := by omega
                rw [hs'] at hd'; have := Nat.le_of_dvd (by omega) hd'; omega
              have hn2 :
                  ¬ (t₂ = frobMod m (2 * k₁ + j.val) hm ∧ frobMod m (t₂.val + k₁) hm = j) := by
                rintro ⟨hA, hB⟩
                rw [fin_eq_frobMod_iff] at hA; rw [frobMod_eq_fin_iff] at hB
                have hsum' : (t₂.val + k₁ + (2 * k₁ + j.val)) % m = (j.val + t₂.val) % m :=
                  mod_add_eq' hB hA.symm
                have hd' := dvd_sub_of_mod_eq (by omega) hsum'
                have hs' : t₂.val + k₁ + (2 * k₁ + j.val) - (j.val + t₂.val) = 3 * k₁ := by omega
                rw [hs'] at hd'; have := Nat.le_of_dvd (by omega) hd'; omega
              rw [ite_eq_right hn1, ite_eq_right hn2, add_zero]
            rw [hsum0] at hf
            rcases mul_eq_zero.mp hf.symm with ha'b2 | hc3
            · rcases mul_eq_zero.mp ha'b2 with ha'0 | hb2
              · exact neg_eq_zero.mp ha'0
              · exact absurd hb2 hb₂_ne
            · exact absurd ((pow_eq_zero_iff (hp_pow_ne _)).mp hc3) hc₃_ne
          have ha_z : a = 0 := by
            have hf := congrFun (congrFun h_yu_mat0 (frobMod m (k₁ + t₂.val) hm)) t₂
            simp only [Finset.sum_apply, Pi.add_apply, frob2Mono_apply, frobMod_val_self, ha'_z,
              neg_zero, zero_mul, eq_false hneq_tk.symm] at hf
            rw [Finset.sum_eq_single t₂] at hf
            · have h21 : frobMod m (k₁ + t₂.val) hm ≠ frobMod m (2 * k₁ + t₂.val) hm := by
                intro hA
                rw [frobMod_eq_iff] at hA
                have hd' := dvd_sub_of_mod_eq (by omega) hA.symm
                have hs' : 2 * k₁ + t₂.val - (k₁ + t₂.val) = k₁ := by omega
                rw [hs'] at hd'; have := Nat.le_of_dvd hk1_pos hd'; omega
              simp only [and_self, ↓reduceIte, eq_false h21, false_and, ite_self, add_zero] at hf
              rcases mul_eq_zero.mp hf with hn10 | ha0
              · exact absurd hn10 hn₁_t₂_ne
              · have ha0' := (pow_eq_zero_iff (hp_pow_ne _)).mp ha0
                rcases mul_eq_zero.mp ha0' with ha1 | hα0
                · exact ha1
                · exact absurd ((pow_eq_zero_iff (hp_pow_ne _)).mp hα0) hp₁.alpha_ne_zero
            · intro i _ hne; simp [Ne.symm hne]
            · exact absurd (Finset.mem_univ t₂)
          have hn₂_z : n₂ = 0 := by
            funext j
            have hf := congrFun (congrFun h_yu_mat0 (frobMod m (2 * k₁ + j.val) hm)) j
            simp only [Finset.sum_apply, Pi.add_apply, frob2Mono_apply, frobMod_val_self, ha_z,
              ha'_z, zero_mul, neg_zero, zero_pow (hp_pow_ne _), mul_zero, ite_self, zero_add]
              at hf
            rw [Finset.sum_eq_single j] at hf
            · simpa using hf
            · intro i _ hne; simp [Ne.symm hne]
            · simp
          have hn₁_other : ∀ j : Fin m, j ≠ t₂ → n₁ j = 0 := by
            intro j hne
            have hf := congrFun (congrFun h_xu_mat0 (frobMod m (k₁ + j.val) hm)) j
            rw [eval_sum_frob2Mono_left hm hk1_pos hk₁ n₁
              (fun i ↦ n₁ i * α ^ (p ^ (2 * k₁ + i.val))) j] at hf
            have hno1 : ¬ (frobMod m (k₁ + j.val) hm = frobMod m (t₂.val + k₁) hm ∧ j = t₂) :=
              fun h ↦ hne h.2
            have hno2 : ¬ (frobMod m (k₁ + j.val) hm = t₂ ∧ j = frobMod m (t₂.val + k₁) hm) :=
              fun ⟨hA, hB⟩ ↦ frobMod_add_pair_ne_cross (a := k₁) (b := k₁) hm (by omega) (by omega)
                t₂ j ⟨hA, by simpa [Nat.add_comm] using hB⟩
            simp only [Pi.add_apply, frob2Mono_apply, frobMod_val_self, eq_false hno1,
              eq_false hno2, ↓reduceIte, add_zero] at hf
            exact hf
          refine ⟨rfl, Or.inr ⟨hm4, ha_z, ha'_z, n₁ t₂, n₄ r₀, b₂, c₂, b₃, c₃, t₂,
            hn₁_t₂_ne, hr₀_ne, hb₂_ne, hc₂_ne, hb₃_ne, hc₃_ne, ?_, ?_, ?_⟩⟩
          · refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
            have hsum1 : ∑ j : Fin m, n₁ j * x ^ (p ^ j.val) = n₁ t₂ * x ^ (p ^ t₂.val) :=
              Finset.sum_eq_single t₂ (fun i _ hne ↦ by simp [hn₁_other i hne])
                (fun h ↦ absurd (Finset.mem_univ t₂) h)
            have hsum4 : ∑ j : Fin m, n₄ j * y ^ (p ^ j.val) = n₄ r₀ * y ^ (p ^ r₀.val) :=
              Finset.sum_eq_single r₀ (fun i _ hne ↦ by simp [hn₄_other i hne])
                (fun h ↦ absurd (Finset.mem_univ r₀) h)
            have hy_deg : y ^ (p ^ r₀.val) = y ^ (p ^ (t₂.val + 2 * k₁)) := by
              have hmod : (t₂.val + 2 * k₁) % m = r₀.val := congrArg Fin.val hr₀_eq.symm
              rcases lt_or_ge (t₂.val + 2 * k₁) m with hlt | hge
              · rw [Nat.mod_eq_of_lt hlt] at hmod; rw [hmod]
              · have hsub : t₂.val + 2 * k₁ = r₀.val + m := by
                  have hlt2 : t₂.val + 2 * k₁ - m < m := by omega
                  have hmod2 : (t₂.val + 2 * k₁ - m) % m = r₀.val := by
                    rw [Nat.mod_eq_sub_mod hge] at hmod; exact hmod
                  rw [Nat.mod_eq_of_lt hlt2] at hmod2; omega
                rw [hsub, pow_add, pow_mul, hp₁.pow_prime_pow_m]
            rw [hN_eval, hn₃_zero, hsum1, hsum4, hy_deg]
            simp [hn₂_z, blockLinearMap_apply, monomialLinearMap_apply]
          · rw [hL_eq, ha₂_z, hd₂_z]
            exact LinearMap.ext fun ⟨x, y⟩ ↦ by simp [blockLinearMap_apply, monomialLinearMap_apply]
          · rw [hM_eq, ha₃_z, hd₃_z]
            exact LinearMap.ext fun ⟨x, y⟩ ↦ by simp [blockLinearMap_apply, monomialLinearMap_apply]
        · exfalso
          have h_xu_fst0 :
              (∑ j : Fin m,
                (frob2Mono m (k₁ + j.val) j.val hm (n₁ j) +
                  frob2Mono m j.val (k₁ + j.val) hm (n₁ j * α ^ (p ^ (2 * k₁ + j.val))))) =
              frob2Mono m (t₂.val + k₂) t₂.val hm (-b' * c₂ ^ (p ^ k₂) * c₃) +
                frob2Mono m t₂.val (t₂.val + k₂) hm (-b' * α' * c₂ * c₃ ^ (p ^ k₂)) := by
            refine frob2_eq_of_eval_eq hcard _ _ fun x u ↦ ?_
            rw [evalFrob2_sum, evalFrob2_add, evalFrob2_frob2Mono hcard hm,
              evalFrob2_frob2Mono hcard hm]
            have h0 := hiso_fst x 0 u 0
            simp only [ha₂_z, ha₃_z, hd₂_z, hd₃_z, zero_pow (hp_pow_ne _), mul_zero, zero_mul,
              sub_zero, add_zero, Finset.sum_const_zero] at h0
            convert h0 using 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
              simp only [hp₁.add_pow_prime_pow, mul_pow, ← pow_mul, ← pow_add]; ring
            · ring
          have hn₁_z : n₁ = 0 := by
            funext j
            have hf := congrFun (congrFun h_xu_fst0 (frobMod m (k₁ + j.val) hm)) j
            have hl := eval_sum_frob2Mono_left hm hp₁.one_le_k hk₁ n₁
              (fun i ↦ n₁ i * α ^ (p ^ (2 * k₁ + i.val))) j
            rw [hl] at hf
            have hno1 : ¬ (frobMod m (k₁ + j.val) hm = frobMod m (t₂.val + k₂) hm ∧
                j = frobMod m t₂.val hm) := by
              rintro ⟨hA, hB⟩
              rw [fin_eq_frobMod_iff, Nat.mod_eq_of_lt t₂.isLt] at hB
              rw [hB, frobMod_eq_iff] at hA
              rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
              · have hd' := dvd_sub_of_mod_eq (by omega) hA.symm
                have hs' : t₂.val + k₂ - (k₁ + t₂.val) = k₂ - k₁ := by omega
                rw [hs'] at hd'
                have := Nat.le_of_dvd (by omega) hd'; omega
              · exact hk12 heq
              · have hd' := dvd_sub_of_mod_eq (by omega) hA
                have hs' : k₁ + t₂.val - (t₂.val + k₂) = k₁ - k₂ := by omega
                rw [hs'] at hd'
                have := Nat.le_of_dvd (by omega) hd'; omega
            have hno2 : ¬ (frobMod m (k₁ + j.val) hm = frobMod m t₂.val hm ∧
                j = frobMod m (t₂.val + k₂) hm) := by
              rintro ⟨hA, hB⟩
              rw [frobMod_eq_iff, Nat.mod_eq_of_lt t₂.isLt] at hA
              rw [fin_eq_frobMod_iff] at hB
              have hsum' : (k₁ + j.val + (t₂.val + k₂)) % m = (t₂.val + j.val) % m :=
                mod_add_eq' hA hB.symm
              have hdvd' : m ∣ (k₁ + j.val + (t₂.val + k₂)) - (t₂.val + j.val) :=
                dvd_sub_of_mod_eq (by omega) hsum'
              have hs' : k₁ + j.val + (t₂.val + k₂) - (t₂.val + j.val) = k₁ + k₂ := by omega
              rw [hs'] at hdvd'; have := Nat.le_of_dvd (by omega) hdvd'; omega
            simp only [Pi.add_apply, frob2Mono_apply, eq_false hno1, eq_false hno2, ↓reduceIte,
              add_zero] at hf
            exact hf
          have h_yu_fst0 :
              (∑ j : Fin m, frob2Mono m (2 * k₁ + j.val) j.val hm (n₂ j)) =
                frob2Mono m t₂.val (t₂.val + k₂) hm (-a' * b₂ * c₃ ^ (p ^ k₂)) := by
            refine frob2_eq_of_eval_eq hcard _ _ fun y u ↦ ?_
            rw [evalFrob2_sum, evalFrob2_frob2Mono hcard hm]
            have h0 := hiso_fst 0 y u 0
            simp only [hn₁_z, ha₂_z, ha₃_z, hd₂_z, hd₃_z, Pi.zero_apply, zero_pow (hp_pow_ne _),
              mul_zero, zero_mul, sub_zero, add_zero, zero_add, Finset.sum_const_zero] at h0
            convert h0 using 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [evalFrob2_frob2Mono hcard hm]; ring
            · simp only [mul_pow, ← pow_mul, ← pow_add]; ring
          have hn₂_z : n₂ = 0 := by
            funext j
            have hf := congrFun (congrFun h_yu_fst0 (frobMod m (2 * k₁ + j.val) hm)) j
            rw [eval_sum_frob2Mono_single_left hm n₂ j] at hf
            have hno : ¬ (frobMod m (2 * k₁ + j.val) hm = t₂ ∧
                j = frobMod m (t₂.val + k₂) hm) := by
              rintro ⟨hA, hB⟩
              rw [frobMod_eq_fin_iff] at hA; rw [fin_eq_frobMod_iff] at hB
              have hsum' : (2 * k₁ + j.val + (t₂.val + k₂)) % m = (t₂.val + j.val) % m :=
                mod_add_eq' hA hB.symm
              have hdvd' : m ∣ (2 * k₁ + j.val + (t₂.val + k₂)) - (t₂.val + j.val) :=
                dvd_sub_of_mod_eq (by omega) hsum'
              have hs' : 2 * k₁ + j.val + (t₂.val + k₂) - (t₂.val + j.val) = 2 * k₁ + k₂ := by
                omega
              rw [hs'] at hdvd'; have := Nat.le_of_dvd (by omega) hdvd'; omega
            simp only [frob2Mono_apply, frobMod_val_self, eq_false hno, ↓reduceIte] at hf
            exact hf
          obtain ⟨w, hw⟩ := γ.out.surjective ⟨(1, 0)⟩
          have h1 := congrArg (fun z ↦ z.toProd.1) hw
          have h2 : (conjByToProd γ.out.toLinearMap (w.toProd.1, w.toProd.2)).1 = 0 := by
            rw [hN_eval, hn₁_z, hn₂_z]; simp
          simp only [conjByToProd_apply, LinearEquiv.coe_coe] at h2
          rw [h2] at h1
          exact zero_ne_one h1
      · exfalso
        have hsum_lt : 2 * (k₁ + k₂) < 2 * m := by
          have : 2 * k₂ ≤ m := hk₂
          omega
        have hprod_ge : 2 * m ≤ m * (q + 2) := by
          simpa [Nat.mul_comm m 2] using Nat.mul_le_mul_left m (by omega : 2 ≤ q + 2)
        linarith
end FirstStep

end Papers.arxiv_2207_13497

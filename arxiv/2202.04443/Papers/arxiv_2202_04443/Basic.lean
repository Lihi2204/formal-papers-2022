module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hines, "From a conjecture of Collatz
   to Thompson's group F, via a conjunction of Girard", arXiv:2202.04443,
   https://arxiv.org/abs/2202.04443. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Original Collatz Bijection, Girard's Conjunction, and the Associator

This module formalizes Section 1 and the ternary conjunction of Section 3 (`star3-def`) of
Peter M. Hines, *"From a conjecture of Collatz to Thompson's group $\mathcal{F}$, via a
conjunction of Girard"* (`arXiv:2202.04443`).

## Main declarations

- `rho`: the original Collatz bijection $\rho \in \mathcal{S}(\mathbb{N})$ and its inverse.
- `rho_fixedPoint_iff`, `rho_finite_orbit_of_lt_ten`: fixed points $\{0, 1\}$ and finite orbits
  on $\{0, \dots, 9\} \setminus \{8\}$.
- `OriginalCollatzConjecture`: the 1932 Original Collatz Conjecture that the $\rho$-orbit of $8$
  is infinite.
- `girardStar`, `girardStar_apply`, `girardStarHom`, `girardStarHom_injective`: Girard's
  conjunction $\star$ as an injective group homomorphism
  $\mathcal{S}(\mathbb{N})^2 \hookrightarrow \mathcal{S}(\mathbb{N})$.
- `lambda`, `lambda_iterate`, `lambda_ne_rho`, `lambda_eq_rho_iff`: the reduced Collatz bijection
  $\lambda(n) = \rho(n+1) - 1$ and the no-coincidence lemma.
- `alpha`, `alpha_nat`, `alpha_pentagon`: the associator $\alpha = \lambda \rho^{-1}$, naturality
  $\alpha (f \star (g \star h)) = ((f \star g) \star h) \alpha$, and MacLane's pentagon identity.
- `starThree`, `starThreeHom`, `starThreeHom_injective`: ternary generalized conjunction $\star_3$.

## Source correspondence

- `arXiv_version.tex`:
  - Definition 1 (`L125-144`): `rho`
  - Lemma 2 (`L145-149`): `rho_fixedPoint_iff`, `rho_finite_orbit_of_lt_ten`
  - Conjecture (`L151-152`): `OriginalCollatzConjecture`
  - Definition 4 (`L156-164`): `girardStar`, `girardStarHom`, `girardStarHom_injective`
  - Definition `rcb-def` (`L169-178`): `lambda`, `lambda_iterate`,
    `originalCollatzConjecture_iff_lambda`
  - Lemma `noCoincidence-lem` (`L181-193`): `lambda_ne_rho`, `lambda_eq_rho_iff`
  - Inverses (`L195-213`): `rho_inv_apply_formula`, `lambda_inv_apply_formula`
  - Definition `assoc-def` (`L215-231`): `alpha`
  - Lemma `nat-lemma` (`L246-257`): `alpha_nat`, `alpha_nat_apply`
  - Definition `star3-def` (`L356-367`): `starThree`, `starThreeHom`

## Formalization Notes

- Proof of Lemma `nat-lemma` (`arXiv_version.tex:254`): prints `2h((n-3)/4) - 1` instead of
  `2h((n-3)/4) + 1` in the `n ≡ 3 (mod 4)` case (the lemma statement itself is true).
-/

public section

namespace Papers.arxiv_2202_04443

private lemma nat_even_or_odd (n : ℕ) : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 :=
  ⟨n / 2, by omega⟩

private lemma nat_mod_three_cases (n : ℕ) :
    n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
  omega

private lemma pow_inj_of_not_periodic {α : Type*} (f : Equiv.Perm α) (x : α)
    (hne : ∀ k : ℕ, 0 < k → (f ^ k) x ≠ x) :
    Function.Injective fun k : ℕ ↦ (f ^ k) x := by
  intro i j hij
  dsimp only at hij
  rcases le_total i j with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hd : j = i + (j - i) := (Nat.add_sub_of_le hle).symm
      rw [hd, pow_add, Equiv.Perm.mul_apply] at hij
      exact absurd ((f ^ i).injective hij.symm) (hne (j - i) (Nat.sub_pos_of_lt hlt))
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hd : i = j + (i - j) := (Nat.add_sub_of_le hle).symm
      rw [hd, pow_add, Equiv.Perm.mul_apply] at hij
      exact absurd ((f ^ j).injective hij) (hne (i - j) (Nat.sub_pos_of_lt hlt))

/-! ### 1. The Original Collatz Bijection and the O.C.C. -/

/-- The original Collatz bijection $\rho \in \mathcal{S}(\mathbb{N})$ sending
`3k ↦ 2k`, `3k + 1 ↦ 4k + 1`, and `3k + 2 ↦ 4k + 3`. -/
def rho : Equiv.Perm ℕ where
  toFun n :=
    if n % 3 = 0 then 2 * (n / 3)
    else if n % 3 = 1 then 4 * (n / 3) + 1
    else 4 * (n / 3) + 3
  invFun n :=
    if n % 2 = 0 then 3 * (n / 2)
    else if n % 4 = 1 then 3 * (n / 4) + 1
    else 3 * (n / 4) + 2
  left_inv n := by dsimp only; split_ifs <;> omega
  right_inv n := by dsimp only; split_ifs <;> omega

/-- Piecewise formula for `rho` matching Definition 1 (`2n/3`, `(4n-1)/3`, `(4n+1)/3`). -/
theorem rho_apply_formula (n : ℕ) :
    rho n =
      if n % 3 = 0 then 2 * n / 3
      else if n % 3 = 1 then (4 * n - 1) / 3
      else (4 * n + 1) / 3 := by
  change (if n % 3 = 0 then 2 * (n / 3)
    else if n % 3 = 1 then 4 * (n / 3) + 1
    else 4 * (n / 3) + 3) = _
  split_ifs <;> omega

/-- Piecewise formula for `rho⁻¹` (`3n/2`, `(3n+1)/4`, `(3n-1)/4`). -/
theorem rho_inv_apply_formula (n : ℕ) :
    rho⁻¹ n =
      if n % 2 = 0 then 3 * n / 2
      else if n % 4 = 1 then (3 * n + 1) / 4
      else (3 * n - 1) / 4 := by
  change (if n % 2 = 0 then 3 * (n / 2)
    else if n % 4 = 1 then 3 * (n / 4) + 1
    else 3 * (n / 4) + 2) = _
  split_ifs <;> omega

@[simp] theorem rho_three_mul (k : ℕ) : rho (3 * k) = 2 * k := by
  rw [rho_apply_formula]; split_ifs <;> omega

@[simp] theorem rho_three_mul_add_one (k : ℕ) : rho (3 * k + 1) = 4 * k + 1 := by
  rw [rho_apply_formula]; split_ifs <;> omega

@[simp] theorem rho_three_mul_add_two (k : ℕ) : rho (3 * k + 2) = 4 * k + 3 := by
  rw [rho_apply_formula]; split_ifs <;> omega

@[simp] theorem rho_inv_two_mul (k : ℕ) : rho⁻¹ (2 * k) = 3 * k := by
  rw [rho_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem rho_inv_four_mul_add_one (k : ℕ) : rho⁻¹ (4 * k + 1) = 3 * k + 1 := by
  rw [rho_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem rho_inv_four_mul_add_three (k : ℕ) : rho⁻¹ (4 * k + 3) = 3 * k + 2 := by
  rw [rho_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem rho_zero : rho 0 = 0 := by simpa using rho_three_mul 0
@[simp] theorem rho_one : rho 1 = 1 := by simpa using rho_three_mul_add_one 0
@[simp] theorem rho_inv_zero : rho⁻¹ 0 = 0 := by simpa using rho_inv_two_mul 0
@[simp] theorem rho_inv_one : rho⁻¹ 1 = 1 := by simpa using rho_inv_four_mul_add_one 0

/-- The unique fixed points of `rho` in `ℕ` are `0` and `1`. -/
theorem rho_fixedPoint_iff (n : ℕ) : rho n = n ↔ n = 0 ∨ n = 1 := by
  rw [rho_apply_formula]; split_ifs <;> omega

/-- Set-level characterization of the fixed points of `rho`. -/
theorem rho_fixedPoints : {n : ℕ | rho n = n} = {0, 1} := by
  ext n; exact rho_fixedPoint_iff n

private theorem rho_two : rho 2 = 3 := by simpa using rho_three_mul_add_two 0
private theorem rho_three : rho 3 = 2 := by simpa using rho_three_mul 1
private theorem rho_four : rho 4 = 5 := by simpa using rho_three_mul_add_one 1
private theorem rho_five : rho 5 = 7 := by simpa using rho_three_mul_add_two 1
private theorem rho_six : rho 6 = 4 := by simpa using rho_three_mul 2
private theorem rho_seven : rho 7 = 9 := by simpa using rho_three_mul_add_one 2
private theorem rho_nine : rho 9 = 6 := by simpa using rho_three_mul 3

private theorem iterate_pow_eq_self_range_finite {α : Type*} (f : Equiv.Perm α) {x : α}
    {p : ℕ} (hp : 0 < p) (hfp : (f ^ p) x = x) :
    (Set.range fun k : ℕ ↦ (f ^ k) x).Finite := by
  refine ((Set.finite_univ (α := Fin p)).image fun i : Fin p ↦ (f ^ (i : ℕ)) x).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨k % p, Nat.mod_lt k hp⟩, Set.mem_univ _, ?_⟩
  have hdiv : k = k % p + p * (k / p) := by rw [Nat.add_comm, Nat.div_add_mod]
  have hpow_mul : ∀ q : ℕ, (f ^ (p * q)) x = x := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfp, ih]
  dsimp only
  conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hpow_mul]

/-- The orbits under `rho` of `{0, ..., 9} \ {8}` are explicit cycles of period `1`, `2`, or `5`,
and hence finite. -/
theorem rho_finite_orbit_of_lt_ten {n : ℕ} (hn : n < 10) (hne : n ≠ 8) :
    (Set.range fun k : ℕ ↦ (rho ^ k) n).Finite := by
  have hpow1 : ∀ m, rho m = m → (rho ^ 1) m = m := fun m h ↦ by simpa using h
  have hpow2 : ∀ a b, rho a = b → rho b = a → (rho ^ 2) a = a := fun a b ha hb ↦ by
    rw [pow_two, Equiv.Perm.mul_apply, ha, hb]
  have hpow5 : ∀ a b c d e, rho a = b → rho b = c → rho c = d → rho d = e → rho e = a →
      (rho ^ 5) a = a := fun a b c d e hab hbc hcd hde hea ↦ by
    simp only [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl, pow_add, pow_one, Equiv.Perm.mul_apply,
      hab, hbc, hcd, hde, hea]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iterate_pow_eq_self_range_finite rho Nat.one_pos (hpow1 0 rho_zero)
  · exact iterate_pow_eq_self_range_finite rho Nat.one_pos (hpow1 1 rho_one)
  · exact iterate_pow_eq_self_range_finite rho (by omega) (hpow2 2 3 rho_two rho_three)
  · exact iterate_pow_eq_self_range_finite rho (by omega) (hpow2 3 2 rho_three rho_two)
  · exact iterate_pow_eq_self_range_finite rho (by omega)
      (hpow5 4 5 7 9 6 rho_four rho_five rho_seven rho_nine rho_six)
  · exact iterate_pow_eq_self_range_finite rho (by omega)
      (hpow5 5 7 9 6 4 rho_five rho_seven rho_nine rho_six rho_four)
  · exact iterate_pow_eq_self_range_finite rho (by omega)
      (hpow5 6 4 5 7 9 rho_six rho_four rho_five rho_seven rho_nine)
  · exact iterate_pow_eq_self_range_finite rho (by omega)
      (hpow5 7 9 6 4 5 rho_seven rho_nine rho_six rho_four rho_five)
  · exact iterate_pow_eq_self_range_finite rho (by omega)
      (hpow5 9 6 4 5 7 rho_nine rho_six rho_four rho_five rho_seven)

/-- **The Original Collatz Conjecture (O.C.C., 1932)**: the orbit of `8` under `rho` is infinite. -/
def OriginalCollatzConjecture : Prop :=
  (Set.range fun k : ℕ ↦ (rho ^ k) 8).Infinite

/-- Definitional expansion of `OriginalCollatzConjecture`. -/
theorem originalCollatzConjecture_def :
    OriginalCollatzConjecture = (Set.range fun k : ℕ ↦ (rho ^ k) 8).Infinite := by
  rw [OriginalCollatzConjecture]

/-- `OriginalCollatzConjecture` holds iff `k ↦ (rho ^ k) 8` is non-periodic (`(rho ^ k) 8 ≠ 8`
for all `k > 0`). -/
theorem originalCollatzConjecture_iff_not_periodic :
    OriginalCollatzConjecture ↔ ∀ k : ℕ, 0 < k → (rho ^ k) 8 ≠ 8 := by
  constructor
  · intro hinf k hk heq
    exact hinf (iterate_pow_eq_self_range_finite rho hk heq)
  · intro hne
    exact Set.infinite_range_of_injective (pow_inj_of_not_periodic rho 8 hne)

/-! ### 2. Girard's Conjunction and Ternary Conjunction -/

/-- Girard's conjunction `a ⋆ b ∈ Equiv.Perm ℕ` acting by `a` on even indices (`2k ↦ 2 * a k`)
and by `b` on odd indices (`2k + 1 ↦ 2 * b k + 1`). -/
def girardStar (a b : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun n := if n % 2 = 0 then 2 * a (n / 2) else 2 * b (n / 2) + 1
  invFun n := if n % 2 = 0 then 2 * a⁻¹ (n / 2) else 2 * b⁻¹ (n / 2) + 1
  left_inv n := by
    dsimp only
    by_cases hn : n % 2 = 0
    · have h2 : (2 * a (n / 2)) % 2 = 0 := by omega
      have hdiv : (2 * a (n / 2)) / 2 = a (n / 2) := by omega
      have hinv : a⁻¹ (a (n / 2)) = n / 2 := by
        rw [Equiv.Perm.inv_def]; exact a.symm_apply_apply (n / 2)
      simp only [hn, ↓reduceIte, h2, hdiv, hinv]
      omega
    · have h2 : (2 * b (n / 2) + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * b (n / 2) + 1) / 2 = b (n / 2) := by omega
      have hinv : b⁻¹ (b (n / 2)) = n / 2 := by
        rw [Equiv.Perm.inv_def]; exact b.symm_apply_apply (n / 2)
      simp only [hn, ↓reduceIte, h2, hdiv, hinv]
      omega
  right_inv n := by
    dsimp only
    by_cases hn : n % 2 = 0
    · have h2 : (2 * a⁻¹ (n / 2)) % 2 = 0 := by omega
      have hdiv : (2 * a⁻¹ (n / 2)) / 2 = a⁻¹ (n / 2) := by omega
      have hinv : a (a⁻¹ (n / 2)) = n / 2 := by
        rw [Equiv.Perm.inv_def]; exact a.apply_symm_apply (n / 2)
      simp only [hn, ↓reduceIte, h2, hdiv, hinv]
      omega
    · have h2 : (2 * b⁻¹ (n / 2) + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * b⁻¹ (n / 2) + 1) / 2 = b⁻¹ (n / 2) := by omega
      have hinv : b (b⁻¹ (n / 2)) = n / 2 := by
        rw [Equiv.Perm.inv_def]; exact b.apply_symm_apply (n / 2)
      simp only [hn, ↓reduceIte, h2, hdiv, hinv]
      omega

/-- Infix notation for Girard's conjunction `girardStar`. -/
scoped infixr:70 " ⋆ " => girardStar

/-- Piecewise evaluation formula for `girardStar`. -/
theorem girardStar_apply (a b : Equiv.Perm ℕ) (n : ℕ) :
    (a ⋆ b) n = if n % 2 = 0 then 2 * a (n / 2) else 2 * b (n / 2) + 1 := by
  rfl

@[simp] theorem girardStar_two_mul (a b : Equiv.Perm ℕ) (k : ℕ) :
    (a ⋆ b) (2 * k) = 2 * a k := by
  rw [girardStar_apply]; simp

@[simp] theorem girardStar_two_mul_add_one (a b : Equiv.Perm ℕ) (k : ℕ) :
    (a ⋆ b) (2 * k + 1) = 2 * b k + 1 := by
  rw [girardStar_apply]
  have h2 : (2 * k + 1) / 2 = k := by omega
  split_ifs with h
  · omega
  · rw [h2]

@[simp] theorem girardStar_one_one : (1 : Equiv.Perm ℕ) ⋆ 1 = 1 := by
  ext n; rw [girardStar_apply]; split_ifs <;> simp <;> omega

/-- Functoriality (interchange law) of Girard's conjunction:
`(a * c) ⋆ (b * d) = (a ⋆ b) * (c ⋆ d)`. -/
theorem girardStar_mul (a b c d : Equiv.Perm ℕ) :
    (a * c) ⋆ (b * d) = (a ⋆ b) * (c ⋆ d) := by
  ext n
  rcases nat_even_or_odd n with ⟨k, rfl | rfl⟩ <;> simp

@[simp] theorem girardStar_inv (a b : Equiv.Perm ℕ) : (a ⋆ b)⁻¹ = a⁻¹ ⋆ b⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← girardStar_mul, mul_inv_cancel, mul_inv_cancel, girardStar_one_one]

/-- Girard's conjunction bundled as a group homomorphism
`Equiv.Perm ℕ × Equiv.Perm ℕ →* Equiv.Perm ℕ`. -/
def girardStarHom : Equiv.Perm ℕ × Equiv.Perm ℕ →* Equiv.Perm ℕ where
  toFun p := p.1 ⋆ p.2
  map_one' := girardStar_one_one
  map_mul' _ _ := girardStar_mul _ _ _ _

@[simp] theorem girardStarHom_apply (p : Equiv.Perm ℕ × Equiv.Perm ℕ) :
    girardStarHom p = p.1 ⋆ p.2 := by
  rw [girardStarHom]; rfl

/-- Injectivity of Girard's conjunction homomorphism `girardStarHom`. -/
theorem girardStarHom_injective : Function.Injective girardStarHom := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  ext k
  · have h2 := DFunLike.congr_fun h (2 * k)
    simp only [girardStarHom_apply, girardStar_two_mul] at h2
    exact Nat.mul_left_cancel (by omega) h2
  · have h2 := DFunLike.congr_fun h (2 * k + 1)
    simp only [girardStarHom_apply, girardStar_two_mul_add_one] at h2
    exact Nat.mul_left_cancel (by omega) (Nat.add_right_cancel h2)

/-- Left-hand slice `a ↦ a ⋆ 1` of Girard's conjunction is injective. -/
theorem girardStar_left_injective : Function.Injective fun a : Equiv.Perm ℕ ↦ a ⋆ 1 := by
  intro a₁ a₂ h
  exact congrArg Prod.fst (girardStarHom_injective (show girardStarHom (a₁, 1) =
    girardStarHom (a₂, 1) from h))

/-- Right-hand slice `b ↦ 1 ⋆ b` of Girard's conjunction is injective. -/
theorem girardStar_right_injective : Function.Injective fun b : Equiv.Perm ℕ ↦ 1 ⋆ b := by
  intro b₁ b₂ h
  exact congrArg Prod.snd (girardStarHom_injective (show girardStarHom (1, b₁) =
    girardStarHom (1, b₂) from h))

/-- The ternary conjunction `(f ⋆₃ g ⋆₃ h) ∈ Equiv.Perm ℕ` acting on `3k`, `3k + 1`, `3k + 2`. -/
def starThree (f g h : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun n :=
    if n % 3 = 0 then 3 * f (n / 3)
    else if n % 3 = 1 then 3 * g (n / 3) + 1
    else 3 * h (n / 3) + 2
  invFun n :=
    if n % 3 = 0 then 3 * f⁻¹ (n / 3)
    else if n % 3 = 1 then 3 * g⁻¹ (n / 3) + 1
    else 3 * h⁻¹ (n / 3) + 2
  left_inv n := by
    dsimp only
    split_ifs <;> try omega
    · rw [show (3 * f (n / 3)) / 3 = f (n / 3) by omega, Equiv.Perm.inv_def, f.symm_apply_apply]
      omega
    · rw [show (3 * g (n / 3) + 1) / 3 = g (n / 3) by omega, Equiv.Perm.inv_def,
        g.symm_apply_apply]
      omega
    · rw [show (3 * h (n / 3) + 2) / 3 = h (n / 3) by omega, Equiv.Perm.inv_def,
        h.symm_apply_apply]
      omega
  right_inv n := by
    dsimp only
    split_ifs <;> try omega
    · rw [show (3 * f⁻¹ (n / 3)) / 3 = f⁻¹ (n / 3) by omega, Equiv.Perm.inv_def,
        f.apply_symm_apply]
      omega
    · rw [show (3 * g⁻¹ (n / 3) + 1) / 3 = g⁻¹ (n / 3) by omega, Equiv.Perm.inv_def,
        g.apply_symm_apply]
      omega
    · rw [show (3 * h⁻¹ (n / 3) + 2) / 3 = h⁻¹ (n / 3) by omega, Equiv.Perm.inv_def,
        h.apply_symm_apply]
      omega

/-- Piecewise evaluation formula for `starThree`. -/
theorem starThree_apply (f g h : Equiv.Perm ℕ) (n : ℕ) :
    starThree f g h n =
      if n % 3 = 0 then 3 * f (n / 3)
      else if n % 3 = 1 then 3 * g (n / 3) + 1
      else 3 * h (n / 3) + 2 := by
  rfl

@[simp] theorem starThree_three_mul (f g h : Equiv.Perm ℕ) (k : ℕ) :
    starThree f g h (3 * k) = 3 * f k := by
  rw [starThree_apply]; simp

@[simp] theorem starThree_three_mul_add_one (f g h : Equiv.Perm ℕ) (k : ℕ) :
    starThree f g h (3 * k + 1) = 3 * g k + 1 := by
  rw [starThree_apply]
  split_ifs with h0 h1
  · omega
  · rw [show (3 * k + 1) / 3 = k by omega]
  · omega

@[simp] theorem starThree_three_mul_add_two (f g h : Equiv.Perm ℕ) (k : ℕ) :
    starThree f g h (3 * k + 2) = 3 * h k + 2 := by
  rw [starThree_apply]
  split_ifs with h0 h1
  · omega
  · omega
  · rw [show (3 * k + 2) / 3 = k by omega]

@[simp] theorem starThree_one :
    starThree (1 : Equiv.Perm ℕ) 1 1 = 1 := by
  ext n; rw [starThree_apply]; split_ifs <;> simp <;> omega

/-- Functoriality of the ternary conjunction `starThree`. -/
theorem starThree_mul (f₁ g₁ h₁ f₂ g₂ h₂ : Equiv.Perm ℕ) :
    starThree (f₁ * f₂) (g₁ * g₂) (h₁ * h₂) =
      starThree f₁ g₁ h₁ * starThree f₂ g₂ h₂ := by
  ext n
  rcases nat_mod_three_cases n with hm | hm | hm
  · have hn : n = 3 * (n / 3) := by omega
    conv_lhs => rw [hn]
    conv_rhs => rw [hn]
    simp
  · have hn : n = 3 * (n / 3) + 1 := by omega
    conv_lhs => rw [hn]
    conv_rhs => rw [hn]
    simp
  · have hn : n = 3 * (n / 3) + 2 := by omega
    conv_lhs => rw [hn]
    conv_rhs => rw [hn]
    simp

@[simp] theorem starThree_inv (f g h : Equiv.Perm ℕ) :
    (starThree f g h)⁻¹ = starThree f⁻¹ g⁻¹ h⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← starThree_mul, mul_inv_cancel, mul_inv_cancel,
    mul_inv_cancel, starThree_one]

/-- `starThree` bundled as an injective group homomorphism
`Equiv.Perm ℕ × Equiv.Perm ℕ × Equiv.Perm ℕ →* Equiv.Perm ℕ`. -/
def starThreeHom :
    Equiv.Perm ℕ × Equiv.Perm ℕ × Equiv.Perm ℕ →* Equiv.Perm ℕ where
  toFun p := starThree p.1 p.2.1 p.2.2
  map_one' := starThree_one
  map_mul' _ _ := starThree_mul _ _ _ _ _ _

@[simp] theorem starThreeHom_apply
    (p : Equiv.Perm ℕ × Equiv.Perm ℕ × Equiv.Perm ℕ) :
    starThreeHom p = starThree p.1 p.2.1 p.2.2 := by
  rw [starThreeHom]; rfl

/-- Injectivity of `starThreeHom`. -/
theorem starThreeHom_injective : Function.Injective starThreeHom := by
  intro ⟨f₁, g₁, h₁⟩ ⟨f₂, g₂, h₂⟩ heq
  ext k
  · have h := DFunLike.congr_fun heq (3 * k)
    simp only [starThreeHom_apply, starThree_three_mul] at h
    exact Nat.mul_left_cancel (by omega) h
  · have h := DFunLike.congr_fun heq (3 * k + 1)
    simp only [starThreeHom_apply, starThree_three_mul_add_one] at h
    exact Nat.mul_left_cancel (by omega) (Nat.add_right_cancel h)
  · have h := DFunLike.congr_fun heq (3 * k + 2)
    simp only [starThreeHom_apply, starThree_three_mul_add_two] at h
    exact Nat.mul_left_cancel (by omega) (Nat.add_right_cancel h)

/-! ### 3. The Reduced Collatz Bijection and the No-Coincidence Lemma -/

private theorem rho_succ_pos (n : ℕ) : 0 < rho (n + 1) := by
  by_contra h
  have h0 : rho (n + 1) = rho 0 := by rw [rho_zero]; omega
  exact Nat.succ_ne_zero n (rho.injective h0)

private theorem rho_inv_succ_pos (n : ℕ) : 0 < rho⁻¹ (n + 1) := by
  by_contra h
  have h0 : rho⁻¹ (n + 1) = rho⁻¹ 0 := by rw [rho_inv_zero]; omega
  exact Nat.succ_ne_zero n (rho⁻¹.injective h0)

/-- The reduced Collatz bijection $\lambda \in \mathcal{S}(\mathbb{N})$ given by
$\lambda(n) = \rho(n + 1) - 1$. -/
def lambda : Equiv.Perm ℕ where
  toFun n := rho (n + 1) - 1
  invFun n := rho⁻¹ (n + 1) - 1
  left_inv n := by
    dsimp only
    have hpos := rho_succ_pos n
    rw [Nat.sub_add_cancel hpos]
    change rho.symm (rho (n + 1)) - 1 = n
    rw [rho.symm_apply_apply (n + 1)]
    omega
  right_inv n := by
    dsimp only
    have hpos := rho_inv_succ_pos n
    rw [Nat.sub_add_cancel hpos]
    change rho (rho.symm (n + 1)) - 1 = n
    rw [rho.apply_symm_apply (n + 1)]
    omega

/-- Defining identity `lambda n = rho (n + 1) - 1`. -/
theorem lambda_apply (n : ℕ) : lambda n = rho (n + 1) - 1 := by
  rfl

/-- Inverse identity `lambda⁻¹ n = rho⁻¹ (n + 1) - 1`. -/
theorem lambda_inv_apply (n : ℕ) : lambda⁻¹ n = rho⁻¹ (n + 1) - 1 := by
  rfl

/-- Successor conjugation law `lambda n + 1 = rho (n + 1)`. -/
theorem lambda_apply_succ_eq (n : ℕ) : lambda n + 1 = rho (n + 1) := by
  rw [lambda_apply]
  exact Nat.sub_add_cancel (rho_succ_pos n)

/-- Piecewise formula for `lambda` matching Definition `rcb-def`. -/
theorem lambda_apply_formula (n : ℕ) :
    lambda n =
      if n % 3 = 0 then 4 * n / 3
      else if n % 3 = 1 then (4 * n + 2) / 3
      else (2 * n - 1) / 3 := by
  have h := lambda_apply_succ_eq n
  rw [rho_apply_formula] at h
  split_ifs at h ⊢ <;> omega

/-- Piecewise formula for `lambda⁻¹` matching Section 1.2. -/
theorem lambda_inv_apply_formula (n : ℕ) :
    lambda⁻¹ n =
      if n % 4 = 0 then 3 * n / 4
      else if n % 4 = 2 then (3 * n - 2) / 4
      else (3 * n + 1) / 2 := by
  have h := lambda_inv_apply n
  rw [rho_inv_apply_formula] at h
  split_ifs at h ⊢ <;> omega

@[simp] theorem lambda_three_mul (k : ℕ) : lambda (3 * k) = 4 * k := by
  rw [lambda_apply_formula]; split_ifs <;> omega

@[simp] theorem lambda_three_mul_add_one (k : ℕ) : lambda (3 * k + 1) = 4 * k + 2 := by
  rw [lambda_apply_formula]; split_ifs <;> omega

@[simp] theorem lambda_three_mul_add_two (k : ℕ) : lambda (3 * k + 2) = 2 * k + 1 := by
  rw [lambda_apply_formula]; split_ifs <;> omega

@[simp] theorem lambda_inv_four_mul (k : ℕ) : lambda⁻¹ (4 * k) = 3 * k := by
  rw [lambda_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem lambda_inv_four_mul_add_two (k : ℕ) : lambda⁻¹ (4 * k + 2) = 3 * k + 1 := by
  rw [lambda_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem lambda_inv_two_mul_add_one (k : ℕ) : lambda⁻¹ (2 * k + 1) = 3 * k + 2 := by
  rw [lambda_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem lambda_zero : lambda 0 = 0 := by simpa using lambda_three_mul 0

/-- Iterated successor conjugation: `(lambda ^ K) n + 1 = (rho ^ K) (n + 1)`. -/
theorem lambda_pow_succ_eq (K n : ℕ) : (lambda ^ K) n + 1 = (rho ^ K) (n + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
      lambda_apply_succ_eq, ih]

/-- Iterated reduced Collatz formula `(lambda ^ K) n = (rho ^ K) (n + 1) - 1`. -/
theorem lambda_iterate (K n : ℕ) : (lambda ^ K) n = (rho ^ K) (n + 1) - 1 := by
  have h := lambda_pow_succ_eq K n
  omega

/-- The Original Collatz Conjecture is equivalent to the infinitude of the `lambda`-orbit
of `7`. -/
theorem originalCollatzConjecture_iff_lambda :
    OriginalCollatzConjecture ↔ (Set.range fun k : ℕ ↦ (lambda ^ k) 7).Infinite := by
  rw [originalCollatzConjecture_iff_not_periodic]
  constructor
  · intro hne
    refine Set.infinite_range_of_injective (pow_inj_of_not_periodic lambda 7 fun k hk heq ↦ ?_)
    have hk7 : (lambda ^ k) 7 + 1 = (rho ^ k) 8 := lambda_pow_succ_eq k 7
    exact hne k hk (by omega)
  · intro hinf k hk heq
    have hk7 : (lambda ^ k) 7 + 1 = (rho ^ k) 8 := lambda_pow_succ_eq k 7
    have hlam : (lambda ^ k) 7 = 7 := by omega
    exact hinf (iterate_pow_eq_self_range_finite lambda hk hlam)

/-- **No-Coincidence Lemma**: `lambda ≠ rho`. -/
theorem lambda_ne_rho : lambda ≠ rho := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  rw [show lambda 1 = 2 by simpa using lambda_three_mul_add_one 0, rho_one] at h1
  omega

/-- **No-Coincidence Lemma**: `lambda n = rho n ↔ n = 0` for all `n : ℕ`. -/
theorem lambda_eq_rho_iff (n : ℕ) : lambda n = rho n ↔ n = 0 := by
  rw [lambda_apply_formula, rho_apply_formula]
  split_ifs <;> omega

/-! ### 4. The Associator, Naturality, and MacLane's Pentagon -/

/-- The associator $\alpha = \lambda \rho^{-1} \in \mathcal{S}(\mathbb{N})$. -/
def alpha : Equiv.Perm ℕ := lambda * rho⁻¹

/-- Definitional identity `alpha = lambda * rho⁻¹`. -/
theorem alpha_def : alpha = lambda * rho⁻¹ := by
  rw [alpha]

/-- Inverse associator identity `alpha⁻¹ = rho * lambda⁻¹`. -/
theorem alpha_inv_def : alpha⁻¹ = rho * lambda⁻¹ := by
  rw [alpha_def, mul_inv_rev, inv_inv]

/-- Conjugation expression `alpha n = rho (rho⁻¹ n + 1) - 1`. -/
theorem alpha_apply_eq_rho (n : ℕ) : alpha n = rho (rho⁻¹ n + 1) - 1 := by
  rw [alpha_def, Equiv.Perm.mul_apply, lambda_apply]

/-- Explicit piecewise formula for `alpha` matching Definition `assoc-def`. -/
theorem alpha_apply_formula (n : ℕ) :
    alpha n =
      if n % 2 = 0 then 2 * n
      else if n % 4 = 1 then n + 1
      else (n - 1) / 2 := by
  rw [alpha_def, Equiv.Perm.mul_apply, lambda_apply_formula, rho_inv_apply_formula]
  split_ifs <;> omega

/-- Explicit piecewise formula for `alpha⁻¹` matching Definition `assoc-def`. -/
theorem alpha_inv_apply_formula (n : ℕ) :
    alpha⁻¹ n =
      if n % 4 = 0 then n / 2
      else if n % 4 = 2 then n - 1
      else 2 * n + 1 := by
  have h : alpha⁻¹ n = rho (lambda⁻¹ n) := by
    rw [alpha_def, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
  rw [h, rho_apply_formula, lambda_inv_apply_formula]
  split_ifs <;> omega

@[simp] theorem alpha_two_mul (k : ℕ) : alpha (2 * k) = 4 * k := by
  rw [alpha_apply_formula]; split_ifs <;> omega

@[simp] theorem alpha_four_mul_add_one (k : ℕ) : alpha (4 * k + 1) = 4 * k + 2 := by
  rw [alpha_apply_formula]; split_ifs <;> omega

@[simp] theorem alpha_four_mul_add_three (k : ℕ) : alpha (4 * k + 3) = 2 * k + 1 := by
  rw [alpha_apply_formula]; split_ifs <;> omega

@[simp] theorem alpha_inv_four_mul (k : ℕ) : alpha⁻¹ (4 * k) = 2 * k := by
  rw [alpha_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem alpha_inv_four_mul_add_two (k : ℕ) : alpha⁻¹ (4 * k + 2) = 4 * k + 1 := by
  rw [alpha_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem alpha_inv_two_mul_add_one (k : ℕ) : alpha⁻¹ (2 * k + 1) = 4 * k + 3 := by
  rw [alpha_inv_apply_formula]; split_ifs <;> omega

@[simp] theorem alpha_zero : alpha 0 = 0 := by simpa using alpha_two_mul 0
@[simp] theorem alpha_inv_zero : alpha⁻¹ 0 = 0 := by simpa using alpha_inv_four_mul 0

/-- **Naturality of the associator** (`nat-lemma`):
$\alpha (f \star (g \star h)) = ((f \star g) \star h) \alpha$ for all
$f, g, h \in \mathcal{S}(\mathbb{N})$. -/
theorem alpha_nat (f g h : Equiv.Perm ℕ) :
    alpha * (f ⋆ (g ⋆ h)) = ((f ⋆ g) ⋆ h) * alpha := by
  ext n
  simp only [Equiv.Perm.mul_apply]
  rcases nat_even_or_odd n with ⟨k, rfl | rfl⟩
  · conv_lhs => rw [girardStar_two_mul, alpha_two_mul]
    conv_rhs =>
      rw [alpha_two_mul, show 4 * k = 2 * (2 * k) by omega,
        girardStar_two_mul, girardStar_two_mul]
    omega
  · rcases nat_even_or_odd k with ⟨m, rfl | rfl⟩
    · conv_lhs =>
        rw [show 2 * (2 * m) + 1 = 2 * (2 * m) + 1 by rfl, girardStar_two_mul_add_one,
          girardStar_two_mul, show 2 * (2 * g m) + 1 = 4 * g m + 1 by omega,
          alpha_four_mul_add_one]
      conv_rhs =>
        rw [show 2 * (2 * m) + 1 = 4 * m + 1 by omega, alpha_four_mul_add_one,
          show 4 * m + 2 = 2 * (2 * m + 1) by omega, girardStar_two_mul,
          girardStar_two_mul_add_one]
      omega
    · conv_lhs =>
        rw [girardStar_two_mul_add_one, girardStar_two_mul_add_one,
          show 2 * (2 * h m + 1) + 1 = 4 * h m + 3 by omega, alpha_four_mul_add_three]
      conv_rhs =>
        rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega, alpha_four_mul_add_three,
          girardStar_two_mul_add_one]

/-- Explicit 3-case formula for `alpha * (f ⋆ (g ⋆ h))` matching Lemma `nat-lemma`
(with the sign `+ 1` at `n % 4 = 3`). -/
theorem alpha_nat_apply (f g h : Equiv.Perm ℕ) (n : ℕ) :
    (alpha * (f ⋆ (g ⋆ h))) n =
      if n % 2 = 0 then 4 * f (n / 2)
      else if n % 4 = 1 then 4 * g (n / 4) + 2
      else 2 * h (n / 4) + 1 := by
  rw [Equiv.Perm.mul_apply]
  rcases nat_even_or_odd n with ⟨k, rfl | rfl⟩
  · rw [girardStar_two_mul, alpha_two_mul]
    split_ifs with h0
    · rw [show (2 * k) / 2 = k by omega]
    · omega
    · omega
  · rcases nat_even_or_odd k with ⟨m, rfl | rfl⟩
    · conv_lhs =>
        rw [girardStar_two_mul_add_one, girardStar_two_mul,
          show 2 * (2 * g m) + 1 = 4 * g m + 1 by omega, alpha_four_mul_add_one]
      rw [show 2 * (2 * m) + 1 = 4 * m + 1 by omega]
      split_ifs with h0 h1
      · omega
      · rw [show (4 * m + 1) / 4 = m by omega]
      · omega
    · conv_lhs =>
        rw [girardStar_two_mul_add_one, girardStar_two_mul_add_one,
          show 2 * (2 * h m + 1) + 1 = 4 * h m + 3 by omega, alpha_four_mul_add_three]
      rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega]
      split_ifs with h0 h1
      · omega
      · omega
      · rw [show (4 * m + 3) / 4 = m by omega]

/-- **MacLane's pentagon identity** for the associator $\alpha$:
$\alpha^2 = (\alpha \star 1)\,\alpha\,(1 \star \alpha)$. -/
theorem alpha_pentagon : alpha ^ 2 = (alpha ⋆ 1) * alpha * (1 ⋆ alpha) := by
  ext n
  simp only [pow_two, Equiv.Perm.mul_apply]
  rcases nat_even_or_odd n with ⟨k, rfl | rfl⟩
  · conv_lhs => rw [alpha_two_mul, show 4 * k = 2 * (2 * k) by omega, alpha_two_mul]
    conv_rhs =>
      rw [girardStar_two_mul, Equiv.Perm.one_apply, alpha_two_mul,
        show 4 * k = 2 * (2 * k) by omega, girardStar_two_mul, alpha_two_mul]
    omega
  · rcases nat_even_or_odd k with ⟨m, rfl | rfl⟩
    · rcases nat_even_or_odd m with ⟨j, rfl | rfl⟩
      · conv_lhs =>
          rw [show 2 * (2 * (2 * j)) + 1 = 4 * (2 * j) + 1 by omega,
            alpha_four_mul_add_one, show 4 * (2 * j) + 2 = 2 * (4 * j + 1) by omega,
            alpha_two_mul]
        conv_rhs =>
          rw [show 2 * (2 * (2 * j)) + 1 = 2 * (4 * j) + 1 by omega,
            girardStar_two_mul_add_one, show 4 * j = 2 * (2 * j) by omega, alpha_two_mul,
            show 2 * (4 * (2 * j)) + 1 = 4 * (4 * j) + 1 by omega, alpha_four_mul_add_one,
            show 4 * (4 * j) + 2 = 2 * (8 * j + 1) by omega, girardStar_two_mul,
            show 8 * j + 1 = 4 * (2 * j) + 1 by omega, alpha_four_mul_add_one]
        omega
      · conv_lhs =>
          rw [show 2 * (2 * (2 * j + 1)) + 1 = 4 * (2 * j + 1) + 1 by omega,
            alpha_four_mul_add_one, show 4 * (2 * j + 1) + 2 = 2 * (4 * j + 3) by omega,
            alpha_two_mul]
        conv_rhs =>
          rw [show 2 * (2 * (2 * j + 1)) + 1 = 2 * (4 * j + 2) + 1 by omega,
            girardStar_two_mul_add_one, show 4 * j + 2 = 2 * (2 * j + 1) by omega,
            alpha_two_mul, show 2 * (4 * (2 * j + 1)) + 1 = 4 * (4 * j + 2) + 1 by omega,
            alpha_four_mul_add_one, show 4 * (4 * j + 2) + 2 = 2 * (8 * j + 5) by omega,
            girardStar_two_mul, show 8 * j + 5 = 4 * (2 * j + 1) + 1 by omega,
            alpha_four_mul_add_one]
        omega
    · rcases nat_even_or_odd m with ⟨j, rfl | rfl⟩
      · conv_lhs =>
          rw [show 2 * (2 * (2 * j) + 1) + 1 = 4 * (2 * j) + 3 by omega,
            alpha_four_mul_add_three, show 2 * (2 * j) + 1 = 4 * j + 1 by omega,
            alpha_four_mul_add_one]
        conv_rhs =>
          rw [show 2 * (2 * (2 * j) + 1) + 1 = 2 * (4 * j + 1) + 1 by omega,
            girardStar_two_mul_add_one, alpha_four_mul_add_one,
            show 2 * (4 * j + 2) + 1 = 4 * (2 * j + 1) + 1 by omega,
            alpha_four_mul_add_one, show 4 * (2 * j + 1) + 2 = 2 * (4 * j + 3) by omega,
            girardStar_two_mul, alpha_four_mul_add_three]
        omega
      · conv_lhs =>
          rw [show 2 * (2 * (2 * j + 1) + 1) + 1 = 4 * (2 * j + 1) + 3 by omega,
            alpha_four_mul_add_three, show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega,
            alpha_four_mul_add_three]
        conv_rhs =>
          rw [show 2 * (2 * (2 * j + 1) + 1) + 1 = 2 * (4 * j + 3) + 1 by omega,
            girardStar_two_mul_add_one, alpha_four_mul_add_three,
            show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega, alpha_four_mul_add_three,
            girardStar_two_mul_add_one, Equiv.Perm.one_apply]

end Papers.arxiv_2202_04443

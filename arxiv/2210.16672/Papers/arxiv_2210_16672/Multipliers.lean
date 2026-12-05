module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, "Tight Heffter arrays from
   finite fields", arXiv:2210.16672, https://arxiv.org/abs/2210.16672. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16672.Characterization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Multipliers, Optimality, and Perfection of Rank-One Heffter Arrays

Formalizes Section 4 of Marco Buratti, *"Tight Heffter arrays from finite fields"*
(`arXiv:2210.16672`, `main.tex:337-436`):

- Odd part $k_o$ (`oddPart`, wrapping Mathlib's `ordCompl[2]`), characterized as the greatest odd
  divisor of $k$.
- **Proposition 4.1** (, `main.tex:342-409`): The multiplier group of a
  rank-one $H(m,n)$ with factors $X, Y$ is the product $S \cdot T = S \sqcup T$ of the
  $\mathbb{F}_q^*$-stabilizers $S, T$ of $X$ and $Y$ (with $S \cap T = \{1\}$), and its order
  divides and is at most $\mathrm{lcm}(m_o, n_o)$ (`proposition_4_1_multipliers`).
- **Definition 4.2** (`main.tex:413-416`): Optimal (`IsOptimalRankOneHeffterArray`) and perfect
  (`IsPerfectRankOneHeffterArray`) rank-one Heffter arrays, and the equivalence with multiplier
  group $C^2$ (`isPerfectRankOneHeffterArray_iff_eq_squares`).
- **Proposition 4.3** (, `main.tex:420-436`): Existence of a perfect rank-one
  $H(m,n)$ if and only if $(m,n)$ is an admissible pair with $m, n$ odd and coprime
  (`proposition_4_3_perfect_of_field`, `proposition_4_3_perfect`).
-/

public section

namespace Papers.arxiv_2210_16672

open Finset
open scoped Pointwise

section OddPart

/-- The *odd part* $k_o$ of a natural number $k$ (`main.tex:339-340`), defined canonically via
Mathlib's `ordCompl[2] k`. -/
def oddPart (k : ℕ) : ℕ :=
  ordCompl[2] k

/-- Definitional unfolding of `oddPart`. -/
lemma oddPart_def (k : ℕ) : oddPart k = ordCompl[2] k := by
  rfl

/-- `oddPart k` divides `k`. -/
lemma oddPart_dvd (k : ℕ) : oddPart k ∣ k :=
  Nat.ordCompl_dvd k 2

/-- For `k ≠ 0`, `oddPart k` is positive. -/
lemma oddPart_pos {k : ℕ} (hk : k ≠ 0) : 0 < oddPart k :=
  Nat.ordCompl_pos 2 hk

/-- For `k ≠ 0`, `oddPart k` is odd. -/
lemma odd_oddPart {k : ℕ} (hk : k ≠ 0) : Odd (oddPart k) := by
  rw [oddPart_def, Nat.odd_iff]
  have hndvd : ¬ 2 ∣ ordCompl[2] k := Nat.not_dvd_ordCompl Nat.prime_two hk
  omega

/-- `oddPart k` is the greatest odd divisor of `k`: for any odd `d`, `d ∣ oddPart k ↔ d ∣ k`. -/
theorem dvd_oddPart_iff {d k : ℕ} (hd : Odd d) : d ∣ oddPart k ↔ d ∣ k := by
  constructor
  · intro h
    exact dvd_trans h (oddPart_dvd k)
  · intro hdk
    have hnot2 : ¬ 2 ∣ d := by
      have := Nat.odd_iff.mp hd
      omega
    have hcop : Nat.Coprime d (2 ^ k.factorization 2) := by
      apply Nat.Coprime.pow_right
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm
    have hmul : k = ordCompl[2] k * 2 ^ k.factorization 2 := by
      rw [mul_comm]
      exact (Nat.ordProj_mul_ordCompl_eq_self k 2).symm
    rw [hmul] at hdk
    rw [oddPart_def]
    exact hcop.dvd_of_dvd_mul_right hdk

/-- For an odd natural number `k`, `oddPart k = k`. -/
lemma oddPart_eq_self_of_odd {k : ℕ} (hk : Odd k) : oddPart k = k := by
  rw [oddPart_def]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd k Nat.prime_two).mpr
    (Or.inr (by intro h; have := Nat.odd_iff.mp hk; omega))

/-- `oddPart (a * b) = oddPart a * oddPart b`. -/
lemma oddPart_mul (a b : ℕ) : oddPart (a * b) = oddPart a * oddPart b :=
  Nat.ordCompl_mul a b 2

/-- `oddPart (2 ^ a * b) = oddPart b`. -/
lemma oddPart_two_pow_mul (a b : ℕ) : oddPart (2 ^ a * b) = oddPart b := by
  rw [oddPart_def, oddPart_def]
  exact Nat.ordCompl_self_pow_mul b a Nat.prime_two

/-- `Nat.lcm (oddPart m) (oddPart n)` divides `m * n`. -/
lemma lcm_oddPart_dvd_mul (m n : ℕ) : Nat.lcm (oddPart m) (oddPart n) ∣ m * n :=
  dvd_trans (Nat.lcm_dvd_mul (oddPart m) (oddPart n)) (mul_dvd_mul (oddPart_dvd m) (oddPart_dvd n))

/-- For `m, n > 0`, `Nat.lcm (oddPart m) (oddPart n) = m * n` iff `m` and `n` are odd and coprime
(`main.tex:428-429`). -/
theorem lcm_oddPart_eq_mul_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.lcm (oddPart m) (oddPart n) = m * n ↔ Odd m ∧ Odd n ∧ Nat.Coprime m n := by
  constructor
  · intro heq
    have hmo_le : oddPart m ≤ m := Nat.ordCompl_le m 2
    have hno_le : oddPart n ≤ n := Nat.ordCompl_le n 2
    have hmo_eq : oddPart m = m := by
      by_contra hne
      have hlt : oddPart m < m := lt_of_le_of_ne hmo_le hne
      have hmul_le : Nat.lcm (oddPart m) (oddPart n) ≤ oddPart m * oddPart n :=
        Nat.le_of_dvd (Nat.mul_pos (oddPart_pos hm.ne') (oddPart_pos hn.ne'))
          (Nat.lcm_dvd_mul _ _)
      have : oddPart m * oddPart n < m * n := by nlinarith [oddPart_pos hn.ne']
      omega
    have hno_eq : oddPart n = n := by
      by_contra hne
      have hlt : oddPart n < n := lt_of_le_of_ne hno_le hne
      have hmul_le : Nat.lcm (oddPart m) (oddPart n) ≤ oddPart m * oddPart n :=
        Nat.le_of_dvd (Nat.mul_pos (oddPart_pos hm.ne') (oddPart_pos hn.ne'))
          (Nat.lcm_dvd_mul _ _)
      have : oddPart m * oddPart n < m * n := by nlinarith [oddPart_pos hm.ne']
      omega
    have hm_odd : Odd m := hmo_eq ▸ odd_oddPart hm.ne'
    have hn_odd : Odd n := hno_eq ▸ odd_oddPart hn.ne'
    have hcop : Nat.Coprime m n := by
      rw [hmo_eq, hno_eq] at heq
      have hg := Nat.gcd_mul_lcm m n
      rw [heq] at hg
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hm hn) (by linarith)
    exact ⟨hm_odd, hn_odd, hcop⟩
  · rintro ⟨hm_odd, hn_odd, hcop⟩
    rw [oddPart_eq_self_of_odd hm_odd, oddPart_eq_self_of_odd hn_odd, hcop.lcm_eq_mul]

end OddPart

section MultipliersAndPerfect

/-- Helper: if `Fq` has odd order `2 * k + 1` and `H : Subgroup Fqˣ` does not contain `-1`, then
`Nat.card H` is odd (`main.tex:402-403`). -/
private lemma odd_natCard_of_neg_one_notMem {Fq : Type*} [Field Fq] [Fintype Fq] {k : ℕ}
    (hq : Fintype.card Fq = 2 * k + 1) {H : Subgroup Fqˣ} (hneg : (-1 : Fqˣ) ∉ H) :
    Odd (Nat.card H) := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  rcases hnot with ⟨t, ht⟩
  have h2dvd : 2 ∣ Nat.card H := ⟨t, by omega⟩
  have hle : cyclotomicSubgroup Fq k ≤ H := by
    rw [subgroup_le_iff_natCard_dvd, natCard_cyclotomicSubgroup hq]
    exact h2dvd
  have hneg_mem : (-1 : Fqˣ) ∈ cyclotomicSubgroup Fq k := by
    rw [mem_cyclotomicSubgroup_iff_pow_eq_one hq]
    simp
  exact hneg (hle hneg_mem)

/-- In a rank-one Heffter array `A` with factors `X` and `Y`, the stabilizers of `X` and `Y`
intersect trivially (`main.tex:398-400`). -/
theorem stabilizer_inf_eq_bot_of_factors {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {A : Matrix (Fin m) (Fin n) Fq} (hA : IsRankOneHeffterArray A)
    {X Y : Finset Fqˣ} (hXY : IsFactorsOf A X Y) :
    MulAction.stabilizer Fqˣ (X : Set Fqˣ) ⊓ MulAction.stabilizer Fqˣ (Y : Set Fqˣ) = ⊥ := by
  have hAtight : IsTightHeffterArray A := (isRankOneHeffterArray_iff.mp hA).1
  have ⟨hm2, hn2, _⟩ := isAdmissiblePair_iff.mp hAtight.isAdmissiblePair
  rcases isFactorsOf_iff.mp hXY with ⟨x, y, hxy⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  ext u
  simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨huX, huY⟩
    have hx_mem : u * (x i₀ : Fqˣ) ∈ X := by
      have h1 : u * (x i₀ : Fqˣ) ∈ u • (X : Set Fqˣ) := ⟨(x i₀ : Fqˣ), (x i₀).2, rfl⟩
      rwa [huX, Finset.mem_coe] at h1
    have hy_mem : u * (y j₀ : Fqˣ) ∈ Y := by
      have h1 : u * (y j₀ : Fqˣ) ∈ u • (Y : Set Fqˣ) := ⟨(y j₀ : Fqˣ), (y j₀).2, rfl⟩
      rwa [huY, Finset.mem_coe] at h1
    let i := x.symm ⟨u * (x i₀ : Fqˣ), hx_mem⟩
    let j := y.symm ⟨u * (y j₀ : Fqˣ), hy_mem⟩
    have hi : (x i : Fqˣ) = u * (x i₀ : Fqˣ) := congr_arg Subtype.val (x.apply_symm_apply _)
    have hj : (y j : Fqˣ) = u * (y j₀ : Fqˣ) := congr_arg Subtype.val (y.apply_symm_apply _)
    have hAeq : A i j₀ = A i₀ j := by
      rw [hxy i j₀, hxy i₀ j, hi, hj, Units.val_mul, Units.val_mul]
      ring
    have hi_eq : i = i₀ := (hAtight.entry_inj hAeq).1
    rw [hi_eq] at hi
    exact mul_right_cancel (hi.symm.trans (one_mul _).symm)
  · rintro rfl
    exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩

/-- **Proposition 4.1** (, `main.tex:342-409`): Let $A$ be a rank-one
$H(m,n)$ over $\mathbb{F}_q$ with factors $X$ and $Y$. Then:
1. The multiplier group of $A$ is the product $S \cdot T = S \sqcup T$ of the
   $\mathbb{F}_q^*$-stabilizers $S, T$ of $X$ and $Y$.
2. Its order divides and is at most $\mathrm{lcm}(m_o, n_o)$. -/
theorem proposition_4_1_multipliers {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {A : Matrix (Fin m) (Fin n) Fq} (hA : IsRankOneHeffterArray A)
    {X Y : Finset Fqˣ} (hXY : IsFactorsOf A X Y) :
    let S := MulAction.stabilizer Fqˣ (X : Set Fqˣ)
    let T := MulAction.stabilizer Fqˣ (Y : Set Fqˣ)
    multiplierSubgroup A = S ⊔ T ∧
      ((multiplierSubgroup A : Set Fqˣ) = (S : Set Fqˣ) * (T : Set Fqˣ)) ∧
      Nat.card (multiplierSubgroup A) ∣ Nat.lcm (oddPart m) (oddPart n) ∧
      Nat.card (multiplierSubgroup A) ≤ Nat.lcm (oddPart m) (oddPart n) := by
  intro S T
  have hAtight : IsTightHeffterArray A := (isRankOneHeffterArray_iff.mp hA).1
  have ⟨hm2, hn2, _⟩ := isAdmissiblePair_iff.mp hAtight.isAdmissiblePair
  have hcardXY := IsFactorsOf.card_eq hXY
  rcases isFactorsOf_iff.mp hXY with ⟨x, y, hxy⟩
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hS_le : S ≤ multiplierSubgroup A := by
    intro s hs
    have hstab : s • (X : Set Fqˣ) = (X : Set Fqˣ) := hs
    have hmem : ∀ i : Fin m, s * (x i : Fqˣ) ∈ X := by
      intro i
      have h1 : s * (x i : Fqˣ) ∈ s • (X : Set Fqˣ) := ⟨(x i : Fqˣ), (x i).2, rfl⟩
      rwa [hstab, Finset.mem_coe] at h1
    let f : Fin m → Fin m := fun i ↦ x.symm ⟨s * (x i : Fqˣ), hmem i⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 : (⟨s * (x i₁ : Fqˣ), hmem i₁⟩ : X) = ⟨s * (x i₂ : Fqˣ), hmem i₂⟩ :=
        x.symm.injective heq
      exact x.injective (Subtype.ext (mul_left_cancel (congr_arg Subtype.val h1)))
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    rw [mem_multiplierSubgroup_iff, isMultiplier_iff, isRowColPermOrTransposeOf_iff,
      isRowColPermOf_iff]
    refine Or.inl ⟨σ, Equiv.refl _, fun i j ↦ ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Equiv.refl_apply, hxy]
    have hσ : (x (σ i) : Fqˣ) = s * (x i : Fqˣ) := by
      change (x (x.symm ⟨s * (x i : Fqˣ), hmem i⟩) : Fqˣ) = s * (x i : Fqˣ)
      simp
    rw [hσ, Units.val_mul, mul_assoc]
  have hT_le : T ≤ multiplierSubgroup A := by
    intro t ht
    have hstab : t • (Y : Set Fqˣ) = (Y : Set Fqˣ) := ht
    have hmem : ∀ j : Fin n, t * (y j : Fqˣ) ∈ Y := by
      intro j
      have h1 : t * (y j : Fqˣ) ∈ t • (Y : Set Fqˣ) := ⟨(y j : Fqˣ), (y j).2, rfl⟩
      rwa [hstab, Finset.mem_coe] at h1
    let g : Fin n → Fin n := fun j ↦ y.symm ⟨t * (y j : Fqˣ), hmem j⟩
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ heq
      have h1 : (⟨t * (y j₁ : Fqˣ), hmem j₁⟩ : Y) = ⟨t * (y j₂ : Fqˣ), hmem j₂⟩ :=
        y.symm.injective heq
      exact y.injective (Subtype.ext (mul_left_cancel (congr_arg Subtype.val h1)))
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    rw [mem_multiplierSubgroup_iff, isMultiplier_iff, isRowColPermOrTransposeOf_iff,
      isRowColPermOf_iff]
    refine Or.inl ⟨Equiv.refl _, τ, fun i j ↦ ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Equiv.refl_apply, hxy]
    have hτ : (y (τ j) : Fqˣ) = t * (y j : Fqˣ) := by
      change (y (y.symm ⟨t * (y j : Fqˣ), hmem j⟩) : Fqˣ) = t * (y j : Fqˣ)
      simp
    rw [hτ, Units.val_mul]
    ring
  have hM_le : multiplierSubgroup A ≤ S ⊔ T := by
    intro u hu
    rw [mem_multiplierSubgroup_iff, isMultiplier_iff, isRowColPermOrTransposeOf_iff,
      isRowColPermOf_iff] at hu
    let i₀ : Fin m := ⟨0, hm⟩
    let j₀ : Fin n := ⟨0, hn⟩
    rcases hu with ⟨σ, τ, hστ⟩ | ⟨hmn, σ, τ, hστ⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, hxy] at hστ
      have h00 : u * (x i₀ : Fqˣ) * (y j₀ : Fqˣ) = (x (σ i₀) : Fqˣ) * (y (τ j₀) : Fqˣ) := by
        apply Units.ext
        simpa [mul_assoc] using hστ i₀ j₀
      let α : Fqˣ := (x (σ i₀) : Fqˣ) * (x i₀ : Fqˣ)⁻¹
      let β : Fqˣ := (y (τ j₀) : Fqˣ) * (y j₀ : Fqˣ)⁻¹
      have hu_eq : u = α * β := by
        have h1 : u * ((x i₀ : Fqˣ) * (y j₀ : Fqˣ)) =
            (α * β) * ((x i₀ : Fqˣ) * (y j₀ : Fqˣ)) := by
          rw [← mul_assoc, h00]
          change (x (σ i₀) : Fqˣ) * (y (τ j₀) : Fqˣ) =
            ((x (σ i₀) : Fqˣ) * (x i₀ : Fqˣ)⁻¹) * ((y (τ j₀) : Fqˣ) * (y j₀ : Fqˣ)⁻¹) *
              ((x i₀ : Fqˣ) * (y j₀ : Fqˣ))
          rw [mul_mul_mul_comm ((x (σ i₀) : Fqˣ) * (x i₀ : Fqˣ)⁻¹),
            inv_mul_cancel_right, inv_mul_cancel_right]
        exact mul_right_cancel h1
      have hcol_rel : ∀ i : Fin m, α * (x i : Fqˣ) = (x (σ i) : Fqˣ) := by
        intro i
        have hcol : u * (x i : Fqˣ) * (y j₀ : Fqˣ) = (x (σ i) : Fqˣ) * (y (τ j₀) : Fqˣ) := by
          apply Units.ext
          simpa [mul_assoc] using hστ i j₀
        have hβ : β * (y j₀ : Fqˣ) = (y (τ j₀) : Fqˣ) := inv_mul_cancel_right _ _
        apply mul_right_cancel (b := (y (τ j₀) : Fqˣ))
        rw [← hcol, hu_eq, ← hβ]
        apply Units.ext
        simp only [Units.val_mul]
        ring
      have hrow_rel : ∀ j : Fin n, β * (y j : Fqˣ) = (y (τ j) : Fqˣ) := by
        intro j
        have hrow : u * (x i₀ : Fqˣ) * (y j : Fqˣ) = (x (σ i₀) : Fqˣ) * (y (τ j) : Fqˣ) := by
          apply Units.ext
          simpa [mul_assoc] using hστ i₀ j
        have hα : α * (x i₀ : Fqˣ) = (x (σ i₀) : Fqˣ) := inv_mul_cancel_right _ _
        apply mul_left_cancel (a := (x (σ i₀) : Fqˣ))
        rw [← hrow, hu_eq, ← hα]
        rw [mul_right_comm α β, ← mul_assoc, mul_assoc (α * (x i₀ : Fqˣ))]
      have hα_in_S : α ∈ S := by
        change α • (X : Set Fqˣ) = (X : Set Fqˣ)
        ext w
        simp only [Set.mem_smul_set, Finset.mem_coe, smul_eq_mul]
        constructor
        · rintro ⟨a, ha, rfl⟩
          let i := x.symm ⟨a, ha⟩
          have hi : (x i : Fqˣ) = a := congr_arg Subtype.val (x.apply_symm_apply ⟨a, ha⟩)
          rw [← hi, hcol_rel i]
          exact (x (σ i)).2
        · intro hw
          let i := σ.symm (x.symm ⟨w, hw⟩)
          refine ⟨(x i : Fqˣ), (x i).2, ?_⟩
          rw [hcol_rel i]
          simp [i]
      have hβ_in_T : β ∈ T := by
        change β • (Y : Set Fqˣ) = (Y : Set Fqˣ)
        ext w
        simp only [Set.mem_smul_set, Finset.mem_coe, smul_eq_mul]
        constructor
        · rintro ⟨b, hb, rfl⟩
          let j := y.symm ⟨b, hb⟩
          have hj : (y j : Fqˣ) = b := congr_arg Subtype.val (y.apply_symm_apply ⟨b, hb⟩)
          rw [← hj, hrow_rel j]
          exact (y (τ j)).2
        · intro hw
          let j := τ.symm (y.symm ⟨w, hw⟩)
          refine ⟨(y j : Fqˣ), (y j).2, ?_⟩
          rw [hrow_rel j]
          simp [j]
      rw [hu_eq]
      exact (S ⊔ T).mul_mem (le_sup_left (a := S) (b := T) hα_in_S)
        (le_sup_right (a := S) (b := T) hβ_in_T)
    · subst hmn
      simp only [Matrix.smul_apply, smul_eq_mul, Fin.cast_refl, id_eq, hxy] at hστ
      have h00 : u * (x i₀ : Fqˣ) * (y j₀ : Fqˣ) = (x (σ j₀) : Fqˣ) * (y (τ i₀) : Fqˣ) := by
        apply Units.ext
        simpa [mul_assoc] using hστ i₀ j₀
      let α : Fqˣ := (x (σ j₀) : Fqˣ) * (y j₀ : Fqˣ)⁻¹
      let β : Fqˣ := (y (τ i₀) : Fqˣ) * (x i₀ : Fqˣ)⁻¹
      have hu_eq : u = α * β := by
        have h1 : u * ((y j₀ : Fqˣ) * (x i₀ : Fqˣ)) =
            (α * β) * ((y j₀ : Fqˣ) * (x i₀ : Fqˣ)) := by
          rw [mul_comm (y j₀ : Fqˣ) (x i₀ : Fqˣ), ← mul_assoc, h00]
          change (x (σ j₀) : Fqˣ) * (y (τ i₀) : Fqˣ) =
            ((x (σ j₀) : Fqˣ) * (y j₀ : Fqˣ)⁻¹) * ((y (τ i₀) : Fqˣ) * (x i₀ : Fqˣ)⁻¹) *
              ((x i₀ : Fqˣ) * (y j₀ : Fqˣ))
          rw [mul_comm (x i₀ : Fqˣ) (y j₀ : Fqˣ),
            mul_mul_mul_comm ((x (σ j₀) : Fqˣ) * (y j₀ : Fqˣ)⁻¹),
            inv_mul_cancel_right, inv_mul_cancel_right]
        exact mul_right_cancel h1
      have hrow_rel : ∀ j : Fin m, α * (y j : Fqˣ) = (x (σ j) : Fqˣ) := by
        intro j
        have hrow : u * (x i₀ : Fqˣ) * (y j : Fqˣ) = (x (σ j) : Fqˣ) * (y (τ i₀) : Fqˣ) := by
          apply Units.ext
          simpa [mul_assoc] using hστ i₀ j
        have hβ : β * (x i₀ : Fqˣ) = (y (τ i₀) : Fqˣ) := inv_mul_cancel_right _ _
        apply mul_right_cancel (b := (y (τ i₀) : Fqˣ))
        rw [← hrow, hu_eq, ← hβ, mul_assoc α β, mul_right_comm α (y j : Fqˣ)]
      have hcol_rel : ∀ i : Fin m, β * (x i : Fqˣ) = (y (τ i) : Fqˣ) := by
        intro i
        have hcol : u * (x i : Fqˣ) * (y j₀ : Fqˣ) = (x (σ j₀) : Fqˣ) * (y (τ i) : Fqˣ) := by
          apply Units.ext
          simpa [mul_assoc] using hστ i j₀
        have hα : α * (y j₀ : Fqˣ) = (x (σ j₀) : Fqˣ) := inv_mul_cancel_right _ _
        apply mul_left_cancel (a := (x (σ j₀) : Fqˣ))
        rw [← hcol, hu_eq, ← hα]
        rw [mul_assoc α, mul_left_comm (y j₀ : Fqˣ), ← mul_assoc α β,
          mul_comm (y j₀ : Fqˣ), ← mul_assoc]
      have hαY : α • (Y : Set Fqˣ) = (X : Set Fqˣ) := by
        ext w
        simp only [Set.mem_smul_set, Finset.mem_coe, smul_eq_mul]
        constructor
        · rintro ⟨b, hb, rfl⟩
          let j := y.symm ⟨b, hb⟩
          have hj : (y j : Fqˣ) = b := congr_arg Subtype.val (y.apply_symm_apply ⟨b, hb⟩)
          rw [← hj, hrow_rel j]
          exact (x (σ j)).2
        · intro hw
          let j := σ.symm (x.symm ⟨w, hw⟩)
          refine ⟨(y j : Fqˣ), (y j).2, ?_⟩
          rw [hrow_rel j]
          simp [j]
      have hβX : β • (X : Set Fqˣ) = (Y : Set Fqˣ) := by
        ext w
        simp only [Set.mem_smul_set, Finset.mem_coe, smul_eq_mul]
        constructor
        · rintro ⟨a, ha, rfl⟩
          let i := x.symm ⟨a, ha⟩
          have hi : (x i : Fqˣ) = a := congr_arg Subtype.val (x.apply_symm_apply ⟨a, ha⟩)
          rw [← hi, hcol_rel i]
          exact (y (τ i)).2
        · intro hw
          let i := τ.symm (y.symm ⟨w, hw⟩)
          refine ⟨(x i : Fqˣ), (x i).2, ?_⟩
          rw [hcol_rel i]
          simp [i]
      have hu_in_S : u ∈ S := by
        change u • (X : Set Fqˣ) = (X : Set Fqˣ)
        rw [hu_eq, mul_smul, hβX, hαY]
      exact le_sup_left (a := S) (b := T) hu_in_S
  have hM_eq : multiplierSubgroup A = S ⊔ T := le_antisymm hM_le (sup_le hS_le hT_le)
  have hset : (multiplierSubgroup A : Set Fqˣ) = (S : Set Fqˣ) * (T : Set Fqˣ) := by
    rw [hM_eq, (lemma_2_1_iii S T).1]
  have hneg : (-1 : Fqˣ) ∉ multiplierSubgroup A :=
    neg_one_notMem_multiplierSubgroup hAtight hm hn
  have hq' : Fintype.card Fq = 2 * (m * n) + 1 := by rw [hAtight.card_group]; ring
  have hS_odd : Odd (Nat.card S) :=
    odd_natCard_of_neg_one_notMem hq' (fun h ↦ hneg (hS_le h))
  have hT_odd : Odd (Nat.card T) :=
    odd_natCard_of_neg_one_notMem hq' (fun h ↦ hneg (hT_le h))
  have hS_dvd : Nat.card S ∣ oddPart m := by
    rw [dvd_oddPart_iff hS_odd, ← hcardXY.1]
    exact natCard_stabilizer_dvd_card X
  have hT_dvd : Nat.card T ∣ oddPart n := by
    rw [dvd_oddPart_iff hT_odd, ← hcardXY.2]
    exact natCard_stabilizer_dvd_card Y
  have hM_dvd : Nat.card (multiplierSubgroup A) ∣ Nat.lcm (oddPart m) (oddPart n) := by
    rw [hM_eq, (lemma_2_1_iii S T).2]
    exact Nat.lcm_dvd (dvd_trans hS_dvd (Nat.dvd_lcm_left _ _))
      (dvd_trans hT_dvd (Nat.dvd_lcm_right _ _))
  have hlcm_pos : 0 < Nat.lcm (oddPart m) (oddPart n) :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (oddPart_pos hm.ne').ne' (oddPart_pos hn.ne').ne')
  exact ⟨hM_eq, hset, hM_dvd, Nat.le_of_dvd hlcm_pos hM_dvd⟩

/-- **Definition 4.2, part 1** (`main.tex:413-415`): A rank-one $H(m,n)$ over $\mathbb{F}_q$ is
*optimal* if the order of its multiplier group equals $\mathrm{lcm}(m_o, n_o)$. -/
def IsOptimalRankOneHeffterArray {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (A : Matrix (Fin m) (Fin n) Fq) : Prop :=
  IsRankOneHeffterArray A ∧
    Nat.card (multiplierSubgroup A) = Nat.lcm (oddPart m) (oddPart n)

/-- Definitional unfolding of `IsOptimalRankOneHeffterArray`. -/
lemma isOptimalRankOneHeffterArray_def {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (A : Matrix (Fin m) (Fin n) Fq) :
    IsOptimalRankOneHeffterArray A ↔
      IsRankOneHeffterArray A ∧
        Nat.card (multiplierSubgroup A) = Nat.lcm (oddPart m) (oddPart n) :=
  Iff.rfl

/-- Simp characterization of `IsOptimalRankOneHeffterArray`. -/
@[simp]
lemma isOptimalRankOneHeffterArray_iff {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {A : Matrix (Fin m) (Fin n) Fq} :
    IsOptimalRankOneHeffterArray A ↔
      IsRankOneHeffterArray A ∧
        Nat.card (multiplierSubgroup A) = Nat.lcm (oddPart m) (oddPart n) :=
  Iff.rfl

/-- **Definition 4.2, part 2** (`main.tex:415-416`): A rank-one $H(m,n)$ over $\mathbb{F}_q$ is
*perfect* if its multiplier group has order $mn$. -/
def IsPerfectRankOneHeffterArray {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (A : Matrix (Fin m) (Fin n) Fq) : Prop :=
  IsRankOneHeffterArray A ∧ Nat.card (multiplierSubgroup A) = m * n

/-- Definitional unfolding of `IsPerfectRankOneHeffterArray`. -/
lemma isPerfectRankOneHeffterArray_def {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (A : Matrix (Fin m) (Fin n) Fq) :
    IsPerfectRankOneHeffterArray A ↔
      IsRankOneHeffterArray A ∧ Nat.card (multiplierSubgroup A) = m * n :=
  Iff.rfl

/-- Simp characterization of `IsPerfectRankOneHeffterArray`. -/
@[simp]
lemma isPerfectRankOneHeffterArray_iff {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {A : Matrix (Fin m) (Fin n) Fq} :
    IsPerfectRankOneHeffterArray A ↔
      IsRankOneHeffterArray A ∧ Nat.card (multiplierSubgroup A) = m * n :=
  Iff.rfl

/-- A rank-one $H(m,n)$ over $\mathbb{F}_{2mn+1}$ is perfect if and only if its multiplier group
equals $C^2$, the group of nonzero squares of $\mathbb{F}_{2mn+1}$ (`main.tex:415-416`). -/
theorem isPerfectRankOneHeffterArray_iff_eq_squares {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {A : Matrix (Fin m) (Fin n) Fq} :
    IsPerfectRankOneHeffterArray A ↔
      IsRankOneHeffterArray A ∧ multiplierSubgroup A = cyclotomicSubgroup Fq 2 := by
  constructor
  · rintro ⟨hA, hcard⟩
    have hq' : Fintype.card Fq = (m * n) * 2 + 1 := by
      rw [(isRankOneHeffterArray_iff.mp hA).1.card_group]; ring
    exact ⟨hA, subgroup_eq_cyclotomicSubgroup_of_natCard hq' hcard⟩
  · rintro ⟨hA, hsq⟩
    have hq' : Fintype.card Fq = (m * n) * 2 + 1 := by
      rw [(isRankOneHeffterArray_iff.mp hA).1.card_group]; ring
    exact ⟨hA, by rw [hsq, natCard_cyclotomicSubgroup hq']⟩

/-- The explicit array `perfectHeffterMatrix r m n` from Corollary 3.2 is a perfect rank-one
$H(m,n)$ (`main.tex:319-320, 431-435`). -/
theorem perfectHeffterMatrix_isPerfect {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hadm : IsAdmissiblePair m n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hq : Fintype.card Fq = 2 * m * n + 1)
    {r : Fqˣ} (hr : Subgroup.zpowers r = ⊤) :
    IsPerfectRankOneHeffterArray (perfectHeffterMatrix r m n) := by
  have ⟨hA, hfac⟩ := corollary_3_2_factors hadm hm_odd hn_odd hcop hq hr
  have hmult := proposition_4_1_multipliers hA hfac
  have hqm : Fintype.card Fq = m * (2 * n) + 1 := by rw [hq]; ring
  have hqn : Fintype.card Fq = n * (2 * m) + 1 := by rw [hq]; ring
  have hS_dvd : m ∣ Nat.card (MulAction.stabilizer Fqˣ
      (cyclotomicClassUnits r (2 * n) 0 : Set Fqˣ)) :=
    (proposition_2_2_stabilizer hqm _).mpr (isUnionOfCosets_cyclotomicClassUnits r (2 * n) 0)
  have hT_dvd : n ∣ Nat.card (MulAction.stabilizer Fqˣ
      (cyclotomicClassUnits r (2 * m) 0 : Set Fqˣ)) :=
    (proposition_2_2_stabilizer hqn _).mpr (isUnionOfCosets_cyclotomicClassUnits r (2 * m) 0)
  have hM_ge : m * n ≤ Nat.card (multiplierSubgroup (perfectHeffterMatrix r m n)) := by
    rw [hmult.1, (lemma_2_1_iii _ _).2]
    have hdvd : m * n ∣ Nat.lcm
        (Nat.card (MulAction.stabilizer Fqˣ (cyclotomicClassUnits r (2 * n) 0 : Set Fqˣ)))
        (Nat.card (MulAction.stabilizer Fqˣ (cyclotomicClassUnits r (2 * m) 0 : Set Fqˣ))) := by
      rw [← hcop.lcm_eq_mul]
      exact Nat.lcm_dvd (dvd_trans hS_dvd (Nat.dvd_lcm_left _ _))
        (dvd_trans hT_dvd (Nat.dvd_lcm_right _ _))
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'))
      hdvd
  have hM_le : Nat.card (multiplierSubgroup (perfectHeffterMatrix r m n)) ≤ m * n := by
    have h := hmult.2.2.2
    rwa [oddPart_eq_self_of_odd hm_odd, oddPart_eq_self_of_odd hn_odd, hcop.lcm_eq_mul] at h
  exact ⟨hA, le_antisymm hM_le hM_ge⟩

/-- **Proposition 4.3** (, `main.tex:420-436`), fixed-field form: over a finite
field $\mathbb{F}_q$ of order $2mn + 1$, there exists a perfect rank-one $H(m,n)$ if and only if
$(m,n)$ is an admissible pair with $m, n$ odd and coprime. -/
theorem proposition_4_3_perfect_of_field {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hq : Fintype.card Fq = 2 * m * n + 1) :
    (∃ A : Matrix (Fin m) (Fin n) Fq, IsPerfectRankOneHeffterArray A) ↔
      IsAdmissiblePair m n ∧ Odd m ∧ Odd n ∧ Nat.Coprime m n := by
  constructor
  · rintro ⟨A, hA, hcard⟩
    have hadm : IsAdmissiblePair m n := (isRankOneHeffterArray_iff.mp hA).1.isAdmissiblePair
    have ⟨hm2, hn2, _⟩ := isAdmissiblePair_iff.mp hadm
    rcases factorization_of_rankOneHeffterArray hA with ⟨_, X, Y, _, _, _, _, _, _, _, hfac⟩
    have hle := (proposition_4_1_multipliers hA hfac).2.2.2
    rw [hcard] at hle
    have hmn_pos : 0 < m * n := Nat.mul_pos (by omega) (by omega)
    have hdvd_le : Nat.lcm (oddPart m) (oddPart n) ≤ m * n :=
      Nat.le_of_dvd hmn_pos (lcm_oddPart_dvd_mul m n)
    have heq : Nat.lcm (oddPart m) (oddPart n) = m * n := le_antisymm hdvd_le hle
    have ⟨hm_odd, hn_odd, hcop⟩ :=
      (lcm_oddPart_eq_mul_iff (by omega) (by omega)).mp heq
    exact ⟨hadm, hm_odd, hn_odd, hcop⟩
  · rintro ⟨hadm, hm_odd, hn_odd, hcop⟩
    obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fqˣ)
    exact ⟨perfectHeffterMatrix r m n,
      perfectHeffterMatrix_isPerfect hadm hm_odd hn_odd hcop hq hr⟩

/-- Existence of a finite field of any prime-power order `q`, realized via `GaloisField`. -/
theorem exists_finiteField_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (p k : ℕ) (_ : Fact p.Prime) (_ : Fintype (GaloisField p k)),
      Fintype.card (GaloisField p k) = q := by
  rcases hq with ⟨p, k, hp, hk, rfl⟩
  let _ : Fact p.Prime := ⟨hp.nat_prime⟩
  have hncard : Nat.card (GaloisField p k) = p ^ k := GaloisField.card p k hk.ne'
  have hfin : Finite (GaloisField p k) :=
    (Nat.card_pos_iff.mp (by rw [hncard]; exact pow_pos hp.nat_prime.pos k)).2
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  exact ⟨p, k, inferInstance, inferInstance, by rw [← Nat.card_eq_fintype_card, hncard]⟩

/-- **Proposition 4.3** (, `main.tex:420-436`), existential-field form: there
exists a perfect rank-one $H(m,n)$ (over some finite field $\mathbb{F}_{2mn+1}$) if and only if
$(m,n)$ is an admissible pair with $m, n$ odd and coprime. -/
theorem proposition_4_3_perfect {m n : ℕ} :
    (∃ (Fq : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq)
        (A : Matrix (Fin m) (Fin n) Fq), IsPerfectRankOneHeffterArray A) ↔
      IsAdmissiblePair m n ∧ Odd m ∧ Odd n ∧ Nat.Coprime m n := by
  constructor
  · rintro ⟨Fq, _, _, _, A, hA⟩
    exact (proposition_4_3_perfect_of_field
      (isRankOneHeffterArray_iff.mp hA.1).1.card_group).mp ⟨A, hA⟩
  · rintro ⟨hadm, hm_odd, hn_odd, hcop⟩
    classical
    rcases exists_finiteField_of_isPrimePow (isAdmissiblePair_iff.mp hadm).2.2 with
      ⟨p, k, hp, hft, hcard⟩
    let _ : Fact p.Prime := hp
    let _ : Fintype (GaloisField p k) := hft
    rcases (proposition_4_3_perfect_of_field (Fq := GaloisField p k) hcard).mpr
      ⟨hadm, hm_odd, hn_odd, hcop⟩ with ⟨A, hA⟩
    exact ⟨GaloisField p k, inferInstance, inferInstance, inferInstance, A, hA⟩

end MultipliersAndPerfect

end Papers.arxiv_2210_16672

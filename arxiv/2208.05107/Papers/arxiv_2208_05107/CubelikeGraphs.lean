module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_05107.CubelikeFourier
public import Papers.arxiv_2208_05107.PlateauedFunctions

/-!
# Split Cubelike Graphs and Proper Fractional Revival (Theorem 4.1)

Formalizes Theorem 4.1 (`\label{thm-4.1}`, `main.tex:881-928`) from Section 4 (`\label{S4}`)
of Xiwang Cao and Gaojun Luo, *"Fractional revival on abelian Cayley graphs"*,
`arXiv:2208.05107v1`, with shared split-set/phase helpers and a connected non-vacuity witness on
`ZMod 2 × (Fin 6 → ZMod 2)`, proved under standard Lean axioms.

## Main declarations & source correspondence

- **Split-set carrier & shared helpers** (`main.tex:885-928`): `cubelikeSplitSet`,
  `cubelikeSplitSet_def`, `mem_cubelikeSplitSet_iff`, `instDecidableMemCubelikeSplitSet`,
  `cubelikeSplitSet_self`, `isIntegral_addCayley_of_two_nsmul`,
  `addOrderOf_one_zero_prod_vec`, `ofReal_addCayleyAdjEig_cubelikeSplitSet`,
  `cayleyDeg_cubelikeSplitSet`, `exp_I_mul_two_pi_div_pow_of_modEq`,
  `exp_I_mul_pi_div_pow_of_modEq`, `hasProperFractionalRevivalAt_of_two_nsmul_charSet_exp`,
  `exp_I_theta_halves_ne_zero`.
- **Theorem 4.1** (`\label{thm-4.1}`, `main.tex:885-928`):
  `spectralGcd_cubelikeSplitSet_dvd_two_pow`, `thm41_hasProperFractionalRevivalAt_pow`,
  `thm41_hasProperFractionalRevivalAt_of_dvd`, `thm41_hasProperFractionalRevivalAt`,
  `thm41_hasProperFractionalRevivalAt_of_zero_mem`, `thm41_hasProperFractionalRevival`,
  `thm41_hasProperFractionalRevivalAt_field`, `thm41_hasProperFractionalRevival_field`.
- **Connected witness**: `quadBent6`, `quadBent6_def`, `quadBent6_apply`, `thm41WitnessS0`,
  `thm41WitnessS0_def`, `mem_thm41WitnessS0_iff`, `thm41_connected_witness`.
-/

public section

namespace Papers.arxiv_2208_05107

/-! ### 1. Elementary Sign and 2-Group Helpers -/

section LocalZMod2Helpers

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := by revert x; decide
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma neg_one_pow_zmod2_add_int (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by revert a b; decide
private lemma neg_one_pow_zmod2_eq_one_sub_two_ite (a : ZMod 2) :
    (-1 : ℤ) ^ a.val = 1 - 2 * (if a = 1 then 1 else 0) := by revert a; decide
private lemma neg_one_pow_zmod2_add_complex (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  exact_mod_cast neg_one_pow_zmod2_add_int a b
private lemma sum_zmod2_pair_quad (a b : ZMod 2) :
    (∑ x : ZMod 2, ∑ y : ZMod 2, (-1 : ℤ) ^ (x * y + (a * x + b * y)).val) =
      2 * (-1 : ℤ) ^ (a * b).val := by revert a b; decide
private lemma prod_zmod2_vec_two_nsmul {m : ℕ} (g : ZMod 2 × (Fin m → ZMod 2)) : 2 • g = 0 :=
  Prod.ext (by rw [Prod.smul_fst, two_nsmul, zmod2_add_self]; rfl)
    (funext fun i ↦ by rw [Prod.smul_snd, Pi.smul_apply, two_nsmul, zmod2_add_self]; rfl)
private lemma prod_zmod2_vec_neg {m : ℕ} (g : ZMod 2 × (Fin m → ZMod 2)) : -g = g :=
  Prod.ext (zmod2_neg_eq_self g.1) (funext fun i ↦ zmod2_neg_eq_self (g.2 i))

end LocalZMod2Helpers

/-! ### 2. Split Cubelike Connection Sets and Proper Fractional Revival (`\label{thm-4.1}`) -/

section CubelikeSplitSet

/-- Split cubelike connection set `({0} × S₀) ∪ ({1} × S₁) ∪ {(1, 0)}` in
`ZMod 2 × (Fin m → ZMod 2)`. -/
def cubelikeSplitSet {m : ℕ} (S₀ S₁ : Finset (Fin m → ZMod 2)) :
    Set (ZMod 2 × (Fin m → ZMod 2)) :=
  {g | (g.1 = 0 ∧ g.2 ∈ S₀) ∨ (g.1 = 1 ∧ g.2 ∈ S₁) ∨ g = (1, 0)}

/-- Definitional expansion of `cubelikeSplitSet`. -/
theorem cubelikeSplitSet_def {m : ℕ} (S₀ S₁ : Finset (Fin m → ZMod 2)) :
    cubelikeSplitSet S₀ S₁ =
      {g | (g.1 = 0 ∧ g.2 ∈ S₀) ∨ (g.1 = 1 ∧ g.2 ∈ S₁) ∨ g = (1, 0)} := by rfl

/-- Membership characterization for `cubelikeSplitSet S₀ S₁`. -/
@[simp, grind =]
theorem mem_cubelikeSplitSet_iff {m : ℕ} (S₀ S₁ : Finset (Fin m → ZMod 2))
    (g : ZMod 2 × (Fin m → ZMod 2)) :
    g ∈ cubelikeSplitSet S₀ S₁ ↔
      (g.1 = 0 ∧ g.2 ∈ S₀) ∨ (g.1 = 1 ∧ g.2 ∈ S₁) ∨ g = (1, 0) := by rfl

/-- Decidable membership in `cubelikeSplitSet S₀ S₁`. -/
instance instDecidableMemCubelikeSplitSet {m : ℕ} (S₀ S₁ : Finset (Fin m → ZMod 2)) :
    DecidablePred (· ∈ cubelikeSplitSet S₀ S₁) :=
  fun g ↦ decidable_of_iff _ (mem_cubelikeSplitSet_iff S₀ S₁ g).symm

/-- When `S₁ = S₀`, `cubelikeSplitSet S₀ S₀` coincides with `thm36Set S₀`. -/
@[simp]
theorem cubelikeSplitSet_self {m : ℕ} (S₀ : Finset (Fin m → ZMod 2)) :
    cubelikeSplitSet S₀ S₀ = thm36Set S₀ := by
  ext g; simp only [mem_cubelikeSplitSet_iff, mem_thm36Set_iff]; tauto

/-- Every Cayley graph over a finite elementary abelian `2`-group (`∀ g, 2 • g = 0`) is
integral. -/
theorem isIntegral_addCayley_of_two_nsmul {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (h2 : ∀ g : G, 2 • g = 0) (S : Set G)
    [DecidableRel (SimpleGraph.addCayley S).Adj] :
    (SimpleGraph.addCayley S).IsIntegral := by
  classical
  rw [SimpleGraph.isIntegral_addCayley_iff]; intro χ
  choose f hf using fun s : G ↦ (addChar_apply_eq_one_or_neg_one_of_two_nsmul (h2 s) χ).elim
    (fun h ↦ (⟨1, by simp [h]⟩ : ∃ z : ℤ, (z : ℂ) = χ s)) (fun h ↦ ⟨-1, by simp [h]⟩)
  refine ⟨∑ s ∈ Finset.univ.filter (· ∈ SimpleGraph.addCayleyAdjSet S), f s,
    Complex.ofReal_injective ?_⟩
  rw [SimpleGraph.ofReal_addCayleyAdjEig, Complex.ofReal_intCast, Int.cast_sum]
  exact Finset.sum_congr rfl fun s _ ↦ hf s

/-- The element `(1, 0) : ZMod 2 × (Fin m → ZMod 2)` has additive order `2`. -/
theorem addOrderOf_one_zero_prod_vec (m : ℕ) :
    addOrderOf ((1, 0) : ZMod 2 × (Fin m → ZMod 2)) = 2 :=
  addOrderOf_eq_two_iff.mpr
    ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), prod_zmod2_vec_two_nsmul (1, 0)⟩

private def cubelikeSplitFinset {m : ℕ} (S₀ S₁ : Finset (Fin m → ZMod 2)) :
    Finset (ZMod 2 × (Fin m → ZMod 2)) :=
  (({0} : Finset (ZMod 2)) ×ˢ S₀) ∪ (({1} : Finset (ZMod 2)) ×ˢ S₁) ∪ {(1, 0)}

private lemma coe_cubelikeSplitFinset {m : ℕ} (S₀ S₁ : Finset (Fin m → ZMod 2)) :
    (cubelikeSplitFinset S₀ S₁ : Set (ZMod 2 × (Fin m → ZMod 2))) = cubelikeSplitSet S₀ S₁ := by
  ext ⟨b, x⟩
  simp only [cubelikeSplitFinset, Finset.coe_union, Finset.coe_product, Finset.coe_singleton,
    Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, mem_cubelikeSplitSet_iff]; tauto

/-- Complex-cast character eigenvalue of `SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)` when
`0 ∉ S₀` and `0 ∉ S₁`. -/
theorem ofReal_addCayleyAdjEig_cubelikeSplitSet {m : ℕ}
    {S₀ S₁ : Finset (Fin m → ZMod 2)} (h0₀ : (0 : Fin m → ZMod 2) ∉ S₀)
    (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁) (χ : AddChar (ZMod 2 × (Fin m → ZMod 2)) ℂ) :
    (SimpleGraph.addCayleyAdjEig (cubelikeSplitSet S₀ S₁) χ : ℂ) =
      (∑ s ∈ S₀, χ (0, s)) + χ (1, 0) * (∑ s ∈ S₁, χ (0, s)) + χ (1, 0) := by
  have hTs : ∀ g ∈ cubelikeSplitFinset S₀ S₁, -g ∈ cubelikeSplitFinset S₀ S₁ :=
    fun g hg ↦ (prod_zmod2_vec_neg g).symm ▸ hg
  have hT0 : ((0, 0) : ZMod 2 × (Fin m → ZMod 2)) ∉ cubelikeSplitFinset S₀ S₁ := by
    rw [← Finset.mem_coe, coe_cubelikeSplitFinset]; simp [mem_cubelikeSplitSet_iff, h0₀]
  have hdisj01 : Disjoint (({0} : Finset (ZMod 2)) ×ˢ S₀) (({1} : Finset (ZMod 2)) ×ˢ S₁) := by
    rw [Finset.disjoint_left]; intro g hg0 hg1
    exact zero_ne_one ((Finset.mem_singleton.mp (Finset.mem_product.mp hg0).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hg1).1))
  rw [← coe_cubelikeSplitFinset S₀ S₁, SimpleGraph.ofReal_addCayleyAdjEig_finset hTs hT0]
  dsimp only [cubelikeSplitFinset]
  rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp [h0₁])),
    Finset.sum_singleton, Finset.sum_union hdisj01, Finset.sum_product, Finset.sum_singleton,
    Finset.sum_product, Finset.sum_singleton,
    show (∑ s ∈ S₁, χ (1, s)) = χ (1, 0) * ∑ s ∈ S₁, χ (0, s) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [show ((1, s) : ZMod 2 × (Fin m → ZMod 2)) = (1, 0) + (0, s) by simp, χ.map_add_eq_mul]]

/-- Degree of `SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)` when `0 ∉ S₀` and `0 ∉ S₁`. -/
theorem cayleyDeg_cubelikeSplitSet {m : ℕ} {S₀ S₁ : Finset (Fin m → ZMod 2)}
    (h0₀ : (0 : Fin m → ZMod 2) ∉ S₀) (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁) :
    cayleyDeg (cubelikeSplitSet S₀ S₁) = S₀.card + S₁.card + 1 := by
  have heig := ofReal_addCayleyAdjEig_cubelikeSplitSet h0₀ h0₁ 0
  rw [addCayleyAdjEig_zero_eq_cayleyDeg] at heig
  simp only [AddChar.zero_apply, Finset.sum_const, nsmul_one, one_mul] at heig
  exact_mod_cast heig

private def fstSignAddChar (m : ℕ) : AddChar (ZMod 2 × (Fin m → ZMod 2)) ℂ where
  toFun g := (-1 : ℂ) ^ g.1.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := neg_one_pow_zmod2_add_complex a.1 b.1

private lemma fstSignAddChar_mem_charFinset1 (m : ℕ) :
    fstSignAddChar m ∈ charFinset1 ((1, 0) : ZMod 2 × (Fin m → ZMod 2)) := by
  rw [mem_charFinset1_iff]; change (-1 : ℂ) ^ (1 : ZMod 2).val = -1; simp [ZMod.val_one]

private lemma intCayleyEig_cubelikeSplitSet_fstSignAddChar {m : ℕ}
    {S₀ S₁ : Finset (Fin m → ZMod 2)} (h0₀ : (0 : Fin m → ZMod 2) ∉ S₀)
    (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁) :
    intCayleyEig (cubelikeSplitSet S₀ S₁) (fstSignAddChar m) =
      (S₀.card : ℤ) - (S₁.card : ℤ) - 1 := by
  refine intCayleyEig_eq_of_coe_eq (Complex.ofReal_injective ?_)
  have h10 : fstSignAddChar m (1, 0) = -1 := by
    change (-1 : ℂ) ^ (1 : ZMod 2).val = -1; simp [ZMod.val_one]
  have h0s (s : Fin m → ZMod 2) : fstSignAddChar m (0, s) = 1 := by
    change (-1 : ℂ) ^ (0 : ZMod 2).val = 1; simp
  rw [ofReal_addCayleyAdjEig_cubelikeSplitSet h0₀ h0₁ (fstSignAddChar m)]
  simp_rw [h10, h0s, Finset.sum_const, nsmul_one]; push_cast; ring

/-- When `0 ∉ S₀`, `0 ∉ S₁`, and `8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)`, the spectral
GCD divides `2 ^ (m + 1)` and equals `2 ^ r` for some `r ≥ 3`. -/
theorem spectralGcd_cubelikeSplitSet_dvd_two_pow {m : ℕ} {S₀ S₁ : Finset (Fin m → ZMod 2)}
    (h0₀ : (0 : Fin m → ZMod 2) ∉ S₀) (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁)
    (hM : 8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)) :
    spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0) ∣ 2 ^ (m + 1) ∧
      ∃ r : ℕ, 3 ≤ r ∧ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0) = 2 ^ r := by
  set S := cubelikeSplitSet S₀ S₁
  have hInt : (SimpleGraph.addCayley S).IsIntegral :=
    isIntegral_addCayley_of_two_nsmul prod_zmod2_vec_two_nsmul S
  have hz : ∃ z ∈ SimpleGraph.addCayleyAdjSet S, z ≠ (1, 0) := by
    by_cases hne0 : S₀.Nonempty
    · obtain ⟨s, hs⟩ := hne0
      exact ⟨(0, s), (SimpleGraph.mem_addCayleyAdjSet_iff _ _).mpr ⟨Or.inl (Or.inl ⟨rfl, hs⟩),
        fun h ↦ h0₀ (by have h0 : s = 0 := congrArg Prod.snd h; rwa [h0] at hs)⟩,
        fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩
    · by_cases hne1 : S₁.Nonempty
      · obtain ⟨s, hs⟩ := hne1
        exact ⟨(1, s), (SimpleGraph.mem_addCayleyAdjSet_iff _ _).mpr
          ⟨Or.inl (Or.inr (Or.inl ⟨rfl, hs⟩)), fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩,
          fun h ↦ h0₁ (by have h0 : s = 0 := congrArg Prod.snd h; rwa [h0] at hs)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne0 hne1; subst hne0 hne1
        have h0' : ∀ χ ∈ charFinset0 ((1, 0) : ZMod 2 × (Fin m → ZMod 2)),
            intCayleyEig (cubelikeSplitSet (m := m) ∅ ∅) χ = 1 := fun χ hχ ↦
          intCayleyEig_eq_of_coe_eq (Complex.ofReal_injective <| by
            rw [ofReal_addCayleyAdjEig_cubelikeSplitSet (S₀ := (∅ : Finset _)) (S₁ := ∅)
              (by simp) (by simp) χ, (mem_charFinset0_iff _ χ).mp hχ]
            simp)
        have h1' : ∀ χ ∈ charFinset1 ((1, 0) : ZMod 2 × (Fin m → ZMod 2)),
            intCayleyEig (cubelikeSplitSet (m := m) ∅ ∅) χ = -1 := fun χ hχ ↦
          intCayleyEig_eq_of_coe_eq (Complex.ofReal_injective <| by
            rw [ofReal_addCayleyAdjEig_cubelikeSplitSet (S₀ := (∅ : Finset _)) (S₁ := ∅)
              (by simp) (by simp) χ, (mem_charFinset1_iff _ χ).mp hχ]
            simp)
        have hM0 : spectralGcd (cubelikeSplitSet (m := m) ∅ ∅) (1, 0) = 0 := by
          rw [spectralGcd_def, spectralGcd0_def, cayleyDeg_cubelikeSplitSet (by simp) (by simp),
            Finset.gcd_eq_zero_iff.mpr fun χ hχ ↦ by
              rw [h0' χ hχ, Finset.card_empty]; rfl,
            spectralGcd1_eq_gcd_of_mem _ (fstSignAddChar_mem_charFinset1 m),
            Finset.gcd_eq_zero_iff.mpr fun χ hχ ↦ by
              rw [h1' _ (fstSignAddChar_mem_charFinset1 m), h1' χ hχ]; rfl,
            Nat.gcd_zero_left]
        exact absurd (hM0 ▸ hM) (by decide)
  obtain ⟨_, hdvd_card⟩ := spectralGcd_pos_and_dvd_card hInt (addOrderOf_one_zero_prod_vec m) hz
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ']
    at hdvd_card
  obtain ⟨r, -, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_card
  have hr3 : 3 ≤ r := by
    by_contra hlt
    have hr2 : r ≤ 2 := Nat.lt_succ_iff.mp (not_le.mp hlt)
    have : 2 ^ r ≤ 4 := le_trans (Nat.pow_le_pow_right (by decide) hr2) (by decide)
    omega
  exact ⟨hdvd_card, r, hr3, hr_eq⟩

/-- Phase invariance `exp (i (2π / q) m) = exp (i (2π / q) c)` whenever `q ∣ c - m`. -/
theorem exp_I_mul_two_pi_div_pow_of_modEq {q : ℕ} (hq : 0 < q) {m c : ℤ}
    (hdvd : (q : ℤ) ∣ c - m) :
    Complex.exp (Complex.I * ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * (m : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * (c : ℂ)) := by
  obtain ⟨k, hk⟩ := hdvd
  have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hm_eq : (m : ℂ) = (c : ℂ) - (q : ℂ) * (k : ℂ) :=
    by exact_mod_cast (by linarith : m = c - (q : ℤ) * k)
  rw [show Complex.I * ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * (m : ℂ) =
      Complex.I * ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * (c : ℂ) +
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      rw [hm_eq]; push_cast; field_simp [hq_c]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Phase invariance `exp (i (π / q) m) = exp (i (π / q) c)` whenever `2 * q ∣ c - m`. -/
theorem exp_I_mul_pi_div_pow_of_modEq {q : ℕ} (hq : 0 < q) {m c : ℤ}
    (hdvd : ((2 * q : ℕ) : ℤ) ∣ c - m) :
    Complex.exp (Complex.I * ((Real.pi / (q : ℝ) : ℝ) : ℂ) * (m : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / (q : ℝ) : ℝ) : ℂ) * (c : ℂ)) := by
  have h := exp_I_mul_two_pi_div_pow_of_modEq (q := 2 * q) (by omega) (m := m) (c := c) hdvd
  have hpi : (2 * Real.pi / ((2 * q : ℕ) : ℝ) : ℝ) = Real.pi / (q : ℝ) := by
    push_cast; rw [mul_div_mul_left _ _ two_ne_zero]
  simpa only [hpi] using h

/-- Proper fractional revival criterion on an elementary `2`-group Cayley graph from constant
character phase values `z₀` on `charSet0 a` and `z₁` on `charSet1 a`. -/
theorem hasProperFractionalRevivalAt_of_two_nsmul_charSet_exp {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (h2 : ∀ g : G, 2 • g = 0) {S : Set G}
    [DecidableRel (SimpleGraph.addCayley S).Adj] {a : G} (ha : addOrderOf a = 2) {t : ℝ}
    {z₀ z₁ : ℂ} (hne_add : z₀ + z₁ ≠ 0) (hne_sub : z₀ - z₁ ≠ 0)
    (h0 : ∀ χ ∈ charSet0 a,
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = z₀)
    (h1 : ∀ χ ∈ charSet1 a,
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = z₁) (u : G) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley S)
      ((z₀ + z₁) / 2) ((z₀ - z₁) / 2) u (u + a) t := by
  have hsub : u - (u + a) = a := by
    have haa : a + a = 0 := by rw [← two_nsmul]; exact h2 a
    calc u - (u + a) = -a + (a + a) := by rw [haa, add_zero]; abel
      _ = a := by abel
  rw [hasProperFractionalRevivalAt_addCayley_iff S
    (div_ne_zero hne_add two_ne_zero) (div_ne_zero hne_sub two_ne_zero) u (u + a) t, hsub]
  exact ⟨ha, isIntegral_addCayley_of_two_nsmul h2 S,
    fun χ hχ ↦ by rw [show (z₀ + z₁) / 2 + (z₀ - z₁) / 2 = z₀ by ring]; exact h0 χ hχ,
    fun χ hχ ↦ by rw [show (z₀ + z₁) / 2 - (z₀ - z₁) / 2 = z₁ by ring]; exact h1 χ hχ⟩

/-- Trigonometric reduction and nonvanishing of `(e^{i θ} ± e^{-i θ}) / 2` for `0 < θ < π / 2`.
-/
theorem exp_I_theta_halves_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθpi2 : θ < Real.pi / 2) :
    let z₀ := Complex.exp (Complex.I * (θ : ℂ))
    let z₁ := Complex.exp (-(Complex.I * (θ : ℂ)))
    (z₀ + z₁) / 2 = Complex.cos (θ : ℂ) ∧
      (z₀ - z₁) / 2 = Complex.I * Complex.sin (θ : ℂ) ∧ z₀ + z₁ ≠ 0 ∧ z₀ - z₁ ≠ 0 := by
  intro z₀ z₁
  have htrig : (z₀ + z₁) / 2 = Complex.cos (θ : ℂ) ∧
      (z₀ - z₁) / 2 = Complex.I * Complex.sin (θ : ℂ) := by
    dsimp only [z₀, z₁]
    rw [mul_comm Complex.I (θ : ℂ), show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    exact ⟨by ring, by ring⟩
  have hcos : Complex.cos (θ : ℂ) ≠ 0 := Complex.ofReal_cos (x := θ) ▸
    Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi2⟩).ne'
  have hsin : Complex.I * Complex.sin (θ : ℂ) ≠ 0 := Complex.ofReal_sin (x := θ) ▸
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])).ne')
  exact ⟨htrig.1, htrig.2, fun h ↦ hcos (by rw [← htrig.1, h, zero_div]),
    fun h ↦ hsin (by rw [← htrig.2, h, zero_div])⟩

/-- Proper fractional revival on `SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)` at
`t = 2 * π / 2 ^ κ` for any `κ ≥ 3` such that `2 ^ κ` divides `spectralGcd`, `|S₀| + |S₁|`, and
`|S₀| - |S₁|`. -/
theorem thm41_hasProperFractionalRevivalAt_pow {m κ : ℕ} {S₀ S₁ : Finset (Fin m → ZMod 2)}
    (h0₀ : (0 : Fin m → ZMod 2) ∉ S₀) (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁) (hκ : 3 ≤ κ)
    (hκM : 2 ^ κ ∣ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0))
    (hdvd_add : (2 : ℤ) ^ κ ∣ (S₀.card : ℤ) + (S₁.card : ℤ))
    (hdvd_sub : (2 : ℤ) ^ κ ∣ (S₀.card : ℤ) - (S₁.card : ℤ))
    (u : ZMod 2 × (Fin m → ZMod 2)) :
    let t : ℝ := 2 * Real.pi / (2 ^ κ : ℝ)
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁))
      (Complex.cos (t : ℂ)) (Complex.I * Complex.sin (t : ℂ)) u (u + (1, 0)) t := by
  intro t; set q : ℕ := 2 ^ κ
  have hq8 : 8 ≤ q := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hκ)
  have hq_pos : 0 < q := by omega
  have hInt : (SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)).IsIntegral :=
    isIntegral_addCayley_of_two_nsmul prod_zmod2_vec_two_nsmul _
  have hqM_z : (q : ℤ) ∣ (spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0) : ℤ) := by exact_mod_cast hκM
  have hq_add : (q : ℤ) ∣ (S₀.card : ℤ) + (S₁.card : ℤ) := by exact_mod_cast hdvd_add
  have hq_sub : (q : ℤ) ∣ (S₀.card : ℤ) - (S₁.card : ℤ) := by exact_mod_cast hdvd_sub
  have ht_eq : t = 2 * Real.pi / (q : ℝ) := by simp [t, q]
  have hexp0 : ∀ χ ∈ charSet0 ((1, 0) : ZMod 2 × (Fin m → ZMod 2)),
      Complex.exp (Complex.I * (t : ℂ) *
        (SimpleGraph.addCayleyAdjEig (cubelikeSplitSet S₀ S₁) χ : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) := fun χ hχ ↦ by
    have hdeg_diff := dvd_trans hqM_z (spectralGcd_dvd_deg_sub_eig
      ((mem_charFinset0_iff _ χ).mpr ((mem_charSet0_iff _ χ).mp hχ)))
    rw [cayleyDeg_cubelikeSplitSet h0₀ h0₁] at hdeg_diff
    have h1_diff : (q : ℤ) ∣ (1 : ℤ) - intCayleyEig (cubelikeSplitSet S₀ S₁) χ :=
      (show (1 : ℤ) - intCayleyEig (cubelikeSplitSet S₀ S₁) χ =
          (((S₀.card + S₁.card + 1 : ℕ) : ℤ) - intCayleyEig (cubelikeSplitSet S₀ S₁) χ) -
            ((S₀.card : ℤ) + (S₁.card : ℤ)) by push_cast; ring) ▸ dvd_sub hdeg_diff hq_add
    rw [← coe_intCayleyEig hInt χ, Complex.ofReal_intCast, ht_eq]
    simpa [mul_one] using exp_I_mul_two_pi_div_pow_of_modEq hq_pos h1_diff
  have hexp1 : ∀ χ ∈ charSet1 ((1, 0) : ZMod 2 × (Fin m → ZMod 2)),
      Complex.exp (Complex.I * (t : ℂ) *
        (SimpleGraph.addCayleyAdjEig (cubelikeSplitSet S₀ S₁) χ : ℂ)) =
      Complex.exp (-(Complex.I * (t : ℂ))) := fun χ hχ ↦ by
    have heig_diff := dvd_trans hqM_z (spectralGcd_dvd_eig_sub_eig
      (fstSignAddChar_mem_charFinset1 m)
      ((mem_charFinset1_iff _ χ).mpr ((mem_charSet1_iff _ χ).mp hχ)))
    rw [intCayleyEig_cubelikeSplitSet_fstSignAddChar h0₀ h0₁] at heig_diff
    have hm1_diff : (q : ℤ) ∣ (-1 : ℤ) - intCayleyEig (cubelikeSplitSet S₀ S₁) χ :=
      (show (-1 : ℤ) - intCayleyEig (cubelikeSplitSet S₀ S₁) χ =
          ((S₀.card : ℤ) - (S₁.card : ℤ) - 1 - intCayleyEig (cubelikeSplitSet S₀ S₁) χ) -
            ((S₀.card : ℤ) - (S₁.card : ℤ)) by ring) ▸ dvd_sub heig_diff hq_sub
    rw [← coe_intCayleyEig hInt χ, Complex.ofReal_intCast, ht_eq]
    simpa [mul_neg_one] using exp_I_mul_two_pi_div_pow_of_modEq hq_pos hm1_diff
  have ht_lt : t < Real.pi / 2 := by
    rw [ht_eq]
    calc 2 * Real.pi / (q : ℝ) ≤ 2 * Real.pi / 8 := div_le_div_of_nonneg_left
          (mul_pos two_pos Real.pi_pos).le (by positivity) (by exact_mod_cast hq8)
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨hadd, hsub, hne_add, hne_sub⟩ :=
    exp_I_theta_halves_ne_zero (div_pos (mul_pos two_pos Real.pi_pos) (by positivity)) ht_lt
  have hfr := hasProperFractionalRevivalAt_of_two_nsmul_charSet_exp prod_zmod2_vec_two_nsmul
    (addOrderOf_one_zero_prod_vec m) hne_add hne_sub hexp0 hexp1 u
  rwa [hadd, hsub] at hfr

/-- Divisibility form of proper fractional revival on
`SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)` at `t = π / 4` with `(√2 / 2, i √2 / 2)`. -/
theorem thm41_hasProperFractionalRevivalAt_of_dvd {m : ℕ} {S₀ S₁ : Finset (Fin m → ZMod 2)}
    (h0₀ : (0 : Fin m → ZMod 2) ∉ S₀) (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁)
    (hdvd_add : (8 : ℤ) ∣ (S₀.card : ℤ) + (S₁.card : ℤ))
    (hdvd_sub : (8 : ℤ) ∣ (S₀.card : ℤ) - (S₁.card : ℤ))
    (hM : 8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)) (u : ZMod 2 × (Fin m → ZMod 2)) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁))
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ))
      u (u + (1, 0)) (Real.pi / 4) := by
  obtain ⟨-, r, hr3, hr_eq⟩ := spectralGcd_cubelikeSplitSet_dvd_two_pow h0₀ h0₁ hM
  have hfr := thm41_hasProperFractionalRevivalAt_pow h0₀ h0₁ le_rfl
    (hr_eq ▸ Nat.pow_dvd_pow 2 hr3) (by simpa using hdvd_add) (by simpa using hdvd_sub) u
  have hcos4 : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin4 : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  simpa only [show (2 * Real.pi / (2 ^ 3 : ℝ)) = Real.pi / 4 by ring, hcos4, hsin4] using hfr

/-- Proper fractional revival on `SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)` at `t = π / 4`
under `2`-adic `emultiplicity` lower bounds `(3 : ℕ∞) ≤ emultiplicity (2 : ℤ) (|S₀| ± |S₁|)`
(using `emultiplicity` so `|S₀| = |S₁|` is properly guarded as `⊤ ≥ 3`). -/
theorem thm41_hasProperFractionalRevivalAt {m : ℕ} {S₀ S₁ : Finset (Fin m → ZMod 2)}
    (h0₀ : (0 : Fin m → ZMod 2) ∉ S₀) (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁)
    (hm_add : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) + (S₁.card : ℤ)))
    (hm_sub : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) - (S₁.card : ℤ)))
    (hM : 8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)) (u : ZMod 2 × (Fin m → ZMod 2)) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁))
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ))
      u (u + (1, 0)) (Real.pi / 4) :=
  thm41_hasProperFractionalRevivalAt_of_dvd h0₀ h0₁
    (by simpa using (pow_dvd_iff_le_emultiplicity (a := (2 : ℤ))
      (b := (S₀.card : ℤ) + (S₁.card : ℤ)) (k := 3)).mpr hm_add)
    (by simpa using (pow_dvd_iff_le_emultiplicity (a := (2 : ℤ))
      (b := (S₀.card : ℤ) - (S₁.card : ℤ)) (k := 3)).mpr hm_sub) hM u

private lemma addCayleyAdjSet_cubelikeSplitSet_erase_zero {m : ℕ}
    (S₀ S₁ : Finset (Fin m → ZMod 2)) :
    SimpleGraph.addCayleyAdjSet (cubelikeSplitSet S₀ S₁) =
      SimpleGraph.addCayleyAdjSet (cubelikeSplitSet (S₀.erase 0) S₁) := by
  ext g
  simp only [SimpleGraph.mem_addCayleyAdjSet_iff, prod_zmod2_vec_neg, or_self,
    mem_cubelikeSplitSet_iff, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩ | h | h, hg0⟩
    · exact ⟨Or.inl ⟨h1, fun hs0 ↦ hg0 (Prod.ext h1 hs0), h2⟩, hg0⟩
    · exact ⟨Or.inr (Or.inl h), hg0⟩
    · exact ⟨Or.inr (Or.inr h), hg0⟩
  · rintro ⟨⟨h1, _, h2⟩ | h | h, hg0⟩
    · exact ⟨Or.inl ⟨h1, h2⟩, hg0⟩
    · exact ⟨Or.inr (Or.inl h), hg0⟩
    · exact ⟨Or.inr (Or.inr h), hg0⟩

private lemma addCayleyAdjEig_cubelikeSplitSet_erase_zero {m : ℕ}
    (S₀ S₁ : Finset (Fin m → ZMod 2)) (χ : AddChar (ZMod 2 × (Fin m → ZMod 2)) ℂ) :
    SimpleGraph.addCayleyAdjEig (cubelikeSplitSet S₀ S₁) χ =
      SimpleGraph.addCayleyAdjEig (cubelikeSplitSet (S₀.erase 0) S₁) χ := by
  classical
  apply Complex.ofReal_injective
  rw [SimpleGraph.ofReal_addCayleyAdjEig, SimpleGraph.ofReal_addCayleyAdjEig]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp [addCayleyAdjSet_cubelikeSplitSet_erase_zero]

private lemma intCayleyEig_cubelikeSplitSet_erase_zero {m : ℕ}
    (S₀ S₁ : Finset (Fin m → ZMod 2)) (χ : AddChar (ZMod 2 × (Fin m → ZMod 2)) ℂ) :
    intCayleyEig (cubelikeSplitSet S₀ S₁) χ =
      intCayleyEig (cubelikeSplitSet (S₀.erase 0) S₁) χ := by
  rw [intCayleyEig_def, intCayleyEig_def, addCayleyAdjEig_cubelikeSplitSet_erase_zero]

private lemma cayleyDeg_cubelikeSplitSet_erase_zero {m : ℕ}
    (S₀ S₁ : Finset (Fin m → ZMod 2)) :
    cayleyDeg (cubelikeSplitSet S₀ S₁) = cayleyDeg (cubelikeSplitSet (S₀.erase 0) S₁) := by
  have h := addCayleyAdjEig_cubelikeSplitSet_erase_zero S₀ S₁ 0
  rw [addCayleyAdjEig_zero_eq_cayleyDeg, addCayleyAdjEig_zero_eq_cayleyDeg] at h
  exact_mod_cast h

private lemma spectralGcd_cubelikeSplitSet_erase_zero {m : ℕ}
    (S₀ S₁ : Finset (Fin m → ZMod 2)) (a : ZMod 2 × (Fin m → ZMod 2)) :
    spectralGcd (cubelikeSplitSet S₀ S₁) a = spectralGcd (cubelikeSplitSet (S₀.erase 0) S₁) a := by
  simp only [spectralGcd_def, spectralGcd0_def, spectralGcd1_def,
    cayleyDeg_cubelikeSplitSet_erase_zero S₀ S₁, intCayleyEig_cubelikeSplitSet_erase_zero S₀ S₁]

/-- Proper fractional revival on `SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)` at `t = π / 4`
with amplitudes `((1 - i) / 2, (1 + i) / 2)` when `0 ∈ S₀`, `0 ∉ S₁`, `(3 : ℕ∞) ≤ emultiplicity 2
(|S₀| ± |S₁|)`, and `8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)`. -/
theorem thm41_hasProperFractionalRevivalAt_of_zero_mem {m : ℕ} {S₀ S₁ : Finset (Fin m → ZMod 2)}
    (h0₀ : (0 : Fin m → ZMod 2) ∈ S₀) (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁)
    (hm_add : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) + (S₁.card : ℤ)))
    (hm_sub : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) - (S₁.card : ℤ)))
    (hM : 8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)) (u : ZMod 2 × (Fin m → ZMod 2)) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁))
      ((1 - Complex.I) / 2) ((1 + Complex.I) / 2) u (u + (1, 0)) (Real.pi / 4) := by
  set S := cubelikeSplitSet S₀ S₁
  set S₀' := S₀.erase 0
  have h0₀' : (0 : Fin m → ZMod 2) ∉ S₀' := Finset.notMem_erase 0 S₀
  have hcard' : S₀'.card + 1 = S₀.card := Finset.card_erase_add_one h0₀
  have hdvd_add : (8 : ℤ) ∣ (S₀.card : ℤ) + (S₁.card : ℤ) := by
    simpa using (pow_dvd_iff_le_emultiplicity (a := (2 : ℤ))
      (b := (S₀.card : ℤ) + (S₁.card : ℤ)) (k := 3)).mpr hm_add
  have hdvd_sub : (8 : ℤ) ∣ (S₀.card : ℤ) - (S₁.card : ℤ) := by
    simpa using (pow_dvd_iff_le_emultiplicity (a := (2 : ℤ))
      (b := (S₀.card : ℤ) - (S₁.card : ℤ)) (k := 3)).mpr hm_sub
  obtain ⟨-, r, hr3, hr_eq⟩ := spectralGcd_cubelikeSplitSet_dvd_two_pow h0₀' h0₁
    (by rwa [← spectralGcd_cubelikeSplitSet_erase_zero])
  have h8M : (8 : ℤ) ∣ (spectralGcd S (1, 0) : ℤ) := by
    rw [spectralGcd_cubelikeSplitSet_erase_zero, hr_eq]
    exact_mod_cast (show 2 ^ 3 ∣ 2 ^ r from Nat.pow_dvd_pow 2 hr3)
  have hInt : (SimpleGraph.addCayley S).IsIntegral :=
    isIntegral_addCayley_of_two_nsmul prod_zmod2_vec_two_nsmul S
  have hdeg : (cayleyDeg S : ℤ) = (S₀.card : ℤ) + (S₁.card : ℤ) := by
    rw [cayleyDeg_cubelikeSplitSet_erase_zero, cayleyDeg_cubelikeSplitSet h0₀' h0₁]
    exact_mod_cast (show S₀'.card + S₁.card + 1 = S₀.card + S₁.card by omega)
  have heig_fst : intCayleyEig S (fstSignAddChar m) = (S₀.card : ℤ) - (S₁.card : ℤ) - 2 := by
    rw [intCayleyEig_cubelikeSplitSet_erase_zero, intCayleyEig_cubelikeSplitSet_fstSignAddChar
      h0₀' h0₁]
    omega
  have ht_eq : (Real.pi / 4 : ℝ) = 2 * Real.pi / (8 : ℝ) := by ring
  have hexp0 : ∀ χ ∈ charSet0 ((1, 0) : ZMod 2 × (Fin m → ZMod 2)),
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) =
        1 := fun χ hχ ↦ by
    have hd := dvd_trans h8M (spectralGcd_dvd_deg_sub_eig
      ((mem_charFinset0_iff _ χ).mpr ((mem_charSet0_iff _ χ).mp hχ)))
    have h0_diff : ((8 : ℕ) : ℤ) ∣ (0 : ℤ) - intCayleyEig S χ :=
      (show (0 : ℤ) - intCayleyEig S χ =
          ((cayleyDeg S : ℤ) - intCayleyEig S χ) - ((S₀.card : ℤ) + (S₁.card : ℤ)) by
          rw [hdeg]; ring) ▸ dvd_sub hd hdvd_add
    rw [← coe_intCayleyEig hInt χ, Complex.ofReal_intCast, ht_eq]
    simpa using exp_I_mul_two_pi_div_pow_of_modEq (q := 8) (by decide) h0_diff
  have hexp1 : ∀ χ ∈ charSet1 ((1, 0) : ZMod 2 × (Fin m → ZMod 2)),
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) =
        -Complex.I := fun χ hχ ↦ by
    have hd := dvd_trans h8M (spectralGcd_dvd_eig_sub_eig (fstSignAddChar_mem_charFinset1 m)
      ((mem_charFinset1_iff _ χ).mpr ((mem_charSet1_iff _ χ).mp hχ)))
    have hm2_diff : ((8 : ℕ) : ℤ) ∣ (-2 : ℤ) - intCayleyEig S χ :=
      (show (-2 : ℤ) - intCayleyEig S χ =
          (intCayleyEig S (fstSignAddChar m) - intCayleyEig S χ) -
            ((S₀.card : ℤ) - (S₁.card : ℤ)) by rw [heig_fst]; ring) ▸ dvd_sub hd hdvd_sub
    rw [← coe_intCayleyEig hInt χ, Complex.ofReal_intCast, ht_eq]
    have hexp := exp_I_mul_two_pi_div_pow_of_modEq (q := 8) (by decide) hm2_diff
    rw [show Complex.I * ((2 * Real.pi / ((8 : ℕ) : ℝ) : ℝ) : ℂ) * ((-2 : ℤ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at hexp
    simpa using hexp
  have hfr := hasProperFractionalRevivalAt_of_two_nsmul_charSet_exp prod_zmod2_vec_two_nsmul
    (addOrderOf_one_zero_prod_vec m) (z₀ := 1) (z₁ := -Complex.I)
    (fun h ↦ by have hr := congrArg Complex.re h; norm_num at hr)
    (fun h ↦ by have hr := congrArg Complex.re h; norm_num at hr) hexp0 hexp1 u
  simpa [sub_eq_add_neg] using hfr

/-- Existence of positive-time proper fractional revival on
`SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)` between `u` and `u + (1, 0)` (assuming only
`0 ∉ S₁`, `(3 : ℕ∞) ≤ emultiplicity 2 (|S₀| ± |S₁|)`, and `8 ≤ spectralGcd`). -/
theorem thm41_hasProperFractionalRevival {m : ℕ} {S₀ S₁ : Finset (Fin m → ZMod 2)}
    (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁)
    (hm_add : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) + (S₁.card : ℤ)))
    (hm_sub : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) - (S₁.card : ℤ)))
    (hM : 8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)) (u : ZMod 2 × (Fin m → ZMod 2)) :
    HasProperFractionalRevival (SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁)) u (u + (1, 0)) := by
  rw [hasProperFractionalRevival_def]
  by_cases h0₀ : (0 : Fin m → ZMod 2) ∈ S₀
  · exact ⟨Real.pi / 4, div_pos Real.pi_pos zero_lt_four, _, _,
      thm41_hasProperFractionalRevivalAt_of_zero_mem h0₀ h0₁ hm_add hm_sub hM u⟩
  · exact ⟨Real.pi / 4, div_pos Real.pi_pos zero_lt_four, _, _,
      thm41_hasProperFractionalRevivalAt h0₀ h0₁ hm_add hm_sub hM u⟩

section FiniteFieldCubelikeTransfer

attribute [local instance] ZMod.algebra

/-- Finite-field cubelike graph transfer along `e : Fq ≃ₗ[ZMod 2] ZMod 2 × (Fin m → ZMod 2)`:
proper fractional revival between `u` and `u + e.symm (1, 0)` at `t = π / 4` when `0 ∉ S₀` and
`0 ∉ S₁`. -/
theorem thm41_hasProperFractionalRevivalAt_field {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq 2] {m : ℕ} (e : Fq ≃ₗ[ZMod 2] ZMod 2 × (Fin m → ZMod 2))
    {S₀ S₁ : Finset (Fin m → ZMod 2)}
    [DecidableRel (SimpleGraph.addCayley (e ⁻¹' cubelikeSplitSet S₀ S₁)).Adj]
    (h0₀ : (0 : Fin m → ZMod 2) ∉ S₀) (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁)
    (hm_add : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) + (S₁.card : ℤ)))
    (hm_sub : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) - (S₁.card : ℤ)))
    (hM : 8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)) (u : Fq) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (e ⁻¹' cubelikeSplitSet S₀ S₁))
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ))
      u (u + e.symm (1, 0)) (Real.pi / 4) := by
  let iso : SimpleGraph.addCayley (e ⁻¹' cubelikeSplitSet S₀ S₁) ≃g
      SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁) :=
    addCayleyIsoOfAddEquiv e.toAddEquiv (cubelikeSplitSet S₀ S₁)
  have hu : iso u = e u := addCayleyIsoOfAddEquiv_apply e.toAddEquiv _ u
  have hv : iso (u + e.symm (1, 0)) = e u + (1, 0) :=
    (addCayleyIsoOfAddEquiv_apply e.toAddEquiv _ _).trans (by simp [map_add])
  rw [← hasProperFractionalRevivalAt_iso_iff iso _ _ u (u + e.symm (1, 0)) (Real.pi / 4), hu, hv]
  exact thm41_hasProperFractionalRevivalAt h0₀ h0₁ hm_add hm_sub hM (e u)

/-- Existence of positive-time proper fractional revival on a finite-field cubelike graph
transferred along `e : Fq ≃ₗ[ZMod 2] ZMod 2 × (Fin m → ZMod 2)` (assuming only `0 ∉ S₁`,
`(3 : ℕ∞) ≤ emultiplicity 2 (|S₀| ± |S₁|)`, and `8 ≤ spectralGcd`). -/
theorem thm41_hasProperFractionalRevival_field {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq 2] {m : ℕ} (e : Fq ≃ₗ[ZMod 2] ZMod 2 × (Fin m → ZMod 2))
    {S₀ S₁ : Finset (Fin m → ZMod 2)}
    [DecidableRel (SimpleGraph.addCayley (e ⁻¹' cubelikeSplitSet S₀ S₁)).Adj]
    (h0₁ : (0 : Fin m → ZMod 2) ∉ S₁)
    (hm_add : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) + (S₁.card : ℤ)))
    (hm_sub : (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((S₀.card : ℤ) - (S₁.card : ℤ)))
    (hM : 8 ≤ spectralGcd (cubelikeSplitSet S₀ S₁) (1, 0)) (u : Fq) :
    HasProperFractionalRevival (SimpleGraph.addCayley (e ⁻¹' cubelikeSplitSet S₀ S₁))
      u (u + e.symm (1, 0)) := by
  let iso : SimpleGraph.addCayley (e ⁻¹' cubelikeSplitSet S₀ S₁) ≃g
      SimpleGraph.addCayley (cubelikeSplitSet S₀ S₁) :=
    addCayleyIsoOfAddEquiv e.toAddEquiv (cubelikeSplitSet S₀ S₁)
  have hu : iso u = e u := addCayleyIsoOfAddEquiv_apply e.toAddEquiv _ u
  have hv : iso (u + e.symm (1, 0)) = e u + (1, 0) :=
    (addCayleyIsoOfAddEquiv_apply e.toAddEquiv _ _).trans (by simp [map_add])
  rw [← hasProperFractionalRevival_iso_iff iso u (u + e.symm (1, 0)), hu, hv]
  exact thm41_hasProperFractionalRevival h0₁ hm_add hm_sub hM (e u)

end FiniteFieldCubelikeTransfer

end CubelikeSplitSet

/-! ### 3. Connected Non-Vacuity Witness for Theorem 4.1 -/

section Theorem41Witness

/-- Six-variable quadratic bent Boolean function `x₀ x₁ + x₂ x₃ + x₄ x₅` on
`Fin 6 → ZMod 2`. -/
def quadBent6 (x : Fin 6 → ZMod 2) : ZMod 2 :=
  x 0 * x 1 + x 2 * x 3 + x 4 * x 5

/-- Definition lemma for `quadBent6`. -/
theorem quadBent6_def :
    quadBent6 = fun x : Fin 6 → ZMod 2 ↦ x 0 * x 1 + x 2 * x 3 + x 4 * x 5 := by rfl

/-- Evaluation lemma for `quadBent6`. -/
@[simp, grind =]
theorem quadBent6_apply (x : Fin 6 → ZMod 2) :
    quadBent6 x = x 0 * x 1 + x 2 * x 3 + x 4 * x 5 := by rfl

/-- Support finset `boolSupportFinset quadBent6 ⊆ Fin 6 → ZMod 2` of cardinality `28`. -/
def thm41WitnessS0 : Finset (Fin 6 → ZMod 2) :=
  boolSupportFinset quadBent6

/-- Definition lemma for `thm41WitnessS0`. -/
theorem thm41WitnessS0_def : thm41WitnessS0 = boolSupportFinset quadBent6 := by rfl

/-- Membership characterization for `thm41WitnessS0`. -/
@[simp, grind =]
theorem mem_thm41WitnessS0_iff (x : Fin 6 → ZMod 2) :
    x ∈ thm41WitnessS0 ↔ quadBent6 x = 1 := by
  rw [thm41WitnessS0_def, mem_boolSupportFinset_iff]

private lemma vecWalshTransform_quadBent6 (a : Fin 6 → ZMod 2) :
    vecWalshTransform quadBent6 a =
      8 * (-1 : ℤ) ^ (a 0 * a 1 + a 2 * a 3 + a 4 * a 5).val := by
  let e : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) ≃ (Fin 6 → ZMod 2) :=
    { toFun := fun t ↦ ![t.1.1, t.1.2, t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2]
      invFun := fun x ↦ ((x 0, x 1), ((x 2, x 3), (x 4, x 5)))
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  rw [vecWalshTransform_apply, ← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hterm (p q r : ZMod 2 × ZMod 2) :
      (-1 : ℤ) ^ (quadBent6 (e (p, (q, r))) + dotProduct a (e (p, (q, r)))).val =
        (-1 : ℤ) ^ (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)).val *
        ((-1 : ℤ) ^ (q.1 * q.2 + (a 2 * q.1 + a 3 * q.2)).val *
        (-1 : ℤ) ^ (r.1 * r.2 + (a 4 * r.1 + a 5 * r.2)).val) := by
    have hv : quadBent6 (e (p, (q, r))) + dotProduct a (e (p, (q, r))) =
        (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)) +
        ((q.1 * q.2 + (a 2 * q.1 + a 3 * q.2)) + (r.1 * r.2 + (a 4 * r.1 + a 5 * r.2))) := by
      simp only [e, quadBent6_apply, dotProduct, Fin.sum_univ_six, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hv, neg_one_pow_zmod2_add_int (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)),
      neg_one_pow_zmod2_add_int (q.1 * q.2 + (a 2 * q.1 + a 3 * q.2))]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_zmod2_pair_quad]
  rw [show (2 * (-1 : ℤ) ^ (a 0 * a 1).val) *
      ((2 * (-1 : ℤ) ^ (a 2 * a 3).val) * (2 * (-1 : ℤ) ^ (a 4 * a 5).val)) =
      8 * ((-1 : ℤ) ^ (a 0 * a 1).val *
        ((-1 : ℤ) ^ (a 2 * a 3).val * (-1 : ℤ) ^ (a 4 * a 5).val)) by ring,
    ← neg_one_pow_zmod2_add_int (a 2 * a 3) (a 4 * a 5),
    ← neg_one_pow_zmod2_add_int (a 0 * a 1) (a 2 * a 3 + a 4 * a 5), add_assoc]

private lemma thm41WitnessS0_card : thm41WitnessS0.card = 28 := by
  have hw0 : vecWalshTransform quadBent6 0 = 64 - 2 * (thm41WitnessS0.card : ℤ) := by
    rw [vecWalshTransform_apply]
    simp_rw [zero_dotProduct, add_zero, neg_one_pow_zmod2_eq_one_sub_two_ite,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one, ← Finset.mul_sum,
      ← Finset.sum_filter, thm41WitnessS0_def, boolSupportFinset_def, Finset.sum_const, nsmul_one,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hval := vecWalshTransform_quadBent6 0
  simp only [Pi.zero_apply, zero_mul, add_zero, ZMod.val_zero, pow_zero, mul_one] at hval
  omega

private lemma thm41WitnessS0_connected :
    (SimpleGraph.addCayley (cubelikeSplitSet thm41WitnessS0 thm41WitnessS0)).Connected := by
  let Γ := SimpleGraph.addCayley (cubelikeSplitSet thm41WitnessS0 thm41WitnessS0)
  have hadj (u s : ZMod 2 × (Fin 6 → ZMod 2))
      (hs : s ∈ cubelikeSplitSet thm41WitnessS0 thm41WitnessS0) (hs0 : s ≠ 0) :
      Γ.Adj u (u + s) := by
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, add_sub_cancel_left,
      SimpleGraph.mem_addCayleyAdjSet_iff]
    exact ⟨Or.inl hs, hs0⟩
  have h0adj (y v : Fin 6 → ZMod 2) (hv : quadBent6 v = 1) (hv0 : v ≠ 0) :
      Γ.Adj (0, y) (0, y + v) := by
    simpa only [Prod.mk_add_mk, add_zero] using hadj (0, y) (0, v)
      ((mem_cubelikeSplitSet_iff _ _ _).mpr (Or.inl ⟨rfl, (mem_thm41WitnessS0_iff _).mpr hv⟩))
      fun h ↦ hv0 (congrArg Prod.snd h)
  have htrans (z : ZMod 2 × (Fin 6 → ZMod 2)) {a b : ZMod 2 × (Fin 6 → ZMod 2)}
      (hr : Γ.Reachable a b) : Γ.Reachable (z + a) (z + b) := by
    obtain ⟨w⟩ := hr; induction w with
    | nil => rfl
    | @cons u v _ huv _ ih =>
      refine (SimpleGraph.Adj.reachable ?_).trans ih
      rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet] at huv ⊢
      simpa [add_sub_add_left_eq_sub] using huv
  have h0single (i : Fin 6) : Γ.Reachable (0, 0) (0, Pi.single i (1 : ZMod 2)) := by
    have step (i : Fin 6) (v w : Fin 6 → ZMod 2) (hv : quadBent6 v = 1) (hv0 : v ≠ 0)
        (hw : quadBent6 w = 1) (hw0 : w ≠ 0) (hvw : v + w = Pi.single i 1) :
        Γ.Reachable (0, 0) (0, Pi.single i (1 : ZMod 2)) := by
      have h1 := (h0adj 0 v hv hv0).reachable
      have h2 := (h0adj v w hw hw0).reachable
      rw [zero_add] at h1; rw [hvw] at h2; exact h1.trans h2
    fin_cases i
    · refine step 0 ![0, 0, 1, 1, 0, 0] ![1, 0, 1, 1, 0, 0] (by decide) (by decide) (by decide)
        (by decide) (by ext j; fin_cases j <;> decide)
    · refine step 1 ![0, 0, 1, 1, 0, 0] ![0, 1, 1, 1, 0, 0] (by decide) (by decide) (by decide)
        (by decide) (by ext j; fin_cases j <;> decide)
    · refine step 2 ![1, 1, 0, 0, 0, 0] ![1, 1, 1, 0, 0, 0] (by decide) (by decide) (by decide)
        (by decide) (by ext j; fin_cases j <;> decide)
    · refine step 3 ![1, 1, 0, 0, 0, 0] ![1, 1, 0, 1, 0, 0] (by decide) (by decide) (by decide)
        (by decide) (by ext j; fin_cases j <;> decide)
    · refine step 4 ![1, 1, 0, 0, 0, 0] ![1, 1, 0, 0, 1, 0] (by decide) (by decide) (by decide)
        (by decide) (by ext j; fin_cases j <;> decide)
    · refine step 5 ![1, 1, 0, 0, 0, 0] ![1, 1, 0, 0, 0, 1] (by decide) (by decide) (by decide)
        (by decide) (by ext j; fin_cases j <;> decide)
  have hreach0 (y : Fin 6 → ZMod 2) : Γ.Reachable (0, 0) (0, y) := by
    have hsum : ∀ t : Finset (Fin 6),
        Γ.Reachable (0, 0) (0, ∑ i ∈ t, (y i).val • Pi.single i (1 : ZMod 2)) := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hit ih =>
        rw [Finset.sum_insert hit]
        rcases zmod2_eq_zero_or_one (y i) with hy0 | hy1
        · simpa [hy0] using ih
        · simp only [hy1, ZMod.val_one, one_smul]
          exact (h0single i).trans (by
            simpa only [Prod.mk_add_mk, add_zero] using htrans (0, Pi.single i 1) ih)
    have hy_eq : y = ∑ i : Fin 6, (y i).val • Pi.single i (1 : ZMod 2) := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      rcases zmod2_eq_zero_or_one (y j) with hj | hj <;> simp [hj]
    exact hy_eq ▸ hsum Finset.univ
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨(0, 0), fun ⟨x, y⟩ ↦ ?_⟩
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact hreach0 y
  · exact (hadj (0, 0) (1, 0) ((mem_cubelikeSplitSet_iff _ _ _).mpr (Or.inr (Or.inr rfl)))
      (fun h ↦ one_ne_zero (congrArg Prod.fst h))).reachable.trans
      (by simpa only [Prod.mk_add_mk, add_zero, zero_add] using htrans (1, 0) (hreach0 y))

/-- Connected split-cubelike non-vacuity witness on `ZMod 2 × (Fin 6 → ZMod 2)` with
`S₀ = S₁ = thm41WitnessS0` (`|S₀| = 28`, `8 ≤ spectralGcd`, connected, and proper
`(√2 / 2, i √2 / 2)`-fractional revival at `t = π / 4`). -/
theorem thm41_connected_witness :
    (0 : Fin 6 → ZMod 2) ∉ thm41WitnessS0 ∧
      thm41WitnessS0.card = 28 ∧
      (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((thm41WitnessS0.card : ℤ) + (thm41WitnessS0.card : ℤ)) ∧
      (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((thm41WitnessS0.card : ℤ) - (thm41WitnessS0.card : ℤ)) ∧
      8 ≤ spectralGcd (cubelikeSplitSet thm41WitnessS0 thm41WitnessS0) (1, 0) ∧
      (SimpleGraph.addCayley (cubelikeSplitSet thm41WitnessS0 thm41WitnessS0)).Connected ∧
      HasProperFractionalRevivalAt
        (SimpleGraph.addCayley (cubelikeSplitSet thm41WitnessS0 thm41WitnessS0))
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ))
        (0, 0) (1, 0) (Real.pi / 4) := by
  have h0 : (0 : Fin 6 → ZMod 2) ∉ thm41WitnessS0 := by simp [mem_thm41WitnessS0_iff]
  have hcard : thm41WitnessS0.card = 28 := thm41WitnessS0_card
  have hm_add :
      (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((thm41WitnessS0.card : ℤ) + (thm41WitnessS0.card : ℤ)) :=
    (pow_dvd_iff_le_emultiplicity (k := 3)).mp ⟨7, by rw [hcard]; norm_num⟩
  have hm_sub :
      (3 : ℕ∞) ≤ emultiplicity (2 : ℤ) ((thm41WitnessS0.card : ℤ) - (thm41WitnessS0.card : ℤ)) :=
    (pow_dvd_iff_le_emultiplicity (k := 3)).mp (by rw [hcard, sub_self]; exact dvd_zero _)
  have hConn := thm41WitnessS0_connected
  have hM : 8 ≤ spectralGcd (cubelikeSplitSet thm41WitnessS0 thm41WitnessS0) (1, 0) := by
    set S := cubelikeSplitSet thm41WitnessS0 thm41WitnessS0
    have hpos := (spectralGcd_pos_and_dvd_card_of_connected
      (isIntegral_addCayley_of_two_nsmul prod_zmod2_vec_two_nsmul S) hConn
      (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          decide) (addOrderOf_one_zero_prod_vec 6)).1
    have hM1 : spectralGcd1 S (1, 0) = 0 := by
      have heig1 : ∀ χ ∈ charFinset1 ((1, 0) : ZMod 2 × (Fin 6 → ZMod 2)),
          intCayleyEig S χ = -1 := fun χ hχ ↦ intCayleyEig_eq_of_coe_eq (Complex.ofReal_injective <|
        by rw [ofReal_addCayleyAdjEig_cubelikeSplitSet h0 h0 χ, (mem_charFinset1_iff _ χ).mp hχ]
           push_cast; ring)
      rw [spectralGcd1_eq_gcd_of_mem _ (fstSignAddChar_mem_charFinset1 6),
        Finset.gcd_eq_zero_iff.mpr fun χ hχ ↦ by
          rw [heig1 _ (fstSignAddChar_mem_charFinset1 6), heig1 χ hχ]; rfl]
    have hsum_vec {a : Fin 6 → ZMod 2} (ha : a ≠ 0) :
        (∑ s ∈ thm41WitnessS0, vecAddChar a s) =
          ((-(vecWalshTransform quadBent6 a : ℝ) / 2 : ℝ) : ℂ) := by
      have hTs : ∀ s ∈ boolSupportFinset quadBent6, -s ∈ boolSupportFinset quadBent6 :=
        fun s hs ↦ by simpa [funext fun i ↦ zmod2_neg_eq_self (s i)] using hs
      have h41 := (addCayleyAdjEig_boolSupportSet_vec (f := quadBent6) (by simp)).2 ha
      rw [← Complex.ofReal_inj, ← coe_boolSupportFinset,
        SimpleGraph.ofReal_addCayleyAdjEig_finset hTs (by simp), ← thm41WitnessS0_def] at h41
      exact h41
    have hdvd8 : 8 ∣ spectralGcd0 S (1, 0) := by
      rw [spectralGcd0_def, cayleyDeg_cubelikeSplitSet h0 h0, hcard]
      refine Finset.dvd_gcd fun χ hχ ↦ ?_
      obtain ⟨_, a, -, ha⟩ := addChar_zmod2_vec_eq χ
      have hsum_s : (∑ s ∈ thm41WitnessS0, χ (0, s)) = ∑ s ∈ thm41WitnessS0, vecAddChar a s :=
        Finset.sum_congr rfl fun s _ ↦ ha s
      by_cases ha0 : a = 0
      · subst ha0
        have he57 : intCayleyEig S χ = 57 := intCayleyEig_eq_of_coe_eq (Complex.ofReal_injective <|
          by rw [ofReal_addCayleyAdjEig_cubelikeSplitSet h0 h0 χ,
               (mem_charFinset0_iff _ χ).mp hχ, one_mul, hsum_s]
             simp [hcard]; norm_num)
        rw [he57]; norm_num
      · have hew : intCayleyEig S χ = 1 - vecWalshTransform quadBent6 a :=
          intCayleyEig_eq_of_coe_eq (Complex.ofReal_injective <| by
            rw [ofReal_addCayleyAdjEig_cubelikeSplitSet h0 h0 χ,
              (mem_charFinset0_iff _ χ).mp hχ, one_mul, hsum_s, hsum_vec ha0]
            push_cast; ring)
        rw [hew, vecWalshTransform_quadBent6]
        exact Int.natCast_dvd.mp ⟨7 + (-1 : ℤ) ^ (a 0 * a 1 + a 2 * a 3 + a 4 * a 5).val, by ring⟩
    rw [spectralGcd_def, hM1, Nat.gcd_zero_right] at hpos ⊢
    exact Nat.le_of_dvd hpos hdvd8
  exact ⟨h0, hcard, hm_add, hm_sub, hM, hConn, by
    simpa using thm41_hasProperFractionalRevivalAt h0 h0 hm_add hm_sub hM (0, 0)⟩

end Theorem41Witness

end Papers.arxiv_2208_05107

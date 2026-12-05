module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v1),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09805.MainTheorem

/-!
# Worked Examples from Section 2.1 and Section 5

Formal verification of the concrete examples in `arXiv:2202.09805v1`:

* `not_isTorsionTree_two_three` and `mahlerCycle_two_three`: non-torsion Mahler tree
  `\tau(2)` for `p = 3` (`eg:trees`, Section 2.1).
* `example_summable_eq_mahlerDelta` and `example_summable_isMahlerSummable`: worked non-torsion
  summable rational function (`EG:summable`, Section 5).
* `example_nonsummable_torsionResidue_ne_zero` and
  `example_nonsummable_not_isMahlerSummable`: worked torsion non-summable rational function
  `f(x) = 1 / (x^6 + 1)` for `p = 3` (`EG:nonsummable`, Section 5).
-/

@[expose] public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc LaurentPolynomial

section WorkedExamples

variable {K : Type*} [Field K] [CharZero K]

/-- **Example `eg:trees` (non-torsion tree `\tau(2)` for `p = 3`)**: over a field of
characteristic zero, the Mahler tree `\tau(2)` is non-torsion, its Mahler cycle
`\mathcal{C}(\tau(2))` is empty, and its cycle length is `e(\tau(2)) = 0`. -/
theorem not_isTorsionTree_two_three :
    ¬ IsTorsionTree (mahlerTreeOf 3 (by omega) (Units.mk0 (2 : K) (by norm_num))) := by
  rw [isTorsionTree_mahlerTreeOf_iff, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn_pos, hn⟩
  have hval : ((2 : K) ^ n) = 1 := by
    have hv := congrArg Units.val hn
    simpa [Units.val_pow_eq_pow_val] using hv
  have hnat : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by simpa using hval
  have heq : 2 ^ n = 1 := Nat.cast_injective hnat
  have hge2 : 2 ≤ 2 ^ n :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn_pos)
  omega

theorem mahlerCycle_two_three :
    mahlerCycle (mahlerTreeOf 3 (by omega) (Units.mk0 (2 : K) (by norm_num))) = ∅ :=
  (mahlerCycle_eq_empty_iff (by omega) _).mpr not_isTorsionTree_two_three

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
/-- **Example `EG:summable` (`arXiv:2202.09805v1`, Section 5)**: for `p = 3` and `γ^3 = 2`, the
rational function `f = -(x - 2)^{-2} + ∑_{i=0}^2 (\zeta_3^{2i}/(18 γ) (x - \zeta_3^i γ)^{-2} -
\zeta_3^i/(9 γ^2) (x - \zeta_3^i γ)^{-1})` satisfies `f = Δ((x - 2)^{-2})`, has zero Mahler
discrete residues everywhere, and is Mahler summable. -/
theorem example_summable_eq_mahlerDelta (sys : CompatibleRootsOfUnity K 3)
    {γ : Kˣ} (hγ : (γ : K) ^ 3 = 2) :
    let u₂ : Kˣ := Units.mk0 (2 : K) (by norm_num)
    let f : RatFunc K :=
      RatFunc.C (-1 : K) * (RatFunc.X - RatFunc.C (u₂ : K))⁻¹ ^ 2 +
        ∑ i ∈ Finset.range 3,
          (RatFunc.C (((sys.root 1) ^ (2 * i)) / (18 * (γ : K))) *
              (RatFunc.X - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ 2 +
            RatFunc.C (-((sys.root 1) ^ i) / (9 * (γ : K) ^ 2)) *
              (RatFunc.X - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ 1)
    f = mahlerDelta 3 (by omega) ((RatFunc.X - RatFunc.C (u₂ : K))⁻¹ ^ 2) := by
  dsimp only
  have hp1 : 1 ≤ 3 := by omega
  have hγ_pow3 : γ ^ 3 = Units.mk0 (2 : K) (by norm_num) := Units.ext hγ
  have hγ_ne : (γ : K) ≠ 0 := γ.ne_zero
  have hzeta3 : (sys.root 1) ^ 3 = 1 := by simpa using sys.root_pow_prime_pow_self 1
  have hzeta_ne : sys.root 1 ≠ 0 := sys.root_ne_zero hp1 1
  rw [mahlerDelta_apply, mahlerOp_inv_sub_pow_inv_eq (by omega) sys (by omega) hγ_pow3]
  have hicc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hicc2, Finset.sum_pair (by decide), sub_eq_add_neg, sub_eq_add_neg]
  have hsum_eq :
      (∑ i ∈ Finset.range 3,
        (RatFunc.C (((sys.root 1) ^ (2 * i)) / (18 * (γ : K))) *
            (RatFunc.X - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ 2 +
          RatFunc.C (-((sys.root 1) ^ i) / (9 * (γ : K) ^ 2)) *
            (RatFunc.X - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ 1)) =
      (∑ i ∈ Finset.range 3,
        RatFunc.C (mahlerCoeff 3 2 1 ((sys.rootUnit hp1 1) ^ i * γ)) *
          (RatFunc.X - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ 1) +
      (∑ i ∈ Finset.range 3,
        RatFunc.C (mahlerCoeff 3 2 2 ((sys.rootUnit hp1 1) ^ i * γ)) *
          (RatFunc.X - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm]
    have hV2 :
        mahlerCoeff 3 2 2 ((sys.rootUnit hp1 1) ^ i * γ) =
          ((sys.root 1) ^ (2 * i)) / (18 * (γ : K)) := by
      rw [mahlerCoeff_self (p := 3) (m := 2) hp1 (by omega), Units.val_mul,
        Units.val_pow_eq_pow_val, CompatibleRootsOfUnity.coe_rootUnit, mul_zpow]
      norm_num
      have hz_pow : (((sys.root 1) ^ i) ^ 4)⁻¹ = (sys.root 1) ^ (2 * i) := by
        refine inv_eq_of_mul_eq_one_right ?_
        calc ((sys.root 1) ^ i) ^ 4 * (sys.root 1) ^ (2 * i)
            = ((sys.root 1) ^ 3) ^ (2 * i) := by ring
          _ = 1 := by rw [hzeta3, one_pow]
      have hg_pow : ((γ : K) ^ 4)⁻¹ = (2 * (γ : K))⁻¹ := by
        congr 1
        calc (γ : K) ^ 4 = (γ : K) ^ 3 * (γ : K) := by ring
          _ = 2 * (γ : K) := by rw [hγ]
      rw [hz_pow, hg_pow, div_eq_mul_inv]
      norm_num
      ring
    have hV1 :
        mahlerCoeff 3 2 1 ((sys.rootUnit hp1 1) ^ i * γ) =
          -((sys.root 1) ^ i) / (9 * (γ : K) ^ 2) := by
      rw [mahlerCoeff_eq_universal_mul, universalMahlerCoeff_three_two_one,
        Units.val_mul, Units.val_pow_eq_pow_val, CompatibleRootsOfUnity.coe_rootUnit, mul_zpow]
      norm_num
      have hz_pow : (((sys.root 1) ^ i) ^ 5)⁻¹ = (sys.root 1) ^ i := by
        refine inv_eq_of_mul_eq_one_right ?_
        calc ((sys.root 1) ^ i) ^ 5 * (sys.root 1) ^ i
            = ((sys.root 1) ^ 3) ^ (2 * i) := by ring
          _ = 1 := by rw [hzeta3, one_pow]
      have hg_pow : ((γ : K) ^ 5)⁻¹ = (2 * (γ : K) ^ 2)⁻¹ := by
        congr 1
        calc (γ : K) ^ 5 = (γ : K) ^ 3 * (γ : K) ^ 2 := by ring
          _ = 2 * (γ : K) ^ 2 := by rw [hγ]
      rw [hz_pow, hg_pow, div_eq_mul_inv]
      norm_num
      ring
    rw [hV2, hV1]
  rw [hsum_eq, add_comm]
  congr 1
  simp

theorem example_summable_isMahlerSummable (sys : CompatibleRootsOfUnity K 3)
    {γ : Kˣ} (hγ : (γ : K) ^ 3 = 2) :
    let u₂ : Kˣ := Units.mk0 (2 : K) (by norm_num)
    let f : RatFunc K :=
      RatFunc.C (-1 : K) * (RatFunc.X - RatFunc.C (u₂ : K))⁻¹ ^ 2 +
        ∑ i ∈ Finset.range 3,
          (RatFunc.C (((sys.root 1) ^ (2 * i)) / (18 * (γ : K))) *
              (RatFunc.X - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ 2 +
            RatFunc.C (-((sys.root 1) ^ i) / (9 * (γ : K) ^ 2)) *
              (RatFunc.X - RatFunc.C ((sys.root 1) ^ i * (γ : K)))⁻¹ ^ 1)
    IsMahlerSummable 3 (by omega) f ∧
      ∀ (τ : MahlerTree K 3 (by omega)) (k : ℕ), treeResidue sys (by omega) f τ k = 0 := by
  intro u₂ f
  have hsumm : IsMahlerSummable 3 (by omega) f :=
    ⟨(RatFunc.X - RatFunc.C (u₂ : K))⁻¹ ^ 2,
      (example_summable_eq_mahlerDelta sys hγ).symm⟩
  exact ⟨hsumm, ((isMahlerSummable_iff_residues_eq_zero sys (by omega) f).mp hsumm).2⟩

/-- **Example `EG:nonsummable` (`arXiv:2202.09805v1`, Section 5)**: for `p = 3` and a primitive
`4`-th root of unity `ζ₄ : Kˣ`, the rational function `f(x) = 1 / (x^6 + 1)` has non-zero
torsion Mahler discrete residue `dres(f, τ(ζ₄), 1)_{ζ₃ ζ₄} = (1 / 4) ζ₃ ζ₄^3 ≠ 0`, and hence is
not Mahler summable. -/
theorem example_nonsummable_torsionResidue_ne_zero (sys : CompatibleRootsOfUnity K 3)
    {ζ₄ : Kˣ} (hζ₄ : IsPrimitiveRoot ζ₄ 4) :
    let τ := mahlerTreeOf 3 (by omega) ζ₄
    let f : RatFunc K := ((RatFunc.X : RatFunc K) ^ 6 + 1)⁻¹
    torsionResidue sys (by omega) f τ 1 (sys.rootUnit (by omega) 1 * ζ₄) =
        (1 / 4 : K) * (sys.root 1 * (ζ₄ : K) ^ 3) ∧
      torsionResidue sys (by omega) f τ 1 ≠ 0 := by
  classical
  have hp1 : 1 ≤ 3 := by omega
  set τ := mahlerTreeOf 3 hp1 ζ₄
  set f : RatFunc K := ((RatFunc.X : RatFunc K) ^ 6 + 1)⁻¹
  have he : cycleLength τ = 2 := cycleLength_mahlerTreeOf_primitiveRoot_four hζ₄
  have hne_e : NeZero (cycleLength τ) := ⟨by omega⟩
  have hne_p1 : NeZero (3 ^ 1) := ⟨by decide⟩
  have hζ₄_mem : ζ₄ ∈ mahlerCycle τ := mem_mahlerCycle_mahlerTreeOf_primitiveRoot_four hζ₄
  have htor : IsTorsionTree τ :=
    (isTorsionTree_iff_exists τ).mpr ⟨ζ₄, rfl, hζ₄.isOfFinOrder (by omega)⟩
  have hz3_prim : IsPrimitiveRoot (sys.root 1) 3 := by simpa using sys.isPrimitiveRoot 1
  have hz3_pow3 : (sys.root 1) ^ 3 = 1 := hz3_prim.pow_eq_one
  have hz3_ne1 : sys.root 1 ≠ 1 := hz3_prim.ne_one (by omega)
  have hz3_sum : (sys.root 1) ^ 2 + sys.root 1 + 1 = 0 := by
    have hfac : (sys.root 1 - 1) * ((sys.root 1) ^ 2 + sys.root 1 + 1) = 0 := by
      calc (sys.root 1 - 1) * ((sys.root 1) ^ 2 + sys.root 1 + 1)
          = (sys.root 1) ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hz3_pow3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz3_ne1)
  have hz4_pow4 : (ζ₄ : K) ^ 4 = 1 := by
    have hv := congrArg Units.val hζ₄.pow_eq_one
    simpa [Units.val_pow_eq_pow_val] using hv
  have hz4_ne1 : (ζ₄ : K) ≠ 1 := by
    intro h1
    exact hζ₄.ne_one (by omega) (Units.ext h1)
  have hz4_sq_ne1 : (ζ₄ : K) ^ 2 ≠ 1 := by
    intro h2
    have h2u : ζ₄ ^ 2 = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h2)
    exact hζ₄.pow_ne_one_of_pos_of_lt (by omega) (by omega) h2u
  have hz4_sq : (ζ₄ : K) ^ 2 = -1 := by
    have hfac : ((ζ₄ : K) ^ 2 - 1) * ((ζ₄ : K) ^ 2 + 1) = 0 := by
      calc ((ζ₄ : K) ^ 2 - 1) * ((ζ₄ : K) ^ 2 + 1) = (ζ₄ : K) ^ 4 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hz4_pow4
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz4_sq_ne1))
  let ζ₃u : Kˣ := sys.rootUnit hp1 1
  let u₀ : Kˣ := ζ₄
  let u₁ : Kˣ := ζ₄ ^ 3
  let u₂ : Kˣ := ζ₃u * ζ₄
  let u₃ : Kˣ := ζ₃u * ζ₄ ^ 3
  let u₄ : Kˣ := ζ₃u ^ 2 * ζ₄
  let u₅ : Kˣ := ζ₃u ^ 2 * ζ₄ ^ 3
  have hu_pow3 : ∀ u ∈ ({u₀, u₁, u₂, u₃, u₄, u₅} : Finset Kˣ), u ^ 3 ∈ mahlerCycle τ := by
    have hcyc_eq := mahlerCycle_mahlerTreeOf_primitiveRoot_four hζ₄
    intro u hu
    rw [hcyc_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · right; ext; simp only [Units.val_pow_eq_pow_val]
    · left; ext; simp only [Units.val_pow_eq_pow_val]
      calc ((ζ₄ : K) ^ 3) ^ 3 = (ζ₄ : K) ^ 4 * (ζ₄ : K) ^ 4 * (ζ₄ : K) := by ring
        _ = (ζ₄ : K) := by rw [hz4_pow4]; ring
    · right; ext
      simp only [u₂, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
        CompatibleRootsOfUnity.coe_rootUnit]
      rw [mul_pow, hz3_pow3, one_mul]
    · left; ext
      simp only [u₃, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
        CompatibleRootsOfUnity.coe_rootUnit]
      rw [mul_pow, hz3_pow3, one_mul]
      calc ((ζ₄ : K) ^ 3) ^ 3 = (ζ₄ : K) ^ 4 * (ζ₄ : K) ^ 4 * (ζ₄ : K) := by ring
        _ = (ζ₄ : K) := by rw [hz4_pow4]; ring
    · right; ext
      simp only [u₄, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
        CompatibleRootsOfUnity.coe_rootUnit]
      rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hz3_pow3, one_pow, one_mul]
    · left; ext
      simp only [u₅, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
        CompatibleRootsOfUnity.coe_rootUnit]
      rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hz3_pow3, one_pow, one_mul]
      calc ((ζ₄ : K) ^ 3) ^ 3 = (ζ₄ : K) ^ 4 * (ζ₄ : K) ^ 4 * (ζ₄ : K) := by ring
        _ = (ζ₄ : K) := by rw [hz4_pow4]; ring
  have h01 : u₀ ≠ u₁ := by
    intro h; apply hz4_sq_ne1
    have hv := congrArg Units.val h
    simp only [u₀, u₁, Units.val_pow_eq_pow_val] at hv
    have hmul : (ζ₄ : K) ^ 2 * (ζ₄ : K) = 1 * (ζ₄ : K) := by
      calc (ζ₄ : K) ^ 2 * (ζ₄ : K) = (ζ₄ : K) ^ 3 := by ring
        _ = (ζ₄ : K) := hv.symm
        _ = 1 * (ζ₄ : K) := (one_mul _).symm
    exact mul_right_cancel₀ ζ₄.ne_zero hmul
  have hz3_sq_ne1 : (sys.root 1) ^ 2 ≠ 1 := fun h ↦
    hz3_prim.pow_ne_one_of_pos_of_lt (by omega) (by omega) h
  have hz3_sq_ne : (sys.root 1) ^ 2 ≠ sys.root 1 := by
    intro h; apply hz3_ne1
    have hmul : (sys.root 1) * (sys.root 1) = 1 * (sys.root 1) := by
      calc (sys.root 1) * (sys.root 1) = (sys.root 1) ^ 2 := by ring
        _ = sys.root 1 := h
        _ = 1 * (sys.root 1) := (one_mul _).symm
    exact mul_right_cancel₀ (sys.root_ne_zero hp1 1) hmul
  have hc_pow3 : ∀ a b : Kˣ, a ^ 3 ≠ b ^ 3 → a ≠ b := fun a b h hab ↦ h (by rw [hab])
  have hpow_vals :
      u₀ ^ 3 = ζ₄ ^ 3 ∧ u₁ ^ 3 = ζ₄ ∧ u₂ ^ 3 = ζ₄ ^ 3 ∧ u₃ ^ 3 = ζ₄ ∧
      u₄ ^ 3 = ζ₄ ^ 3 ∧ u₅ ^ 3 = ζ₄ := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · ext; simp only [u₁, Units.val_pow_eq_pow_val]
      calc ((ζ₄ : K) ^ 3) ^ 3 = (ζ₄ : K) ^ 4 * (ζ₄ : K) ^ 4 * (ζ₄ : K) := by ring
        _ = (ζ₄ : K) := by rw [hz4_pow4]; ring
    · ext
      simp only [u₂, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
        CompatibleRootsOfUnity.coe_rootUnit]
      rw [mul_pow, hz3_pow3, one_mul]
    · ext
      simp only [u₃, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
        CompatibleRootsOfUnity.coe_rootUnit]
      rw [mul_pow, hz3_pow3, one_mul]
      calc ((ζ₄ : K) ^ 3) ^ 3 = (ζ₄ : K) ^ 4 * (ζ₄ : K) ^ 4 * (ζ₄ : K) := by ring
        _ = (ζ₄ : K) := by rw [hz4_pow4]; ring
    · ext
      simp only [u₄, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
        CompatibleRootsOfUnity.coe_rootUnit]
      rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hz3_pow3, one_pow, one_mul]
    · ext
      simp only [u₅, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
        CompatibleRootsOfUnity.coe_rootUnit]
      rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hz3_pow3, one_pow, one_mul]
      calc ((ζ₄ : K) ^ 3) ^ 3 = (ζ₄ : K) ^ 4 * (ζ₄ : K) ^ 4 * (ζ₄ : K) := by ring
        _ = (ζ₄ : K) := by rw [hz4_pow4]; ring
  have h02 : u₀ ≠ u₂ := fun h ↦ hz3_ne1 (by
    have hv := congrArg Units.val h
    simp only [u₀, u₂, ζ₃u, Units.val_mul, CompatibleRootsOfUnity.coe_rootUnit] at hv
    exact mul_right_cancel₀ ζ₄.ne_zero ((one_mul _).trans hv).symm)
  have h03 : u₀ ≠ u₃ := hc_pow3 u₀ u₃ (by rw [hpow_vals.1, hpow_vals.2.2.2.1]; exact h01.symm)
  have h04 : u₀ ≠ u₄ := fun h ↦ hz3_sq_ne1 (by
    have hv := congrArg Units.val h
    simp only [u₀, u₄, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
      CompatibleRootsOfUnity.coe_rootUnit] at hv
    exact mul_right_cancel₀ ζ₄.ne_zero ((one_mul _).trans hv).symm)
  have h05 : u₀ ≠ u₅ := hc_pow3 u₀ u₅ (by rw [hpow_vals.1, hpow_vals.2.2.2.2.2]; exact h01.symm)
  have h12 : u₁ ≠ u₂ := hc_pow3 u₁ u₂ (by rw [hpow_vals.2.1, hpow_vals.2.2.1]; exact h01)
  have h13 : u₁ ≠ u₃ := fun h ↦ hz3_ne1 (by
    have hv := congrArg Units.val h
    simp only [u₁, u₃, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
      CompatibleRootsOfUnity.coe_rootUnit] at hv
    exact mul_right_cancel₀ (pow_ne_zero 3 ζ₄.ne_zero) ((one_mul _).trans hv).symm)
  have h14 : u₁ ≠ u₄ := hc_pow3 u₁ u₄ (by rw [hpow_vals.2.1, hpow_vals.2.2.2.2.1]; exact h01)
  have h15 : u₁ ≠ u₅ := fun h ↦ hz3_sq_ne1 (by
    have hv := congrArg Units.val h
    simp only [u₁, u₅, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
      CompatibleRootsOfUnity.coe_rootUnit] at hv
    exact mul_right_cancel₀ (pow_ne_zero 3 ζ₄.ne_zero) ((one_mul _).trans hv).symm)
  have h23 : u₂ ≠ u₃ := hc_pow3 u₂ u₃ (by rw [hpow_vals.2.2.1, hpow_vals.2.2.2.1]; exact h01.symm)
  have h24 : u₂ ≠ u₄ := fun h ↦ hz3_sq_ne (by
    have hv := congrArg Units.val h
    simp only [u₂, u₄, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
      CompatibleRootsOfUnity.coe_rootUnit] at hv
    exact (mul_right_cancel₀ ζ₄.ne_zero hv).symm)
  have h25 : u₂ ≠ u₅ := hc_pow3 u₂ u₅ (by rw [hpow_vals.2.2.1, hpow_vals.2.2.2.2.2]; exact h01.symm)
  have h34 : u₃ ≠ u₄ :=
    hc_pow3 u₃ u₄ (by rw [hpow_vals.2.2.2.1, hpow_vals.2.2.2.2.1]; exact h01)
  have h35 : u₃ ≠ u₅ := fun h ↦ hz3_sq_ne (by
    have hv := congrArg Units.val h
    simp only [u₃, u₅, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
      CompatibleRootsOfUnity.coe_rootUnit] at hv
    exact (mul_right_cancel₀ (pow_ne_zero 3 ζ₄.ne_zero) hv).symm)
  have h45 : u₄ ≠ u₅ :=
    hc_pow3 u₄ u₅ (by rw [hpow_vals.2.2.2.2.1, hpow_vals.2.2.2.2.2]; exact h01.symm)
  have h0 : u₀ ∉ ({u₁, u₂, u₃, u₄, u₅} : Finset Kˣ) := by simp [h01, h02, h03, h04, h05]
  have h1 : u₁ ∉ ({u₂, u₃, u₄, u₅} : Finset Kˣ) := by simp [h12, h13, h14, h15]
  have h2 : u₂ ∉ ({u₃, u₄, u₅} : Finset Kˣ) := by simp [h23, h24, h25]
  have h3 : u₃ ∉ ({u₄, u₅} : Finset Kˣ) := by simp [h34, h35]
  have h4 : u₄ ∉ ({u₅} : Finset Kˣ) := by simp [h45]
  let S : Finset Kˣ := {u₀, u₁, u₂, u₃, u₄, u₅}
  have hf_pf :
      f = ∑ u ∈ S, ∑ k ∈ Finset.Icc 1 1,
        RatFunc.C (-(u : K) / 6) * (RatFunc.X - RatFunc.C (u : K))⁻¹ ^ k := by
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
    have hsum_expand :
        (∑ u ∈ S, RatFunc.C (-(u : K) / 6) * (RatFunc.X - RatFunc.C (u : K))⁻¹) =
          RatFunc.C (-(u₀ : K) / 6) * (RatFunc.X - RatFunc.C (u₀ : K))⁻¹ +
          RatFunc.C (-(u₁ : K) / 6) * (RatFunc.X - RatFunc.C (u₁ : K))⁻¹ +
          RatFunc.C (-(u₂ : K) / 6) * (RatFunc.X - RatFunc.C (u₂ : K))⁻¹ +
          RatFunc.C (-(u₃ : K) / 6) * (RatFunc.X - RatFunc.C (u₃ : K))⁻¹ +
          RatFunc.C (-(u₄ : K) / 6) * (RatFunc.X - RatFunc.C (u₄ : K))⁻¹ +
          RatFunc.C (-(u₅ : K) / 6) * (RatFunc.X - RatFunc.C (u₅ : K))⁻¹ := by
      simp only [S, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
        Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_singleton]
      ring
    rw [hsum_expand]
    have hX_sub_ne : ∀ u : Kˣ, (RatFunc.X - RatFunc.C (u : K) : RatFunc K) ≠ 0 := fun u h ↦ by
      have h1 : (RatFunc.X : RatFunc K) = RatFunc.C (u : K) := sub_eq_zero.mp h
      have hpoly : (Polynomial.X : K[X]) = Polynomial.C (u : K) :=
        RatFunc.algebraMap_injective K
          (by simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h1)
      have hdeg := congrArg Polynomial.natDegree hpoly
      simp at hdeg
    have hX6_ne : ((RatFunc.X : RatFunc K) ^ 6 + 1) ≠ 0 := by
      intro h
      have hpoly : (Polynomial.X : K[X]) ^ 6 + 1 = 0 :=
        RatFunc.algebraMap_injective K (by simpa [RatFunc.algebraMap_X] using h)
      have hdeg := congrArg Polynomial.natDegree hpoly
      simp at hdeg
    have hquad : ∀ ω : K,
        (Polynomial.X - Polynomial.C (ω * (ζ₄ : K))) *
            (Polynomial.X - Polynomial.C (ω * (ζ₄ : K) ^ 3)) =
          Polynomial.X ^ 2 + Polynomial.C (ω ^ 2) := by
      intro ω
      have h1 : Polynomial.C (ω * (ζ₄ : K)) + Polynomial.C (ω * (ζ₄ : K) ^ 3) = 0 := by
        rw [← map_add]
        have hz : ω * (ζ₄ : K) + ω * (ζ₄ : K) ^ 3 = 0 := by
          calc ω * (ζ₄ : K) + ω * (ζ₄ : K) ^ 3
              = ω * (ζ₄ : K) * (1 + (ζ₄ : K) ^ 2) := by ring
            _ = ω * (ζ₄ : K) * (1 + -1) := by rw [hz4_sq]
            _ = 0 := by ring
        rw [hz, map_zero]
      have h2 : Polynomial.C (ω * (ζ₄ : K)) * Polynomial.C (ω * (ζ₄ : K) ^ 3) =
          Polynomial.C (ω ^ 2) := by
        rw [← map_mul]
        have hz : (ω * (ζ₄ : K)) * (ω * (ζ₄ : K) ^ 3) = ω ^ 2 := by
          calc (ω * (ζ₄ : K)) * (ω * (ζ₄ : K) ^ 3) = ω ^ 2 * (ζ₄ : K) ^ 4 := by ring
            _ = ω ^ 2 * 1 := by rw [hz4_pow4]
            _ = ω ^ 2 := mul_one _
        rw [hz]
      calc (Polynomial.X - Polynomial.C (ω * (ζ₄ : K))) *
            (Polynomial.X - Polynomial.C (ω * (ζ₄ : K) ^ 3))
          = Polynomial.X ^ 2 -
              (Polynomial.C (ω * (ζ₄ : K)) + Polynomial.C (ω * (ζ₄ : K) ^ 3)) * Polynomial.X +
              Polynomial.C (ω * (ζ₄ : K)) * Polynomial.C (ω * (ζ₄ : K) ^ 3) := by ring
        _ = Polynomial.X ^ 2 + Polynomial.C (ω ^ 2) := by rw [h1, h2]; ring
    have h01' :
        (Polynomial.X - Polynomial.C (u₀ : K)) * (Polynomial.X - Polynomial.C (u₁ : K)) =
          Polynomial.X ^ 2 + 1 := by
      simpa [u₀, u₁] using hquad 1
    have h23' :
        (Polynomial.X - Polynomial.C (u₂ : K)) * (Polynomial.X - Polynomial.C (u₃ : K)) =
          Polynomial.X ^ 2 + Polynomial.C ((sys.root 1) ^ 2) := by
      simpa [u₂, u₃, ζ₃u] using hquad (sys.root 1)
    have h45' :
        (Polynomial.X - Polynomial.C (u₄ : K)) * (Polynomial.X - Polynomial.C (u₅ : K)) =
          Polynomial.X ^ 2 + Polynomial.C (sys.root 1) := by
      have h := hquad ((sys.root 1) ^ 2)
      have h4pow : ((sys.root 1) ^ 2) ^ 2 = sys.root 1 := by
        calc ((sys.root 1) ^ 2) ^ 2 = (sys.root 1) ^ 3 * sys.root 1 := by ring
          _ = sys.root 1 := by rw [hz3_pow3, one_mul]
      rw [h4pow] at h
      simpa [u₄, u₅, ζ₃u] using h
    have hprod_poly :
        ((Polynomial.X : K[X]) ^ 6 + 1) =
          (Polynomial.X - Polynomial.C (u₀ : K)) * (Polynomial.X - Polynomial.C (u₁ : K)) *
          (Polynomial.X - Polynomial.C (u₂ : K)) * (Polynomial.X - Polynomial.C (u₃ : K)) *
          (Polynomial.X - Polynomial.C (u₄ : K)) * (Polynomial.X - Polynomial.C (u₅ : K)) := by
      simp only [mul_assoc, h01', h23', h45']
      have hroot3 : Polynomial.C (sys.root 1) ^ 3 = 1 := by
        rw [← map_pow, hz3_pow3, map_one]
      have hroot_sum :
          Polynomial.C (sys.root 1) ^ 2 + Polynomial.C (sys.root 1) + 1 = 0 := by
        have h1 : (1 : K[X]) = Polynomial.C 1 := Polynomial.C_1.symm
        rw [h1, ← map_pow, ← map_add, ← map_add, hz3_sum, map_zero]
      rw [map_pow Polynomial.C (sys.root 1) 2]
      linear_combination -(Polynomial.X ^ 4 + Polynomial.X ^ 2) * hroot_sum -
        (Polynomial.X ^ 2 + 1) * hroot3
    have hprod_eq :
        ((RatFunc.X : RatFunc K) ^ 6 + 1) =
          (RatFunc.X - RatFunc.C (u₀ : K)) * (RatFunc.X - RatFunc.C (u₁ : K)) *
          (RatFunc.X - RatFunc.C (u₂ : K)) * (RatFunc.X - RatFunc.C (u₃ : K)) *
          (RatFunc.X - RatFunc.C (u₄ : K)) * (RatFunc.X - RatFunc.C (u₅ : K)) := by
      have hmap := congrArg (algebraMap K[X] (RatFunc K)) hprod_poly
      simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmap
    have hq01 :
        (RatFunc.X - RatFunc.C (u₀ : K)) * (RatFunc.X - RatFunc.C (u₁ : K)) =
          RatFunc.X ^ 2 + 1 := by
      have hmap := congrArg (algebraMap K[X] (RatFunc K)) h01'
      simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmap
    have hq23 :
        (RatFunc.X - RatFunc.C (u₂ : K)) * (RatFunc.X - RatFunc.C (u₃ : K)) =
          RatFunc.X ^ 2 + RatFunc.C ((sys.root 1) ^ 2) := by
      have hmap := congrArg (algebraMap K[X] (RatFunc K)) h23'
      simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmap
    have hq45 :
        (RatFunc.X - RatFunc.C (u₄ : K)) * (RatFunc.X - RatFunc.C (u₅ : K)) =
          RatFunc.X ^ 2 + RatFunc.C (sys.root 1) := by
      have hmap := congrArg (algebraMap K[X] (RatFunc K)) h45'
      simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmap
    have hpair : ∀ ω : K,
        RatFunc.C (-(ω * (ζ₄ : K)) / 6) * (RatFunc.X - RatFunc.C (ω * (ζ₄ : K) ^ 3)) +
          RatFunc.C (-(ω * (ζ₄ : K) ^ 3) / 6) * (RatFunc.X - RatFunc.C (ω * (ζ₄ : K))) =
        RatFunc.C (ω ^ 2 / 3) := by
      intro ω
      have hc1 : -(ω * (ζ₄ : K)) / 6 + -(ω * (ζ₄ : K) ^ 3) / 6 = 0 := by
        calc -(ω * (ζ₄ : K)) / 6 + -(ω * (ζ₄ : K) ^ 3) / 6
            = -(ω * (ζ₄ : K)) * (1 + (ζ₄ : K) ^ 2) / 6 := by ring
          _ = -(ω * (ζ₄ : K)) * (1 + -1) / 6 := by rw [hz4_sq]
          _ = 0 := by ring
      have hc0 :
          -(ω * (ζ₄ : K)) / 6 * -(ω * (ζ₄ : K) ^ 3) +
            -(ω * (ζ₄ : K) ^ 3) / 6 * -(ω * (ζ₄ : K)) = ω ^ 2 / 3 := by
        calc -(ω * (ζ₄ : K)) / 6 * -(ω * (ζ₄ : K) ^ 3) +
              -(ω * (ζ₄ : K) ^ 3) / 6 * -(ω * (ζ₄ : K))
            = ω ^ 2 * (ζ₄ : K) ^ 4 / 3 := by ring
          _ = ω ^ 2 * 1 / 3 := by rw [hz4_pow4]
          _ = ω ^ 2 / 3 := by ring
      calc RatFunc.C (-(ω * (ζ₄ : K)) / 6) * (RatFunc.X - RatFunc.C (ω * (ζ₄ : K) ^ 3)) +
            RatFunc.C (-(ω * (ζ₄ : K) ^ 3) / 6) * (RatFunc.X - RatFunc.C (ω * (ζ₄ : K)))
          = (RatFunc.C (-(ω * (ζ₄ : K)) / 6) + RatFunc.C (-(ω * (ζ₄ : K) ^ 3) / 6)) * RatFunc.X -
              (RatFunc.C (-(ω * (ζ₄ : K)) / 6) * RatFunc.C (ω * (ζ₄ : K) ^ 3) +
                RatFunc.C (-(ω * (ζ₄ : K) ^ 3) / 6) * RatFunc.C (ω * (ζ₄ : K))) := by ring
        _ = RatFunc.C (-(ω * (ζ₄ : K)) / 6 + -(ω * (ζ₄ : K) ^ 3) / 6) * RatFunc.X -
              RatFunc.C (-(ω * (ζ₄ : K)) / 6 * (ω * (ζ₄ : K) ^ 3) +
                -(ω * (ζ₄ : K) ^ 3) / 6 * (ω * (ζ₄ : K))) := by
            simp only [map_add, map_mul]
        _ = RatFunc.C (ω ^ 2 / 3) := by
            rw [hc1, map_zero, zero_mul, zero_sub, ← map_neg, ← hc0]
            congr 1
            ring
    have hp01 :
        RatFunc.C (-(u₀ : K) / 6) * (RatFunc.X - RatFunc.C (u₁ : K)) +
          RatFunc.C (-(u₁ : K) / 6) * (RatFunc.X - RatFunc.C (u₀ : K)) =
        RatFunc.C (1 / 3 : K) := by
      simpa [u₀, u₁] using hpair 1
    have hp23 :
        RatFunc.C (-(u₂ : K) / 6) * (RatFunc.X - RatFunc.C (u₃ : K)) +
          RatFunc.C (-(u₃ : K) / 6) * (RatFunc.X - RatFunc.C (u₂ : K)) =
        RatFunc.C ((sys.root 1) ^ 2 / 3) := by
      simpa [u₂, u₃, ζ₃u] using hpair (sys.root 1)
    have hp45 :
        RatFunc.C (-(u₄ : K) / 6) * (RatFunc.X - RatFunc.C (u₅ : K)) +
          RatFunc.C (-(u₅ : K) / 6) * (RatFunc.X - RatFunc.C (u₄ : K)) =
        RatFunc.C ((sys.root 1) / 3) := by
      have h := hpair ((sys.root 1) ^ 2)
      have h4pow : ((sys.root 1) ^ 2) ^ 2 = sys.root 1 := by
        calc ((sys.root 1) ^ 2) ^ 2 = (sys.root 1) ^ 3 * sys.root 1 := by ring
          _ = sys.root 1 := by rw [hz3_pow3, one_mul]
      rw [h4pow] at h
      simpa [u₄, u₅, ζ₃u] using h
    have h0 := hX_sub_ne u₀; have h1 := hX_sub_ne u₁; have h2 := hX_sub_ne u₂
    have h3 := hX_sub_ne u₃; have h4 := hX_sub_ne u₄; have h5 := hX_sub_ne u₅
    have hsum01 :
        RatFunc.C (-(u₀ : K) / 6) * (RatFunc.X - RatFunc.C (u₀ : K))⁻¹ +
          RatFunc.C (-(u₁ : K) / 6) * (RatFunc.X - RatFunc.C (u₁ : K))⁻¹ =
        RatFunc.C (1 / 3 : K) / (RatFunc.X ^ 2 + 1) := by
      simp only [← div_eq_mul_inv]
      rw [div_add_div _ _ h0 h1, mul_comm (RatFunc.X - RatFunc.C (u₀ : K)), hp01, hq01]
    have hsum23 :
        RatFunc.C (-(u₂ : K) / 6) * (RatFunc.X - RatFunc.C (u₂ : K))⁻¹ +
          RatFunc.C (-(u₃ : K) / 6) * (RatFunc.X - RatFunc.C (u₃ : K))⁻¹ =
        RatFunc.C ((sys.root 1) ^ 2 / 3) / (RatFunc.X ^ 2 + RatFunc.C ((sys.root 1) ^ 2)) := by
      simp only [← div_eq_mul_inv]
      rw [div_add_div _ _ h2 h3, mul_comm (RatFunc.X - RatFunc.C (u₂ : K)), hp23, hq23]
    have hsum45 :
        RatFunc.C (-(u₄ : K) / 6) * (RatFunc.X - RatFunc.C (u₄ : K))⁻¹ +
          RatFunc.C (-(u₅ : K) / 6) * (RatFunc.X - RatFunc.C (u₅ : K))⁻¹ =
        RatFunc.C ((sys.root 1) / 3) / (RatFunc.X ^ 2 + RatFunc.C (sys.root 1)) := by
      simp only [← div_eq_mul_inv]
      rw [div_add_div _ _ h4 h5, mul_comm (RatFunc.X - RatFunc.C (u₄ : K)), hp45, hq45]
    have hden01 : (RatFunc.X : RatFunc K) ^ 2 + 1 ≠ 0 := hq01 ▸ mul_ne_zero h0 h1
    have hden23 : (RatFunc.X : RatFunc K) ^ 2 + RatFunc.C ((sys.root 1) ^ 2) ≠ 0 :=
      hq23 ▸ mul_ne_zero h2 h3
    have hden45 : (RatFunc.X : RatFunc K) ^ 2 + RatFunc.C (sys.root 1) ≠ 0 :=
      hq45 ▸ mul_ne_zero h4 h5
    have hcoeff_x4 :
        RatFunc.C (1 / 3 : K) + RatFunc.C ((sys.root 1) ^ 2 / 3) +
          RatFunc.C ((sys.root 1) / 3) = 0 := by
      rw [← map_add, ← map_add]
      have hz : (1 / 3 : K) + (sys.root 1) ^ 2 / 3 + (sys.root 1) / 3 = 0 := by
        calc (1 / 3 : K) + (sys.root 1) ^ 2 / 3 + (sys.root 1) / 3
            = ((sys.root 1) ^ 2 + sys.root 1 + 1) / 3 := by ring
          _ = 0 / 3 := by rw [hz3_sum]
          _ = 0 := zero_div _
      rw [hz, map_zero]
    have hcoeff_x2 :
        RatFunc.C (1 / 3 : K) * (RatFunc.C ((sys.root 1) ^ 2) + RatFunc.C (sys.root 1)) +
          RatFunc.C ((sys.root 1) ^ 2 / 3) * (1 + RatFunc.C (sys.root 1)) +
          RatFunc.C ((sys.root 1) / 3) * (1 + RatFunc.C ((sys.root 1) ^ 2)) = 0 := by
      have h1 : (1 : RatFunc K) = RatFunc.C 1 := (map_one RatFunc.C).symm
      rw [h1, ← map_add, ← map_add, ← map_add, ← map_mul, ← map_mul, ← map_mul,
        ← map_add, ← map_add]
      have hz :
          (1 / 3 : K) * ((sys.root 1) ^ 2 + sys.root 1) +
            (sys.root 1) ^ 2 / 3 * (1 + sys.root 1) +
            (sys.root 1) / 3 * (1 + (sys.root 1) ^ 2) = 0 := by
        calc (1 / 3 : K) * ((sys.root 1) ^ 2 + sys.root 1) +
              (sys.root 1) ^ 2 / 3 * (1 + sys.root 1) +
              (sys.root 1) / 3 * (1 + (sys.root 1) ^ 2)
            = (2 * ((sys.root 1) ^ 2 + sys.root 1 + 1) +
                2 * ((sys.root 1) ^ 3 - 1)) / 3 := by ring
          _ = (2 * 0 + 2 * (1 - 1)) / 3 := by rw [hz3_sum, hz3_pow3]
          _ = 0 := by ring
      rw [hz, map_zero]
    have hcoeff_x0 :
        RatFunc.C (1 / 3 : K) * (RatFunc.C ((sys.root 1) ^ 2) * RatFunc.C (sys.root 1)) +
          RatFunc.C ((sys.root 1) ^ 2 / 3) * RatFunc.C (sys.root 1) +
          RatFunc.C ((sys.root 1) / 3) * RatFunc.C ((sys.root 1) ^ 2) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
      have hz :
          (1 / 3 : K) * ((sys.root 1) ^ 2 * sys.root 1) +
            (sys.root 1) ^ 2 / 3 * sys.root 1 +
            (sys.root 1) / 3 * (sys.root 1) ^ 2 = 1 := by
        calc (1 / 3 : K) * ((sys.root 1) ^ 2 * sys.root 1) +
              (sys.root 1) ^ 2 / 3 * sys.root 1 +
              (sys.root 1) / 3 * (sys.root 1) ^ 2
            = (sys.root 1) ^ 3 := by ring
          _ = 1 := hz3_pow3
      rw [hz, map_one]
    have hpair_assoc :
        RatFunc.C (-(u₀ : K) / 6) * (RatFunc.X - RatFunc.C (u₀ : K))⁻¹ +
          RatFunc.C (-(u₁ : K) / 6) * (RatFunc.X - RatFunc.C (u₁ : K))⁻¹ +
          RatFunc.C (-(u₂ : K) / 6) * (RatFunc.X - RatFunc.C (u₂ : K))⁻¹ +
          RatFunc.C (-(u₃ : K) / 6) * (RatFunc.X - RatFunc.C (u₃ : K))⁻¹ +
          RatFunc.C (-(u₄ : K) / 6) * (RatFunc.X - RatFunc.C (u₄ : K))⁻¹ +
          RatFunc.C (-(u₅ : K) / 6) * (RatFunc.X - RatFunc.C (u₅ : K))⁻¹ =
        (RatFunc.C (-(u₀ : K) / 6) * (RatFunc.X - RatFunc.C (u₀ : K))⁻¹ +
          RatFunc.C (-(u₁ : K) / 6) * (RatFunc.X - RatFunc.C (u₁ : K))⁻¹) +
        ((RatFunc.C (-(u₂ : K) / 6) * (RatFunc.X - RatFunc.C (u₂ : K))⁻¹ +
          RatFunc.C (-(u₃ : K) / 6) * (RatFunc.X - RatFunc.C (u₃ : K))⁻¹) +
        (RatFunc.C (-(u₄ : K) / 6) * (RatFunc.X - RatFunc.C (u₄ : K))⁻¹ +
          RatFunc.C (-(u₅ : K) / 6) * (RatFunc.X - RatFunc.C (u₅ : K))⁻¹)) := by
      abel
    rw [hpair_assoc, hsum01, hsum23, hsum45,
      div_add_div _ _ hden23 hden45, div_add_div _ _ hden01 (mul_ne_zero hden23 hden45)]
    have hden_all :
        ((RatFunc.X : RatFunc K) ^ 2 + 1) *
          (((RatFunc.X : RatFunc K) ^ 2 + RatFunc.C ((sys.root 1) ^ 2)) *
            ((RatFunc.X : RatFunc K) ^ 2 + RatFunc.C (sys.root 1))) =
        (RatFunc.X : RatFunc K) ^ 6 + 1 := by
      rw [← hq01, ← hq23, ← hq45, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hprod_eq]
    dsimp only [f]
    rw [hden_all, inv_eq_one_div]
    congr 1
    calc (1 : RatFunc K)
        = (RatFunc.C (1 / 3 : K) + RatFunc.C ((sys.root 1) ^ 2 / 3) +
            RatFunc.C ((sys.root 1) / 3)) * RatFunc.X ^ 4 +
          (RatFunc.C (1 / 3 : K) * (RatFunc.C ((sys.root 1) ^ 2) + RatFunc.C (sys.root 1)) +
            RatFunc.C ((sys.root 1) ^ 2 / 3) * (1 + RatFunc.C (sys.root 1)) +
            RatFunc.C ((sys.root 1) / 3) * (1 + RatFunc.C ((sys.root 1) ^ 2))) * RatFunc.X ^ 2 +
          (RatFunc.C (1 / 3 : K) * (RatFunc.C ((sys.root 1) ^ 2) * RatFunc.C (sys.root 1)) +
            RatFunc.C ((sys.root 1) ^ 2 / 3) * RatFunc.C (sys.root 1) +
            RatFunc.C ((sys.root 1) / 3) * RatFunc.C ((sys.root 1) ^ 2)) := by
          rw [hcoeff_x4, hcoeff_x2, hcoeff_x0]; ring
      _ = _ := by ring
  have hf_tree : IsTreeRatFunc f := by
    rw [hf_pf]
    refine Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) isTreeRatFunc_zero fun u _ ↦ ?_
    refine Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) isTreeRatFunc_zero fun k hk ↦ ?_
    exact isTreeRatFunc_C_mul_X_sub_C_inv_pow _ _ (Finset.mem_Icc.mp hk).1
  have hpf_eq : ∀ u : Kˣ, ∀ k : ℕ,
      pfCoeff f u k = if u ∈ S ∧ k = 1 then -(u : K) / 6 else 0 := by
    intro u k
    have htree_eq : treePart f =
        ∑ u ∈ S, ∑ k ∈ Finset.Icc 1 1,
          RatFunc.C (-(u : K) / 6) * (RatFunc.X - RatFunc.C (u : K))⁻¹ ^ k := by
      rw [treePart_of_isTreeRatFunc hf_tree, hf_pf]
    rw [pfCoeff_unique htree_eq u k]
    simp only [Finset.mem_Icc]
    by_cases hcond : u ∈ S ∧ k = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hcond.1, by omega, by omega⟩ h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, by omega⟩ hcond)]
  have hpole_set : poleSet f = S := by
    ext u
    rw [mem_poleSet_iff_exists_pfCoeff_ne_zero]
    simp only [hpf_eq]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hcond : u ∈ S ∧ k = 1
      · exact hcond.1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] at hk
        exact absurd rfl hk
    · intro hu
      refine ⟨1, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hu, rfl⟩ h)]
      exact div_ne_zero (neg_ne_zero.mpr u.ne_zero) (by norm_num)
  have hsing_eq : singSupp hp1 f τ = S := by
    ext u
    rw [mem_singSupp_iff, hpole_set]
    refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
    rw [← mahlerTreeOf_pow_prime 3 hp1 u]
    exact (mem_mahlerCycle_iff_orderOf.mp (hu_pow3 u hu)).1
  have hsupp_τ : some τ ∈ mahlerSupp hp1 f :=
    (mem_mahlerSupp_some_iff hp1 f τ).mpr ⟨u₀, hsing_eq ▸ Finset.mem_insert_self _ _⟩
  have hm_eq : torsionMaxOrder (by omega) f τ = 1 := by
    rw [torsionMaxOrder_def, hsing_eq]
    apply le_antisymm
    · refine Finset.sup_le fun u hu ↦ ?_
      by_contra hgt
      have hne1 : poleOrder f u ≠ 1 := by omega
      have hmem_p : u ∈ poleSet f := hpole_set ▸ hu
      have hne0 := pfCoeff_poleOrder_ne_zero_of_mem_poleSet hmem_p
      rw [hpf_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hne1)] at hne0
      exact hne0 rfl
    · have hpos : 1 ≤ poleOrder f u₀ :=
        (poleOrder_pos_iff f u₀).mpr (hpole_set ▸ Finset.mem_insert_self _ _)
      exact le_trans hpos (Finset.le_sup (Finset.mem_insert_self _ _))
  have hh_eq : torsionHeight (by omega) f τ = 1 := by
    obtain ⟨hmem, hmin⟩ := torsionHeight_spec (by omega) f htor hsupp_τ
    apply le_antisymm
    · by_contra hgt
      apply hmin 1 (by omega)
      intro u hu
      rw [hsing_eq] at hu
      simpa using hu_pow3 u hu
    · by_contra hlt
      have hh0 : torsionHeight (by omega) f τ = 0 := by omega
      have hu₂_sing : u₂ ∈ singSupp hp1 f τ := by
        rw [hsing_eq]; simp [S]
      have hu₂_cyc : u₂ ∈ mahlerCycle τ := by simpa [hh0] using hmem u₂ hu₂_sing
      rw [mahlerCycle_mahlerTreeOf_primitiveRoot_four hζ₄] at hu₂_cyc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu₂_cyc
      rcases hu₂_cyc with h | h
      · exact absurd h.symm (by
          intro heq
          have hv := congrArg Units.val heq
          simp only [u₂, ζ₃u, Units.val_mul, CompatibleRootsOfUnity.coe_rootUnit] at hv
          exact hz3_ne1 (mul_right_cancel₀ ζ₄.ne_zero ((one_mul _).trans hv).symm))
      · exact absurd h.symm (by
          intro heq
          have hpow := congrArg (fun x : Kˣ ↦ x ^ 3) heq
          have hv := congrArg Units.val hpow
          simp only [u₂, ζ₃u, Units.val_mul, Units.val_pow_eq_pow_val,
            CompatibleRootsOfUnity.coe_rootUnit] at hv
          rw [mul_pow, hz3_pow3, one_mul] at hv
          apply hz4_sq_ne1
          have hmul : (ζ₄ : K) ^ 2 * (ζ₄ : K) = 1 * (ζ₄ : K) := by
            calc (ζ₄ : K) ^ 2 * (ζ₄ : K) = (ζ₄ : K) ^ 3 := by ring
              _ = ((ζ₄ : K) ^ 3) ^ 3 := hv.symm
              _ = (ζ₄ : K) ^ 4 * (ζ₄ : K) ^ 4 * (ζ₄ : K) := by ring
              _ = 1 * (ζ₄ : K) := by rw [hz4_pow4]; ring
          exact mul_right_cancel₀ ζ₄.ne_zero hmul)
  have hd0 : torsionCoeff sys (by omega) f τ ζ₄ 1 0 0 0 = (ζ₄ : K) ^ 3 / 6 := by
    rw [torsionCoeff_def, torsionPole_zero_level sys (by omega) ζ₄, cyclePow_zero, hpf_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Finset.mem_insert_self _ _, rfl⟩ h)]
    calc -(ζ₄ : K) / 6 = -((ζ₄ : K) * 1) / 6 := by ring
      _ = -((ζ₄ : K) * (ζ₄ : K) ^ 4) / 6 := by rw [hz4_pow4]
      _ = (-((ζ₄ : K) ^ 2)) * (ζ₄ : K) ^ 3 / 6 := by ring
      _ = (ζ₄ : K) ^ 3 / 6 := by rw [hz4_sq]; ring
  have hd1 : torsionCoeff sys (by omega) f τ ζ₄ 1 0 0 1 = (ζ₄ : K) / 6 := by
    have hcp1 : cyclePow (τ := τ) ζ₄ 1 = u₁ := by
      have hcast1 :
          (1 : ZMod (cycleLength τ)) = ((1 : ℕ) : ZMod (cycleLength τ)) := Nat.cast_one.symm
      rw [hcast1, cyclePow_natCast hζ₄_mem (1 : ℕ), pow_one]
    rw [torsionCoeff_def, torsionPole_zero_level sys (by omega) ζ₄, hcp1, hpf_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by simp [S], rfl⟩ h)]
    simp only [u₁, Units.val_pow_eq_pow_val]
    calc -((ζ₄ : K) ^ 3) / 6 = -((ζ₄ : K) ^ 2 * (ζ₄ : K)) / 6 := by ring
      _ = (ζ₄ : K) / 6 := by rw [hz4_sq]; ring
  have hinv_ex := cyclicInvOp_three_four_one_example (K := K) hζ₄
    (c := fun p₀ : Fin 1 × ZMod (cycleLength τ) ↦
      if p₀.2 = 0 then (ζ₄ : K) ^ 3 / 4 else (ζ₄ : K) / 4)
    (d := fun p₀ : Fin 1 × ZMod (cycleLength τ) ↦
      torsionCoeff sys (by omega) f τ ζ₄ (p₀.1.1 + 1) 0 0 p₀.2)
    (by simp)
    (by
      have h10 : (1 : ZMod (cycleLength τ)) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        have hfact : Fact (1 < cycleLength τ) := ⟨by omega⟩
        rw [ZMod.val_one (cycleLength τ), ZMod.val_zero] at hv
        omega
      simp [h10])
    (by simpa using hd0)
    (by simpa using hd1)
  have hc0_val : torsionCyclicInvCoeff sys (by omega) f τ hζ₄_mem 1 1 0 = (ζ₄ : K) ^ 3 / 4 := by
    rw [torsionCyclicInvCoeff_def,
      dite_eq_left (show 1 ≤ 1 ∧ 1 ≤ 1 from ⟨le_rfl, le_rfl⟩), hinv_ex]
    simp
  have hc1_val : torsionCyclicInvCoeff sys (by omega) f τ hζ₄_mem 1 1 1 = (ζ₄ : K) / 4 := by
    rw [torsionCyclicInvCoeff_def,
      dite_eq_left (show 1 ≤ 1 ∧ 1 ≤ 1 from ⟨le_rfl, le_rfl⟩), hinv_ex]
    have h10 : (1 : ZMod (cycleLength τ)) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      have hfact : Fact (1 < cycleLength τ) := ⟨by omega⟩
      rw [ZMod.val_one (cycleLength τ), ZMod.val_zero] at hv
      omega
    simp [h10]
  have hi₁_prim : IsPrimitiveLevelIndex 3 1 (1 : ZMod (3 ^ 1)) := by
    have : Fact (1 < 3 ^ 1) := ⟨by decide⟩
    rw [isPrimitiveLevelIndex_succ, ZMod.val_one]
    decide
  have hpole_11 :
      torsionPole sys (by omega) (τ := τ) ζ₄ 1 (1 : ZMod (3 ^ 1)) 1 = ζ₃u * ζ₄ := by
    have : Fact (1 < 3 ^ 1) := ⟨by decide⟩
    rw [torsionPole_def, ZMod.val_one, pow_one, Nat.cast_one, sub_self, cyclePow_zero]
  have hres_val :
      torsionResidue sys (by omega) f τ 1 (ζ₃u * ζ₄) =
        (1 / 4 : K) * (sys.root 1 * (ζ₄ : K) ^ 3) := by
    have hi₁_prim' :
        IsPrimitiveLevelIndex 3 (torsionHeight (by omega) f τ)
          (1 : ZMod (3 ^ (torsionHeight (by omega) f τ))) := by
      rw [hh_eq]
      exact hi₁_prim
    have hstep := torsionResidue_apply_torsionPole (k := 1) sys (by omega) f hζ₄_mem hsupp_τ
      le_rfl (by omega) hi₁_prim' 1
    have hpole_eq : torsionPole sys (by omega) (τ := τ) ζ₄ 1 (1 : ZMod (3 ^ 1)) 1 =
        torsionPole sys (by omega) (τ := τ) ζ₄ (torsionHeight (by omega) f τ) 1 1 := by
      rw [hh_eq]
    rw [← hpole_11, hpole_eq, hstep, ite_eq_right_iff.mpr (by omega), hh_eq, hm_eq,
      torsionHatCoeff_succ, Finset.Icc_self, Finset.sum_singleton, torsionHatCoeff_zero]
    have hpole_01 : torsionPole sys (by omega) (τ := τ) ζ₄ (0 + 1) 1 1 = ζ₃u * ζ₄ := hpole_11
    rw [hc1_val, torsionCoeff_def, hpf_eq]
    simp only [hpole_01]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by simp [S, u₂], trivial⟩ h),
      mahlerCoeff_self (p := 3) (m := 1) hp1 (by omega)]
    simp only [ζ₃u, Units.val_mul, CompatibleRootsOfUnity.coe_rootUnit]
    norm_num
    have hinv_prod : ((sys.root 1 * (ζ₄ : K)) ^ 2)⁻¹ = sys.root 1 * (ζ₄ : K) ^ 2 := by
      refine mul_left_cancel₀
        (pow_ne_zero 2 (mul_ne_zero (sys.root_ne_zero hp1 1) ζ₄.ne_zero)) ?_
      rw [mul_inv_cancel₀ (pow_ne_zero 2 (mul_ne_zero (sys.root_ne_zero hp1 1) ζ₄.ne_zero))]
      symm
      calc (sys.root 1 * (ζ₄ : K)) ^ 2 * (sys.root 1 * (ζ₄ : K) ^ 2)
          = (sys.root 1 ^ 3) * ((ζ₄ : K) ^ 4) := by ring
        _ = 1 := by rw [hz3_pow3, hz4_pow4, mul_one]
    rw [hinv_prod]
    calc -(sys.root 1 * (ζ₄ : K)) / 6 + 1 / 3 * (sys.root 1 * (ζ₄ : K) ^ 2) * ((ζ₄ : K) / 4)
        = (sys.root 1) * (-(ζ₄ : K) / 6 + (ζ₄ : K) ^ 3 / 12) := by ring
      _ = (sys.root 1) * (-((ζ₄ : K) * 1) / 6 + (ζ₄ : K) ^ 3 / 12) := by ring
      _ = (sys.root 1) * (-((ζ₄ : K) * (ζ₄ : K) ^ 4) / 6 + (ζ₄ : K) ^ 3 / 12) := by rw [hz4_pow4]
      _ = (sys.root 1) * ((-((ζ₄ : K) ^ 2)) * (ζ₄ : K) ^ 3 / 6 + (ζ₄ : K) ^ 3 / 12) := by ring
      _ = (sys.root 1) * ((ζ₄ : K) ^ 3 / 6 + (ζ₄ : K) ^ 3 / 12) := by rw [hz4_sq]; ring
      _ = (1 / 4 : K) * (sys.root 1 * (ζ₄ : K) ^ 3) := by ring
  refine ⟨hres_val, fun h0 ↦ ?_⟩
  have hval0 := congrArg (fun v : Kˣ →₀ K ↦ v (ζ₃u * ζ₄)) h0
  rw [hres_val, Finsupp.zero_apply] at hval0
  have hne0 : (1 / 4 : K) * (sys.root 1 * (ζ₄ : K) ^ 3) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (sys.root_ne_zero hp1 1) (pow_ne_zero 3 ζ₄.ne_zero))
  exact hne0 hval0

theorem example_nonsummable_not_isMahlerSummable (sys : CompatibleRootsOfUnity K 3)
    {ζ₄ : Kˣ} (hζ₄ : IsPrimitiveRoot ζ₄ 4) :
    ¬ IsMahlerSummable 3 (by omega) (((RatFunc.X : RatFunc K) ^ 6 + 1)⁻¹) := by
  intro hsumm
  have hres := ((isMahlerSummable_iff_residues_eq_zero sys (by omega) _).mp hsumm).2
    (mahlerTreeOf 3 (by omega) ζ₄) 1
  have htor : IsTorsionTree (mahlerTreeOf 3 (by omega) ζ₄) :=
    (isTorsionTree_iff_exists _).mpr ⟨ζ₄, rfl, hζ₄.isOfFinOrder (by omega)⟩
  rw [treeResidue_of_isTorsionTree sys (by omega) _ htor] at hres
  exact (example_nonsummable_torsionResidue_ne_zero sys hζ₄).2 hres

end WorkedExamples

end Papers.arxiv_2202_09805

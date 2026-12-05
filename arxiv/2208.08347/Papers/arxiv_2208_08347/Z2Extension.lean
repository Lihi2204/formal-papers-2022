module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yoshinori Kanamura and Hyuga Yoshizaki, "Some periodic integer continued fraction expansions of
sqrt(m) and application to the Pell equations", arXiv:2208.08347 (v1),
https://arxiv.org/abs/2208.08347. Original paper copyright (c) 2022 Yoshinori Kanamura and Hyuga
Yoshizaki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.TwoPowerCyclotomic.Basic
public import PaperLib.NumberTheory.TwoPowerCyclotomic.Sequences
public import PaperLib.NumberTheory.TwoPowerCyclotomic.MaximalRealBasis
public import PaperLib.NumberTheory.TwoPowerCyclotomic.SinnottIndex
public import PaperLib.NumberTheory.TwoPowerCyclotomic.CircularUnits
public import Papers.arxiv_2208_08347.PCFVariety

/-!
# The `ℤ₂`-Extension over `ℚ` and `(0, 3)`-Type `ℤ[X_{n-1}]`-PCF Expansions of `X_n`

Formalization of Section 5.1 of Kanamura and Yoshizaki (`arXiv:2208.08347v1`) on the cyclotomic
`ℤ₂`-extension `𝔹_n = ℚ(2 cos(π / 2^{n+1})) = realCyclotomicFieldTwoPow (n + 2)` of `ℚ`:

1. **Coherent tower embeddings and `X_n`**: `z2Gen n = twoPowS (n + 2) 1`, the coherent embedding
   `twoPowTowerEmb n : 𝔹_n →ₐ[ℚ] 𝔹_{n+1}` commuting with `realTwoPowEmbedding`, and its integral
   restriction `twoPowTowerRingHom n : 𝓞 𝔹_n →+* 𝓞 𝔹_{n+1}`.
2. **Relative Galois involution `τ_{n+1}` and relative norm `N_{n+1/n}`**: `twoPowTauUnit n`,
   `z2Tau n` generating `Gal(𝔹_{n+1} / 𝔹_n)`, the unique decomposition
   `𝓞 𝔹_{n+1} = 𝓞 𝔹_n ⊕ X_{n+1} · 𝓞 𝔹_n`, fixed-point characterizations, and `relNorm` /
   `relNormInt` / `relNormUnit`.
3. **Horie / Weber normal unit `η_n`**: `horieUnit n`, the geometric-sum identity, the exact
   identification `horieUnitU (n + 1) = realCyclotomicUnitTwoPow (n + 3) (twoPowTauUnit n)`,
   the relative norm identity `N_{n+1/n}(η_{n+1}) = -1`, and its `𝓞 𝔹_n`-decomposition
   `horieOddQuot n`.
4. **PCF expansions of `X_{n+1}`**: Yoshizaki's `(1, 2)`-type expansion (`yoshizaki_theorem_3_4`),
   the `(0, 3)`-type `ℤ[X_n]`-PCF expansion of `σ(X_{n+1})` (`pcfofXn_exact` with exact sign
   criterion `|σ(η_{n+1})| > 1`, `pcfofXn` up to signs, `pcfofXn_id` for `σ = 1`), and the
   `(1, 3)`-type shifted expansion (`pcfofXn_one_three`).

## Index convention

For `n : ℕ`, `realCyclotomicFieldTwoPow (n + 2)` realizes the `n`-th layer `𝔹_n = ℚ(X_n)` of
degree `2 ^ n` over `ℚ` (`n = 0` is `𝔹_0 = ℚ`, `n = 1` is `𝔹_1 = ℚ(√2)`). For quadratic steps
`𝔹_n ⊂ 𝔹_{n+1}`, `n : ℕ` indexes the base layer (corresponding to `n_paper = n + 1 ≥ 1`).

## Source correspondence

In `contifrac_third_draft_ver2.tex` (`arXiv:2208.08347v1`):
- Section 5.1 (Theorem citing Yoshizaki Theorem 3.4): `yoshizakiElem`, `yoshizaki_theorem_3_4`.
- Section 5.1 (`τ_n`, `N_{n/n-1}`, `η_n`, `N_{n/n-1}(η_n) = -1`): `z2Tau`,
  `existsUnique_add_z2Gen_mul`, `relNorm`, `relNormInt`, `relNormUnit`, `horieUnit`, `horieUnitU`,
  `horieUnitU_succ_eq_realCyclotomicUnitTwoPow`, `relNormInt_horieUnit`, `relNormUnit_horieUnitU`.
- Section 5.1 (`\label{pcfofXn}`): `z2PCF_a1`, `z2PCF_a2`, `z2PCF_a3`, `inPCFVariety_z2PCF`,
  `pcfofXn_exact`, `pcfofXn`, `pcfofXn_id`.
- Section 5.2 (`\label{13pcfofXn}`): `pcfofXn_one_three`, `pcfofXn_one_three_id`.
-/

public section

open scoped NumberField
open NumberField NumberField.TwoPowerCyclotomic IsCyclotomicExtension.Rat GenContFract

namespace Papers.arxiv_2208_08347

/-! ### 1. Generator `X_n` and Coherent Tower Embedding `𝔹_n ↪ 𝔹_{n+1}` -/

section TowerEmbedding

/-- The algebraic integer `X_n = 2 cos(π / 2^{n+1})` realized as `twoPowS (n + 2) 1` in
`𝓞 (realCyclotomicFieldTwoPow (n + 2))`. -/
noncomputable def z2Gen (n : ℕ) : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) :=
  twoPowS (n + 2) 1

theorem z2Gen_def (n : ℕ) : z2Gen n = twoPowS (n + 2) 1 := by rfl

@[simp] theorem realTwoPowEmbedding_z2Gen (n : ℕ) :
    realTwoPowEmbedding (n + 2) (z2Gen n : realCyclotomicFieldTwoPow (n + 2)) =
      2 * Real.cos (Real.pi / (2 ^ (n + 1) : ℝ)) := by
  rw [z2Gen_def, realTwoPowEmbedding_twoPowS_eq_two_mul_cos_pi_div_half (by omega)]
  simp

@[simp] theorem z2Gen_zero : z2Gen 0 = 0 := by
  simpa [z2Gen_def] using twoPowS_quarter (n := 2) (by decide)

theorem realTwoPowEmbedding_z2Gen_one :
    realTwoPowEmbedding 3 (z2Gen 1 : realCyclotomicFieldTwoPow 3) = Real.sqrt 2 := by
  simpa [z2Gen_def] using realTwoPowEmbedding_twoPowS_eighth (n := 3) (by decide)

theorem realTwoPowEmbedding_z2Gen_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < realTwoPowEmbedding (n + 2) (z2Gen n : realCyclotomicFieldTwoPow (n + 2)) := by
  rw [realTwoPowEmbedding_z2Gen]
  have hpow : (2 : ℝ) < (2 ^ (n + 1) : ℝ) := by
    have h4 : (4 : ℕ) ≤ 2 ^ (n + 1) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4r : (4 : ℝ) ≤ (2 ^ (n + 1) : ℝ) := by exact_mod_cast h4
    linarith
  have hcos : 0 < Real.cos (Real.pi / (2 ^ (n + 1) : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have h1 : 0 < Real.pi / (2 ^ (n + 1) : ℝ) := by positivity
      have h2 : 0 < Real.pi / 2 := by positivity
      linarith
    · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hpow
  linarith

theorem realTwoPowEmbedding_z2Gen_nonneg (n : ℕ) :
    0 ≤ realTwoPowEmbedding (n + 2) (z2Gen n : realCyclotomicFieldTwoPow (n + 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [z2Gen_zero]
  · exact (realTwoPowEmbedding_z2Gen_pos hn).le

theorem z2Gen_ne_zero {n : ℕ} (hn : 1 ≤ n) : z2Gen n ≠ 0 := by
  intro h0
  have hpos := realTwoPowEmbedding_z2Gen_pos hn
  rw [h0] at hpos
  simp at hpos

private lemma isPrimitiveRoot_twoPowZeta_sq (n : ℕ) :
    IsPrimitiveRoot (twoPowZeta (n + 3) ^ 2) (2 ^ (n + 2)) := by
  have hdvd : 2 ∣ 2 ^ (n + 3) := ⟨2 ^ (n + 2), by rw [pow_succ, mul_comm]⟩
  have h := (twoPowZeta_spec (n + 3)).pow_of_dvd (by decide) hdvd
  rwa [show 2 ^ (n + 3) / 2 = 2 ^ (n + 2) by
    rw [pow_succ, Nat.mul_div_cancel _ (by decide)]] at h

/-- Canonical `ℚ`-algebra embedding `ℚ(ζ_{2^{n+2}}) ↪ ℚ(ζ_{2^{n+3}})` sending `ζ ↦ ζ^2`. -/
noncomputable def fullTowerEmb (n : ℕ) :
    CyclotomicField (2 ^ (n + 2)) ℚ →ₐ[ℚ] CyclotomicField (2 ^ (n + 3)) ℚ :=
  ((twoPowZeta_spec (n + 2)).embeddingsEquivPrimitiveRoots
    (CyclotomicField (2 ^ (n + 3)) ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos (n + 2)))).symm
      ⟨twoPowZeta (n + 3) ^ 2,
        (mem_primitiveRoots (Nat.two_pow_pos (n + 2))).mpr (isPrimitiveRoot_twoPowZeta_sq n)⟩

@[simp] theorem fullTowerEmb_zeta (n : ℕ) :
    fullTowerEmb n (twoPowZeta (n + 2)) = twoPowZeta (n + 3) ^ 2 := by
  have h := ((twoPowZeta_spec (n + 2)).embeddingsEquivPrimitiveRoots
    (CyclotomicField (2 ^ (n + 3)) ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos (n + 2)))).apply_symm_apply
      ⟨twoPowZeta (n + 3) ^ 2,
        (mem_primitiveRoots (Nat.two_pow_pos (n + 2))).mpr (isPrimitiveRoot_twoPowZeta_sq n)⟩
  exact congrArg Subtype.val h

private lemma cyclotomicField_algHom_ext {k : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    {f g : CyclotomicField (2 ^ k) ℚ →ₐ[ℚ] E}
    (h : f (twoPowZeta k) = g (twoPowZeta k)) : f = g :=
  ((twoPowZeta_spec k).embeddingsEquivPrimitiveRoots E
    (Polynomial.cyclotomic.irreducible_rat (Nat.two_pow_pos k))).injective (Subtype.ext h)

private theorem twoPowComplexEmbedding_fullTowerEmb (n : ℕ)
    (x : CyclotomicField (2 ^ (n + 2)) ℚ) :
    twoPowComplexEmbedding (n + 3) (fullTowerEmb n x) = twoPowComplexEmbedding (n + 2) x := by
  have h : (twoPowComplexEmbedding (n + 3)).comp (fullTowerEmb n) =
      twoPowComplexEmbedding (n + 2) := by
    apply cyclotomicField_algHom_ext
    simp only [AlgHom.comp_apply, fullTowerEmb_zeta, map_pow, twoPowComplexEmbedding_zeta,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; rw [pow_succ]; ring
  exact AlgHom.congr_fun h x

private theorem twoPowComplexConj_fullTowerEmb (n : ℕ)
    (x : CyclotomicField (2 ^ (n + 2)) ℚ) :
    twoPowComplexConj (n + 3) (fullTowerEmb n x) =
      fullTowerEmb n (twoPowComplexConj (n + 2) x) := by
  have h : (twoPowComplexConj (n + 3)).toAlgHom.comp (fullTowerEmb n) =
      (fullTowerEmb n).comp (twoPowComplexConj (n + 2)).toAlgHom := by
    apply cyclotomicField_algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fullTowerEmb_zeta, map_pow,
      twoPowComplexConj_zeta, map_inv₀, inv_pow]
  exact AlgHom.congr_fun h x

private lemma fullTowerEmb_mem_real (n : ℕ) (x : realCyclotomicFieldTwoPow (n + 2)) :
    fullTowerEmb n x.1 ∈ realCyclotomicFieldTwoPow (n + 3) := by
  rw [mem_realCyclotomicFieldTwoPow_iff, twoPowComplexConj_fullTowerEmb,
    (mem_realCyclotomicFieldTwoPow_iff (n + 2) x.1).mp x.2]

/-- Canonical coherent `ℚ`-algebra embedding `𝔹_n ↪ 𝔹_{n+1}` sending
`ζ_{2^{n+2}} ↦ ζ_{2^{n+3}}^2` and commuting with `realTwoPowEmbedding`. -/
noncomputable def twoPowTowerEmb (n : ℕ) :
    realCyclotomicFieldTwoPow (n + 2) →ₐ[ℚ] realCyclotomicFieldTwoPow (n + 3) where
  toFun x := ⟨fullTowerEmb n x.1, fullTowerEmb_mem_real n x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext (AlgHom.commutes (fullTowerEmb n) r)

theorem coe_twoPowTowerEmb (n : ℕ) (x : realCyclotomicFieldTwoPow (n + 2)) :
    (twoPowTowerEmb n x : CyclotomicField (2 ^ (n + 3)) ℚ) = fullTowerEmb n x.1 := by rfl

@[simp] theorem realTwoPowEmbedding_twoPowTowerEmb (n : ℕ)
    (x : realCyclotomicFieldTwoPow (n + 2)) :
    realTwoPowEmbedding (n + 3) (twoPowTowerEmb n x) = realTwoPowEmbedding (n + 2) x := by
  rw [realTwoPowEmbedding_apply, realTwoPowEmbedding_apply, coe_twoPowTowerEmb,
    twoPowComplexEmbedding_fullTowerEmb]

theorem twoPowTowerEmb_injective (n : ℕ) : Function.Injective (twoPowTowerEmb n) :=
  (twoPowTowerEmb n).injective

/-- Ring-of-integers restriction `𝓞 𝔹_n →+* 𝓞 𝔹_{n+1}` of `twoPowTowerEmb n`. -/
noncomputable def twoPowTowerRingHom (n : ℕ) :
    𝓞 (realCyclotomicFieldTwoPow (n + 2)) →+* 𝓞 (realCyclotomicFieldTwoPow (n + 3)) :=
  RingOfIntegers.mapRingHom (twoPowTowerEmb n).toRingHom

theorem twoPowTowerRingHom_def (n : ℕ) :
    twoPowTowerRingHom n = RingOfIntegers.mapRingHom (twoPowTowerEmb n).toRingHom := by rfl

@[simp] theorem coe_twoPowTowerRingHom (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) :
    (twoPowTowerRingHom n x : realCyclotomicFieldTwoPow (n + 3)) = twoPowTowerEmb n x := by rfl

theorem twoPowTowerRingHom_injective (n : ℕ) : Function.Injective (twoPowTowerRingHom n) := by
  intro x y hxy
  exact RingOfIntegers.coe_injective (twoPowTowerEmb_injective n (congrArg RingOfIntegers.val hxy))

theorem realTwoPowEmbedding_twoPowTowerRingHom (n : ℕ)
    (x : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) :
    realTwoPowEmbedding (n + 3) (twoPowTowerRingHom n x : realCyclotomicFieldTwoPow (n + 3)) =
      realTwoPowEmbedding (n + 2) (x : realCyclotomicFieldTwoPow (n + 2)) := by
  rw [coe_twoPowTowerRingHom, realTwoPowEmbedding_twoPowTowerEmb]

@[simp] theorem twoPowTowerRingHom_twoPowS (n : ℕ) (j : ℤ) :
    twoPowTowerRingHom n (twoPowS (n + 2) j) = twoPowS (n + 3) (2 * j) := by
  apply RingOfIntegers.coe_injective
  apply Subtype.ext
  change fullTowerEmb n ((twoPowS (n + 2) j : realCyclotomicFieldTwoPow (n + 2)) :
      CyclotomicField (2 ^ (n + 2)) ℚ) =
    ((twoPowS (n + 3) (2 * j) : realCyclotomicFieldTwoPow (n + 3)) :
      CyclotomicField (2 ^ (n + 3)) ℚ)
  rw [coe_twoPowS, coe_twoPowS, map_add, map_zpow₀, map_zpow₀, fullTowerEmb_zeta,
    ← zpow_natCast (twoPowZeta (n + 3)) 2, ← zpow_mul, ← zpow_mul]
  norm_num

theorem z2Gen_sq (n : ℕ) :
    z2Gen (n + 1) ^ 2 = twoPowTowerRingHom n (z2Gen n + 2) := by
  rw [z2Gen_def, z2Gen_def, twoPowS_sq, map_add, map_ofNat, twoPowTowerRingHom_twoPowS]

end TowerEmbedding

/-! ### 2. Relative Galois Involution `τ_{n+1}`, Integral Decomposition, and Relative Norm -/

section RelativeGaloisAndNorm

/-- The element `2^{n+2} + 1 ∈ (ZMod (2^{n+3}))ˣ`, whose associated automorphism sends
`ζ_{2^{n+3}} ↦ -ζ_{2^{n+3}}`. -/
def twoPowTauUnit (n : ℕ) : (ZMod (2 ^ (n + 3)))ˣ :=
  ZMod.unitOfCoprime (2 ^ (n + 2) + 1) <| by
    refine (Nat.coprime_two_right.mpr ?_).pow_right (n + 3)
    exact ⟨2 ^ (n + 1), by rw [pow_succ]; ring⟩

theorem val_twoPowTauUnit (n : ℕ) :
    ((twoPowTauUnit n : (ZMod (2 ^ (n + 3)))ˣ) : ZMod (2 ^ (n + 3))).val = 2 ^ (n + 2) + 1 := by
  have hlt : 2 ^ (n + 2) + 1 < 2 ^ (n + 3) := by
    have h4 : 4 ≤ 2 ^ (n + 2) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (n + 3) = 2 ^ (n + 2) * 2 := pow_succ 2 (n + 2)
    omega
  change ((2 ^ (n + 2) + 1 : ℕ) : ZMod (2 ^ (n + 3))).val = 2 ^ (n + 2) + 1
  exact ZMod.val_natCast_of_lt hlt

@[simp] theorem twoPowTauUnit_mul_self (n : ℕ) : twoPowTauUnit n * twoPowTauUnit n = 1 := by
  apply Units.ext
  have hcast : ((twoPowTauUnit n : (ZMod (2 ^ (n + 3)))ˣ) : ZMod (2 ^ (n + 3))) =
      ((2 ^ (n + 2) + 1 : ℕ) : ZMod (2 ^ (n + 3))) := rfl
  rw [Units.val_mul, Units.val_one, hcast]
  have hnat : ((2 ^ (n + 2) + 1 : ℕ) : ZMod (2 ^ (n + 3))) *
      ((2 ^ (n + 2) + 1 : ℕ) : ZMod (2 ^ (n + 3))) =
      (((2 ^ (n + 2) + 1) * (2 ^ (n + 2) + 1) : ℕ) : ZMod (2 ^ (n + 3))) := by
    rw [Nat.cast_mul]
  rw [hnat, show (1 : ZMod (2 ^ (n + 3))) = ((1 : ℕ) : ZMod (2 ^ (n + 3))) from Nat.cast_one.symm,
    ZMod.natCast_eq_natCast_iff]
  refine Nat.modEq_iff_dvd.mpr ⟨-((2 ^ (n + 1) + 1 : ℕ) : ℤ), ?_⟩
  have h1 : ((2 ^ (n + 2) : ℕ) : ℤ) ^ 2 = ((2 ^ (n + 3) : ℕ) : ℤ) * ((2 ^ (n + 1) : ℕ) : ℤ) := by
    push_cast; rw [← pow_add, ← pow_mul]; congr 1; omega
  have h2 : 2 * ((2 ^ (n + 2) : ℕ) : ℤ) = ((2 ^ (n + 3) : ℕ) : ℤ) := by
    push_cast; rw [pow_succ]; ring
  push_cast at h1 h2 ⊢
  nlinarith

/-- The lift of `τ_{n+1}` to `Gal(ℚ(ζ_{2^{n+3}})/ℚ)`, sending `ζ_{2^{n+3}} ↦ -ζ_{2^{n+3}}`. -/
noncomputable def fullZ2Tau (n : ℕ) : Gal(CyclotomicField (2 ^ (n + 3)) ℚ/ℚ) :=
  (galEquivZMod (2 ^ (n + 3)) (CyclotomicField (2 ^ (n + 3)) ℚ)).symm (twoPowTauUnit n)

private lemma twoPowZeta_pow_half_add3 (n : ℕ) :
    twoPowZeta (n + 3) ^ (2 ^ (n + 2)) = -1 := by
  simpa using twoPowZeta_pow_half (n + 3) (by omega)

@[simp] theorem fullZ2Tau_zeta (n : ℕ) :
    fullZ2Tau n (twoPowZeta (n + 3)) = -twoPowZeta (n + 3) := by
  rw [fullZ2Tau, gal_twoPowZeta_eq, MulEquiv.apply_symm_apply, val_twoPowTauUnit]
  have h1 : twoPowZeta (n + 3) ^ (2 ^ (n + 2) + 1) =
      twoPowZeta (n + 3) ^ (2 ^ (n + 2)) * twoPowZeta (n + 3) :=
    pow_succ (twoPowZeta (n + 3)) (2 ^ (n + 2))
  rw [h1, twoPowZeta_pow_half_add3 n, neg_one_mul]

private theorem fullZ2Tau_fullTowerEmb (n : ℕ) (x : CyclotomicField (2 ^ (n + 2)) ℚ) :
    fullZ2Tau n (fullTowerEmb n x) = fullTowerEmb n x := by
  have h : (fullZ2Tau n).toAlgHom.comp (fullTowerEmb n) = fullTowerEmb n := by
    apply cyclotomicField_algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fullTowerEmb_zeta, map_pow, fullZ2Tau_zeta,
      neg_sq]
  exact AlgHom.congr_fun h x

/-- The non-trivial involution `τ_{n+1} ∈ Gal(𝔹_{n+1} / ℚ)` generating `Gal(𝔹_{n+1} / 𝔹_n)`. -/
noncomputable def z2Tau (n : ℕ) : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ) :=
  AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow (n + 3)) (fullZ2Tau n)

theorem z2Tau_def (n : ℕ) :
    z2Tau n = AlgEquiv.restrictNormalHom (realCyclotomicFieldTwoPow (n + 3)) (fullZ2Tau n) := by
  rfl

@[simp] theorem coe_z2Tau (n : ℕ) (x : realCyclotomicFieldTwoPow (n + 3)) :
    (z2Tau n x : CyclotomicField (2 ^ (n + 3)) ℚ) = fullZ2Tau n x.1 :=
  AlgEquiv.restrictNormalHom_apply (realCyclotomicFieldTwoPow (n + 3)) (fullZ2Tau n) x

@[simp] theorem z2Tau_mul_self (n : ℕ) : z2Tau n * z2Tau n = 1 := by
  rw [z2Tau_def, fullZ2Tau, ← map_mul, ← map_mul, twoPowTauUnit_mul_self, map_one, map_one]

@[simp] theorem z2Tau_apply_z2Tau (n : ℕ) (x : realCyclotomicFieldTwoPow (n + 3)) :
    z2Tau n (z2Tau n x) = x := by
  change (z2Tau n * z2Tau n) x = x
  rw [z2Tau_mul_self]
  rfl

@[simp] theorem z2Tau_twoPowTowerEmb (n : ℕ) (x : realCyclotomicFieldTwoPow (n + 2)) :
    z2Tau n (twoPowTowerEmb n x) = twoPowTowerEmb n x := by
  apply Subtype.ext
  rw [coe_z2Tau, coe_twoPowTowerEmb, fullZ2Tau_fullTowerEmb]

@[simp] theorem mapAlgEquiv_z2Tau_twoPowTowerRingHom (n : ℕ)
    (x : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) :
    RingOfIntegers.mapAlgEquiv (z2Tau n) (twoPowTowerRingHom n x) = twoPowTowerRingHom n x :=
  RingOfIntegers.coe_injective (z2Tau_twoPowTowerEmb n x)

@[simp] theorem mapAlgEquiv_z2Tau_twoPowS_even (n : ℕ) (j : ℤ) :
    RingOfIntegers.mapAlgEquiv (z2Tau n) (twoPowS (n + 3) (2 * j)) = twoPowS (n + 3) (2 * j) := by
  rw [← twoPowTowerRingHom_twoPowS, mapAlgEquiv_z2Tau_twoPowTowerRingHom]

@[simp] theorem mapAlgEquiv_z2Tau_twoPowS_odd (n : ℕ) (j : ℤ) :
    RingOfIntegers.mapAlgEquiv (z2Tau n) (twoPowS (n + 3) (2 * j + 1)) =
      -twoPowS (n + 3) (2 * j + 1) := by
  rw [z2Tau_def, fullZ2Tau, mapAlgEquiv_restrictNormalHom_galEquivZMod_symm_twoPowS,
    val_twoPowTauUnit]
  have hmod : (((2 ^ (n + 2) + 1 : ℕ) : ℤ) * (2 * j + 1)) ≡
      (2 * j + 1) + (2 : ℤ) ^ (n + 3 - 1) [ZMOD (2 : ℤ) ^ (n + 3)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-j, ?_⟩
    have hsub : n + 3 - 1 = n + 2 := by omega
    rw [hsub]
    push_cast; rw [pow_succ]; ring
  rw [twoPowS_eq_of_modEq hmod, twoPowS_add_half (n := n + 3) (by omega)]

@[simp] theorem mapAlgEquiv_z2Tau_z2Gen (n : ℕ) :
    RingOfIntegers.mapAlgEquiv (z2Tau n) (z2Gen (n + 1)) = -z2Gen (n + 1) := by
  simpa [z2Gen_def] using mapAlgEquiv_z2Tau_twoPowS_odd n 0

@[simp] theorem z2Tau_z2Gen (n : ℕ) :
    z2Tau n (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) =
      -(z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :=
  congrArg RingOfIntegers.val (mapAlgEquiv_z2Tau_z2Gen n)

theorem z2Tau_ne_one (n : ℕ) : z2Tau n ≠ 1 := by
  intro h1
  have hx := z2Tau_z2Gen n
  rw [h1, AlgEquiv.one_apply] at hx
  have h2 : (2 : realCyclotomicFieldTwoPow (n + 3)) *
      (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) = 0 := by
    linear_combination hx
  rcases mul_eq_zero.mp h2 with h20 | hz0
  · norm_num at h20
  · exact z2Gen_ne_zero (n := n + 1) (by omega) (RingOfIntegers.coe_injective (by simpa using hz0))

theorem orderOf_z2Tau (n : ℕ) : orderOf (z2Tau n) = 2 := by
  have hdvd : orderOf (z2Tau n) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (by rw [sq, z2Tau_mul_self])
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) (z2Tau_ne_one n)
  · exact h2

private lemma exists_odd_twoPowS_eq_z2Gen_mul (n : ℕ) (m : ℕ) :
    ∃ b : 𝓞 (realCyclotomicFieldTwoPow (n + 2)),
      twoPowS (n + 3) (2 * (m : ℤ) + 1) = z2Gen (n + 1) * twoPowTowerRingHom n b := by
  induction m with
  | zero => exact ⟨1, by simp [z2Gen_def]⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨twoPowS (n + 2) ((k + 1 : ℕ) : ℤ) - b, ?_⟩
    have hmul := twoPowS_mul_twoPowS (n + 3) 1 (2 * ((k + 1 : ℕ) : ℤ))
    have h1 : 1 + 2 * ((k + 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) + 1 := by ring
    have h2 : 2 * ((k + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) + 1 := by push_cast; ring
    rw [h1, h2] at hmul
    rw [map_sub, twoPowTowerRingHom_twoPowS, mul_sub, ← hb, z2Gen_def, hmul]
    ring

theorem add_z2Gen_mul_injective_field (n : ℕ)
    {a₁ b₁ a₂ b₂ : realCyclotomicFieldTwoPow (n + 2)}
    (h : twoPowTowerEmb n a₁ + (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
        twoPowTowerEmb n b₁ =
      twoPowTowerEmb n a₂ + (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
        twoPowTowerEmb n b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hτ := congrArg (z2Tau n) h
  simp only [map_add, map_mul, z2Tau_twoPowTowerEmb, z2Tau_z2Gen, neg_mul] at hτ
  have ha : (2 : realCyclotomicFieldTwoPow (n + 3)) * twoPowTowerEmb n a₁ =
      2 * twoPowTowerEmb n a₂ := by linear_combination h + hτ
  have ha' : a₁ = a₂ := twoPowTowerEmb_injective n (mul_left_cancel₀ (by norm_num) ha)
  subst ha'
  have hb : (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) * twoPowTowerEmb n b₁ =
      (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) * twoPowTowerEmb n b₂ := by
    linear_combination h
  have hz : (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) ≠ 0 := by
    intro h0
    exact z2Gen_ne_zero (n := n + 1) (by omega) (RingOfIntegers.coe_injective (by simpa using h0))
  exact ⟨rfl, twoPowTowerEmb_injective n (mul_left_cancel₀ hz hb)⟩

/-- Every algebraic integer `x ∈ 𝓞 𝔹_{n+1}` decomposes uniquely as `a + X_{n+1} · b` with
`a, b ∈ 𝓞 𝔹_n`. -/
theorem existsUnique_add_z2Gen_mul (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow (n + 3))) :
    ∃! p : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) × 𝓞 (realCyclotomicFieldTwoPow (n + 2)),
      x = twoPowTowerRingHom n p.1 + z2Gen (n + 1) * twoPowTowerRingHom n p.2 := by
  have hex : ∃ a b : 𝓞 (realCyclotomicFieldTwoPow (n + 2)),
      x = twoPowTowerRingHom n a + z2Gen (n + 1) * twoPowTowerRingHom n b := by
    let B := twoPowChebyshevBasis (n + 3) (by omega)
    have hbasis : ∀ i : Fin (2 ^ (n + 3 - 2)),
        ∃ a b : 𝓞 (realCyclotomicFieldTwoPow (n + 2)),
          B i = twoPowTowerRingHom n a + z2Gen (n + 1) * twoPowTowerRingHom n b := by
      intro i
      rw [twoPowChebyshevBasis_apply, twoPowChebyshevBasisFun_def]
      split_ifs with hi0
      · exact ⟨1, 0, by simp⟩
      · rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨twoPowS (n + 2) (k : ℤ), 0, ?_⟩
          rw [map_zero, mul_zero, add_zero, twoPowTowerRingHom_twoPowS]
          congr 1; omega
        · obtain ⟨b, hb⟩ := exists_odd_twoPowS_eq_z2Gen_mul n k
          refine ⟨0, b, ?_⟩
          rw [map_zero, zero_add, ← hb]
          congr 1; omega
    choose fa fb hfab using hbasis
    refine ⟨∑ i, (B.repr x i : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) * fa i,
      ∑ i, (B.repr x i : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) * fb i, ?_⟩
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul, hfab i, map_mul, map_mul, map_intCast, mul_add]
    ring
  obtain ⟨a, b, hab⟩ := hex
  refine ⟨(a, b), hab, ?_⟩
  rintro ⟨a', b'⟩ h'
  have hfield : twoPowTowerEmb n a' + (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
        twoPowTowerEmb n b' =
      twoPowTowerEmb n a + (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
        twoPowTowerEmb n b := by
    have h0 := congrArg RingOfIntegers.val (h'.symm.trans hab)
    simpa [coe_twoPowTowerRingHom] using h0
  obtain ⟨ha, hb⟩ := add_z2Gen_mul_injective_field n hfield
  exact Prod.ext (RingOfIntegers.coe_injective ha) (RingOfIntegers.coe_injective hb)

theorem mapAlgEquiv_z2Tau_eq_self_iff (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow (n + 3))) :
    RingOfIntegers.mapAlgEquiv (z2Tau n) x = x ↔
      ∃ a : 𝓞 (realCyclotomicFieldTwoPow (n + 2)), x = twoPowTowerRingHom n a := by
  constructor
  · intro hfix
    obtain ⟨⟨a, b⟩, hab, _⟩ := existsUnique_add_z2Gen_mul n x
    have h1 := hfix
    rw [hab, map_add, map_mul, mapAlgEquiv_z2Tau_twoPowTowerRingHom, mapAlgEquiv_z2Tau_z2Gen,
      neg_mul] at h1
    have hfield : twoPowTowerEmb n a + (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
          twoPowTowerEmb n (-b) =
        twoPowTowerEmb n a + (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
          twoPowTowerEmb n b := by
      have h0 := congrArg RingOfIntegers.val h1
      simpa [coe_twoPowTowerRingHom, sub_eq_add_neg, mul_neg] using h0
    have hb0 : (-b : realCyclotomicFieldTwoPow (n + 2)) = b :=
      (add_z2Gen_mul_injective_field n hfield).2
    have hb : b = 0 := by
      apply RingOfIntegers.coe_injective
      have : (2 : realCyclotomicFieldTwoPow (n + 2)) * (b : realCyclotomicFieldTwoPow (n + 2)) =
          0 := by linear_combination -hb0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    exact ⟨a, by rw [hab, hb, map_zero, mul_zero, add_zero]⟩
  · rintro ⟨a, rfl⟩
    exact mapAlgEquiv_z2Tau_twoPowTowerRingHom n a

theorem z2Tau_eq_self_iff (n : ℕ) (x : realCyclotomicFieldTwoPow (n + 3)) :
    z2Tau n x = x ↔ ∃ a : realCyclotomicFieldTwoPow (n + 2), x = twoPowTowerEmb n a := by
  constructor
  · intro hfix
    obtain ⟨y, d, hd0, hxy⟩ := IsFractionRing.div_surjective
      (A := 𝓞 (realCyclotomicFieldTwoPow (n + 3))) x
    have hd_ne : (d : realCyclotomicFieldTwoPow (n + 3)) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero hd0 (RingOfIntegers.coe_injective (by simpa using h0))
    let d' : 𝓞 (realCyclotomicFieldTwoPow (n + 3)) := d * RingOfIntegers.mapAlgEquiv (z2Tau n) d
    let y' : 𝓞 (realCyclotomicFieldTwoPow (n + 3)) := y * RingOfIntegers.mapAlgEquiv (z2Tau n) d
    have hd'_fix : RingOfIntegers.mapAlgEquiv (z2Tau n) d' = d' := by
      dsimp only [d']
      rw [map_mul, show RingOfIntegers.mapAlgEquiv (z2Tau n)
          (RingOfIntegers.mapAlgEquiv (z2Tau n) d) = d from
        RingOfIntegers.coe_injective (z2Tau_apply_z2Tau n d), mul_comm]
    obtain ⟨d₀, hd₀⟩ := (mapAlgEquiv_z2Tau_eq_self_iff n d').mp hd'_fix
    have hd'_ne : (d' : realCyclotomicFieldTwoPow (n + 3)) ≠ 0 :=
      mul_ne_zero hd_ne ((map_ne_zero_iff _ (z2Tau n).injective).mpr hd_ne)
    have hy'x : (y' : realCyclotomicFieldTwoPow (n + 3)) =
        x * (d' : realCyclotomicFieldTwoPow (n + 3)) := by
      have hy : (y : realCyclotomicFieldTwoPow (n + 3)) =
          x * (d : realCyclotomicFieldTwoPow (n + 3)) :=
        ((eq_div_iff hd_ne).mp hxy.symm).symm
      change (y : realCyclotomicFieldTwoPow (n + 3)) * z2Tau n d =
        x * ((d : realCyclotomicFieldTwoPow (n + 3)) * z2Tau n d)
      rw [hy, mul_assoc]
    have hy'_fix : RingOfIntegers.mapAlgEquiv (z2Tau n) y' = y' := by
      apply RingOfIntegers.coe_injective
      change z2Tau n (y' : realCyclotomicFieldTwoPow (n + 3)) =
        (y' : realCyclotomicFieldTwoPow (n + 3))
      rw [hy'x, map_mul, hfix, show z2Tau n (d' : realCyclotomicFieldTwoPow (n + 3)) =
        (d' : realCyclotomicFieldTwoPow (n + 3)) from congrArg RingOfIntegers.val hd'_fix]
    obtain ⟨y₀, hy₀⟩ := (mapAlgEquiv_z2Tau_eq_self_iff n y').mp hy'_fix
    refine ⟨(y₀ : realCyclotomicFieldTwoPow (n + 2)) / (d₀ : realCyclotomicFieldTwoPow (n + 2)), ?_⟩
    rw [map_div₀, ← coe_twoPowTowerRingHom, ← coe_twoPowTowerRingHom, ← hy₀, ← hd₀]
    exact eq_div_of_mul_eq hd'_ne hy'x.symm
  · rintro ⟨a, rfl⟩
    exact z2Tau_twoPowTowerEmb n a

private lemma exists_relNorm_field (n : ℕ) (x : realCyclotomicFieldTwoPow (n + 3)) :
    ∃ a : realCyclotomicFieldTwoPow (n + 2), x * z2Tau n x = twoPowTowerEmb n a := by
  refine (z2Tau_eq_self_iff n (x * z2Tau n x)).mp ?_
  rw [map_mul, z2Tau_apply_z2Tau, mul_comm]

/-- Relative norm `N_{n+1/n} : 𝔹_{n+1} →* 𝔹_n` given by `x ↦ x · τ_{n+1}(x)`. -/
noncomputable def relNorm (n : ℕ) :
    realCyclotomicFieldTwoPow (n + 3) →* realCyclotomicFieldTwoPow (n + 2) where
  toFun x := (exists_relNorm_field n x).choose
  map_one' := twoPowTowerEmb_injective n <| by
    rw [← (exists_relNorm_field n 1).choose_spec, map_one, one_mul, map_one]
  map_mul' x y := twoPowTowerEmb_injective n <| by
    have hxy := (exists_relNorm_field n (x * y)).choose_spec.symm
    have hx := (exists_relNorm_field n x).choose_spec.symm
    have hy := (exists_relNorm_field n y).choose_spec.symm
    calc twoPowTowerEmb n (exists_relNorm_field n (x * y)).choose
        = x * y * z2Tau n (x * y) := hxy
      _ = (x * z2Tau n x) * (y * z2Tau n y) := by rw [map_mul]; ring
      _ = twoPowTowerEmb n (exists_relNorm_field n x).choose *
            twoPowTowerEmb n (exists_relNorm_field n y).choose := by rw [hx, hy]
      _ = twoPowTowerEmb n ((exists_relNorm_field n x).choose *
            (exists_relNorm_field n y).choose) := (map_mul _ _ _).symm

@[simp] theorem twoPowTowerEmb_relNorm (n : ℕ) (x : realCyclotomicFieldTwoPow (n + 3)) :
    twoPowTowerEmb n (relNorm n x) = x * z2Tau n x :=
  (exists_relNorm_field n x).choose_spec.symm

private lemma exists_relNorm_int (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow (n + 3))) :
    ∃ a : 𝓞 (realCyclotomicFieldTwoPow (n + 2)),
      x * RingOfIntegers.mapAlgEquiv (z2Tau n) x = twoPowTowerRingHom n a := by
  refine (mapAlgEquiv_z2Tau_eq_self_iff n _).mp ?_
  rw [map_mul, show RingOfIntegers.mapAlgEquiv (z2Tau n)
      (RingOfIntegers.mapAlgEquiv (z2Tau n) x) = x from
    RingOfIntegers.coe_injective (z2Tau_apply_z2Tau n x), mul_comm]

/-- Integral relative norm `N_{n+1/n} : 𝓞 𝔹_{n+1} →* 𝓞 𝔹_n`. -/
noncomputable def relNormInt (n : ℕ) :
    𝓞 (realCyclotomicFieldTwoPow (n + 3)) →* 𝓞 (realCyclotomicFieldTwoPow (n + 2)) where
  toFun x := (exists_relNorm_int n x).choose
  map_one' := twoPowTowerRingHom_injective n <| by
    rw [← (exists_relNorm_int n 1).choose_spec, map_one, one_mul, map_one]
  map_mul' x y := twoPowTowerRingHom_injective n <| by
    have hxy := (exists_relNorm_int n (x * y)).choose_spec.symm
    have hx := (exists_relNorm_int n x).choose_spec.symm
    have hy := (exists_relNorm_int n y).choose_spec.symm
    calc twoPowTowerRingHom n (exists_relNorm_int n (x * y)).choose
        = x * y * RingOfIntegers.mapAlgEquiv (z2Tau n) (x * y) := hxy
      _ = (x * RingOfIntegers.mapAlgEquiv (z2Tau n) x) *
            (y * RingOfIntegers.mapAlgEquiv (z2Tau n) y) := by rw [map_mul]; ring
      _ = twoPowTowerRingHom n (exists_relNorm_int n x).choose *
            twoPowTowerRingHom n (exists_relNorm_int n y).choose := by rw [hx, hy]
      _ = twoPowTowerRingHom n ((exists_relNorm_int n x).choose *
            (exists_relNorm_int n y).choose) := (map_mul _ _ _).symm

@[simp] theorem twoPowTowerRingHom_relNormInt (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow (n + 3))) :
    twoPowTowerRingHom n (relNormInt n x) = x * RingOfIntegers.mapAlgEquiv (z2Tau n) x :=
  (exists_relNorm_int n x).choose_spec.symm

@[simp] theorem coe_relNormInt (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow (n + 3))) :
    (relNormInt n x : realCyclotomicFieldTwoPow (n + 2)) = relNorm n x := by
  apply twoPowTowerEmb_injective n
  rw [← coe_twoPowTowerRingHom, twoPowTowerRingHom_relNormInt, twoPowTowerEmb_relNorm]
  rfl

theorem relNormInt_add_z2Gen_mul (n : ℕ) (a b : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) :
    relNormInt n (twoPowTowerRingHom n a + z2Gen (n + 1) * twoPowTowerRingHom n b) =
      a ^ 2 - (z2Gen n + 2) * b ^ 2 := by
  apply twoPowTowerRingHom_injective n
  rw [twoPowTowerRingHom_relNormInt, map_add, map_mul, mapAlgEquiv_z2Tau_twoPowTowerRingHom,
    mapAlgEquiv_z2Tau_twoPowTowerRingHom, mapAlgEquiv_z2Tau_z2Gen, map_sub, map_pow, map_mul,
    map_pow, ← z2Gen_sq]
  ring

@[simp] theorem relNormInt_neg (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow (n + 3))) :
    relNormInt n (-x) = relNormInt n x := by
  apply twoPowTowerRingHom_injective n
  rw [twoPowTowerRingHom_relNormInt, twoPowTowerRingHom_relNormInt, map_neg, neg_mul_neg]

/-- Unit-group relative norm `N_{n+1/n} : (𝓞 𝔹_{n+1})ˣ →* (𝓞 𝔹_n)ˣ`. -/
noncomputable def relNormUnit (n : ℕ) :
    (𝓞 (realCyclotomicFieldTwoPow (n + 3)))ˣ →* (𝓞 (realCyclotomicFieldTwoPow (n + 2)))ˣ :=
  Units.map (relNormInt n)

theorem relNormUnit_def (n : ℕ) : relNormUnit n = Units.map (relNormInt n) := by rfl

@[simp] theorem coe_relNormUnit (n : ℕ) (u : (𝓞 (realCyclotomicFieldTwoPow (n + 3)))ˣ) :
    (relNormUnit n u : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) = relNormInt n u := by rfl

@[simp] theorem relNormUnit_neg_one (n : ℕ) :
    relNormUnit n (-1 : (𝓞 (realCyclotomicFieldTwoPow (n + 3)))ˣ) = 1 := by
  apply Units.ext
  rw [coe_relNormUnit, Units.val_neg, Units.val_one, relNormInt_neg, map_one, Units.val_one]

private lemma gal_realCyclotomicFieldTwoPow_comm (k : ℕ)
    (σ τ : Gal(realCyclotomicFieldTwoPow k/ℚ)) : σ * τ = τ * σ :=
  IsMulCommutative.is_comm.comm σ τ

theorem relNormInt_mapAlgEquiv_eq_neg_one (n : ℕ)
    (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ))
    {x : 𝓞 (realCyclotomicFieldTwoPow (n + 3))} (hx : relNormInt n x = -1) :
    relNormInt n (RingOfIntegers.mapAlgEquiv σ x) = -1 := by
  apply twoPowTowerRingHom_injective n
  rw [twoPowTowerRingHom_relNormInt, map_neg, map_one]
  apply RingOfIntegers.coe_injective
  have hστ : z2Tau n (σ (x : realCyclotomicFieldTwoPow (n + 3))) =
      σ (z2Tau n (x : realCyclotomicFieldTwoPow (n + 3))) := by
    change (z2Tau n * σ) (x : realCyclotomicFieldTwoPow (n + 3)) =
      (σ * z2Tau n) (x : realCyclotomicFieldTwoPow (n + 3))
    rw [gal_realCyclotomicFieldTwoPow_comm]
  have hprod : (x : realCyclotomicFieldTwoPow (n + 3)) *
      z2Tau n (x : realCyclotomicFieldTwoPow (n + 3)) = -1 := by
    have h0 := congrArg RingOfIntegers.val (twoPowTowerRingHom_relNormInt n x)
    rw [hx, map_neg, map_one] at h0
    exact h0.symm
  change σ (x : realCyclotomicFieldTwoPow (n + 3)) *
      z2Tau n (σ (x : realCyclotomicFieldTwoPow (n + 3))) = -1
  rw [hστ, ← map_mul, hprod, map_neg, map_one]

end RelativeGaloisAndNorm

/-! ### 3. Horie / Weber Normal Unit `η_n` -/

section HorieUnit

/-- The Horie unit (Weber normal unit) `η_n = 1 + ∑_{k=1}^{2^n - 1} 2 cos(kπ / 2^{n+1})`
in `𝓞 (realCyclotomicFieldTwoPow (n + 2))`. -/
noncomputable def horieUnit (n : ℕ) : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) :=
  1 + ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), twoPowS (n + 2) (k : ℤ)

theorem horieUnit_def (n : ℕ) :
    horieUnit n = 1 + ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), twoPowS (n + 2) (k : ℤ) := by rfl

@[simp] theorem horieUnit_zero : horieUnit 0 = 1 := by
  simp [horieUnit_def]

theorem horieUnit_one : horieUnit 1 = 1 + z2Gen 1 := by
  simp [horieUnit_def, z2Gen_def]

theorem realTwoPowEmbedding_horieUnit (n : ℕ) :
    realTwoPowEmbedding (n + 2) (horieUnit n : realCyclotomicFieldTwoPow (n + 2)) =
      1 + ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1),
        2 * Real.cos (Real.pi * (k : ℝ) / (2 ^ (n + 1) : ℝ)) := by
  have h1 : (horieUnit n : realCyclotomicFieldTwoPow (n + 2)) =
      1 + ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1),
        (twoPowS (n + 2) (k : ℤ) : realCyclotomicFieldTwoPow (n + 2)) := by
    rw [horieUnit_def]; push_cast; rfl
  rw [h1, map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa using realTwoPowEmbedding_twoPowS_eq_two_mul_cos_pi_div_half (n := n + 2) (by omega) (k : ℤ)

theorem one_lt_realTwoPowEmbedding_horieUnit {n : ℕ} (hn : 1 ≤ n) :
    1 < realTwoPowEmbedding (n + 2) (horieUnit n : realCyclotomicFieldTwoPow (n + 2)) := by
  rw [realTwoPowEmbedding_horieUnit]
  have h2n : 2 ≤ 2 ^ n := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hsum : 0 < ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1),
      2 * Real.cos (Real.pi * (k : ℝ) / (2 ^ (n + 1) : ℝ)) := by
    apply Finset.sum_pos
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk2 : (k : ℝ) < (2 ^ n : ℝ) := by
        have : k < 2 ^ n := by omega
        exact_mod_cast this
      have hpow : (2 ^ (n + 1) : ℝ) = 2 * (2 ^ n : ℝ) := by rw [pow_succ]; ring
      have hpos : 0 < Real.cos (Real.pi * (k : ℝ) / (2 ^ (n + 1) : ℝ)) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor
        · have : 0 < Real.pi * (k : ℝ) / (2 ^ (n + 1) : ℝ) := by positivity
          have : 0 < Real.pi / 2 := by positivity
          linarith
        · rw [hpow, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_pos]
      linarith
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  linarith

/-- Key telescoping identity for `η_n` in `CyclotomicField (2 ^ (n + 2)) ℚ`:
`η_n · (1 - ζ) = -ζ^{2^n} · (1 + ζ)`. -/
theorem horieUnit_coe_mul_one_sub_zeta (n : ℕ) :
    ((horieUnit n : realCyclotomicFieldTwoPow (n + 2)) : CyclotomicField (2 ^ (n + 2)) ℚ) *
        (1 - twoPowZeta (n + 2)) =
      -twoPowZeta (n + 2) ^ (2 ^ n) * (1 + twoPowZeta (n + 2)) := by
  let ζ := twoPowZeta (n + 2)
  have hζ0 : ζ ≠ 0 := twoPowZeta_ne_zero (n + 2)
  have hhalf : ζ ^ (2 ^ (n + 1)) = -1 := by simpa using twoPowZeta_pow_half (n + 2) (by omega)
  have hinv_pow : ζ ^ (-(2 ^ n : ℤ)) = -(ζ ^ (2 ^ n)) := by
    apply mul_right_cancel₀ (pow_ne_zero (2 ^ n) hζ0)
    rw [← zpow_natCast ζ (2 ^ n), ← zpow_add₀ hζ0, show -(2 ^ n : ℤ) + ((2 ^ n : ℕ) : ℤ) = 0 by
        push_cast; ring,
      zpow_zero, neg_mul, zpow_natCast, ← pow_add,
      show 2 ^ n + 2 ^ n = 2 ^ (n + 1) by rw [pow_succ]; ring, hhalf, neg_neg]
  have hcoe : ((horieUnit n : realCyclotomicFieldTwoPow (n + 2)) :
        CyclotomicField (2 ^ (n + 2)) ℚ) =
      1 + ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), (ζ ^ (k : ℤ) + ζ ^ (-(k : ℤ))) := by
    rw [horieUnit_def]; push_cast; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ coe_twoPowS (n + 2) (k : ℤ)
  change ((horieUnit n : realCyclotomicFieldTwoPow (n + 2)) :
        CyclotomicField (2 ^ (n + 2)) ℚ) * (1 - ζ) = -ζ ^ (2 ^ n) * (1 + ζ)
  rw [hcoe, add_mul, one_mul, Finset.sum_mul]
  have hdist : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), (ζ ^ (k : ℤ) + ζ ^ (-(k : ℤ))) * (1 - ζ) =
      (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), ζ ^ (k : ℤ) * (1 - ζ)) +
      (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), ζ ^ (-(k : ℤ)) * (1 - ζ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ add_mul _ _ _
  rw [hdist]
  have hm : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  have hsum1 : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), ζ ^ (k : ℤ) * (1 - ζ) = ζ - ζ ^ (2 ^ n) := by
    have hshift : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), ζ ^ (k : ℤ) * (1 - ζ) =
        ∑ j ∈ Finset.range (2 ^ n - 1), (ζ ^ (j + 1) - ζ ^ (j + 2)) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rw [zpow_natCast, mul_sub, mul_one]
        exact congrArg (ζ ^ (j + 1) - ·) (pow_succ ζ (j + 1))
    rw [hshift, Finset.sum_range_sub' (fun k ↦ ζ ^ (k + 1)), hm, pow_one]
  have hsum2 : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), ζ ^ (-(k : ℤ)) * (1 - ζ) =
      ζ ^ (-((2 ^ n - 1 : ℕ) : ℤ)) - 1 := by
    have hshift : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), ζ ^ (-(k : ℤ)) * (1 - ζ) =
        ∑ j ∈ Finset.range (2 ^ n - 1),
          (ζ ^ (-((j + 1 : ℕ) : ℤ)) - ζ ^ (-(j : ℤ))) := by
      symm
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rw [mul_sub, mul_one]
        congr 1
        calc ζ ^ (-(j : ℤ)) = ζ ^ (-((j + 1 : ℕ) : ℤ) + 1) := by congr 1; push_cast; ring
          _ = ζ ^ (-((j + 1 : ℕ) : ℤ)) * ζ := by rw [zpow_add₀ hζ0, zpow_one]
    rw [hshift, Finset.sum_range_sub (fun k ↦ ζ ^ (-(k : ℤ))), Nat.cast_zero, neg_zero, zpow_zero]
  rw [hsum1, hsum2]
  have hlast : ζ ^ (-((2 ^ n - 1 : ℕ) : ℤ)) = -(ζ ^ (2 ^ n)) * ζ := by
    have hexp : -((2 ^ n - 1 : ℕ) : ℤ) = -(2 ^ n : ℤ) + 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hexp, zpow_add₀ hζ0, zpow_one, hinv_pow]
  rw [hlast]; ring

/-- `horieUnit (n + 1)` equals the canonical cyclotomic unit
`realCyclotomicUnitTwoPow (n + 3) (twoPowTauUnit n)`. -/
theorem horieUnit_succ_eq_realCyclotomicUnitTwoPow (n : ℕ) :
    horieUnit (n + 1) =
      (realCyclotomicUnitTwoPow (n + 3) (twoPowTauUnit n) :
        𝓞 (realCyclotomicFieldTwoPow (n + 3))) := by
  let ζ := twoPowZeta (n + 3)
  have hζ0 : ζ ≠ 0 := twoPowZeta_ne_zero (n + 3)
  have hhalf : ζ ^ (2 ^ (n + 2)) = -1 := twoPowZeta_pow_half_add3 n
  have h1ζ : (1 : CyclotomicField (2 ^ (n + 3)) ℚ) - ζ ≠ 0 := by
    intro h0
    have hζ1 : ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [hζ1, one_pow] at hhalf; norm_num at hhalf
  apply RingOfIntegers.coe_injective
  apply Subtype.ext
  apply mul_right_cancel₀ h1ζ
  have hL : ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
        CyclotomicField (2 ^ (n + 3)) ℚ) * (1 - ζ) = -ζ ^ (2 ^ (n + 1)) * (1 + ζ) :=
    horieUnit_coe_mul_one_sub_zeta (n + 1)
  have hR := realCyclotomicUnitTwoPow_coe_mul_one_sub_zeta (n := n + 3) (by omega) (twoPowTauUnit n)
  rw [val_twoPowTauUnit] at hR
  have hdiv : (2 ^ (n + 2) + 1) / 2 = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]; omega
  rw [hdiv] at hR
  change ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
        CyclotomicField (2 ^ (n + 3)) ℚ) * (1 - ζ) =
      (((realCyclotomicUnitTwoPow (n + 3) (twoPowTauUnit n) :
          𝓞 (realCyclotomicFieldTwoPow (n + 3))) : realCyclotomicFieldTwoPow (n + 3)) :
        CyclotomicField (2 ^ (n + 3)) ℚ) * (1 - ζ)
  rw [hL, hR]
  have hpow : ζ ^ (2 ^ (n + 2) + 1) = -ζ := by
    calc ζ ^ (2 ^ (n + 2) + 1) = ζ ^ (2 ^ (n + 2)) * ζ := pow_succ ζ (2 ^ (n + 2))
      _ = -ζ := by rw [hhalf, neg_one_mul]
  have hinv : ζ⁻¹ ^ (2 ^ (n + 1)) = -(ζ ^ (2 ^ (n + 1))) := by
    apply mul_right_cancel₀ (pow_ne_zero (2 ^ (n + 1)) hζ0)
    rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow, neg_mul, ← pow_add,
      show 2 ^ (n + 1) + 2 ^ (n + 1) = 2 ^ (n + 2) by rw [pow_succ]; ring, hhalf, neg_neg]
  change -ζ ^ (2 ^ (n + 1)) * (1 + ζ) = ζ⁻¹ ^ (2 ^ (n + 1)) * (1 - ζ ^ (2 ^ (n + 2) + 1))
  rw [hpow, hinv, sub_neg_eq_add]

theorem isUnit_horieUnit (n : ℕ) : IsUnit (horieUnit n) := by
  cases n with
  | zero => simp [horieUnit_zero]
  | succ k =>
    rw [horieUnit_succ_eq_realCyclotomicUnitTwoPow k]
    exact Units.isUnit _

/-- The Horie unit `η_n` bundled as a unit in `(𝓞 (realCyclotomicFieldTwoPow (n + 2)))ˣ`. -/
noncomputable def horieUnitU (n : ℕ) : (𝓞 (realCyclotomicFieldTwoPow (n + 2)))ˣ :=
  (isUnit_horieUnit n).unit

@[simp] theorem coe_horieUnitU (n : ℕ) :
    (horieUnitU n : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) = horieUnit n :=
  (isUnit_horieUnit n).unit_spec

theorem horieUnitU_succ_eq_realCyclotomicUnitTwoPow (n : ℕ) :
    horieUnitU (n + 1) = realCyclotomicUnitTwoPow (n + 3) (twoPowTauUnit n) :=
  Units.ext (by rw [coe_horieUnitU, horieUnit_succ_eq_realCyclotomicUnitTwoPow])

/-- Morisawa–Okazaki (6.1): the relative norm of `η_{n+1}` is `-1`. -/
@[simp] theorem relNormInt_horieUnit (n : ℕ) : relNormInt n (horieUnit (n + 1)) = -1 := by
  apply twoPowTowerRingHom_injective n
  rw [twoPowTowerRingHom_relNormInt, map_neg, map_one]
  apply RingOfIntegers.coe_injective
  apply Subtype.ext
  let ζ := twoPowZeta (n + 3)
  have hhalf : ζ ^ (2 ^ (n + 2)) = -1 := twoPowZeta_pow_half_add3 n
  have h1ζ : (1 : CyclotomicField (2 ^ (n + 3)) ℚ) - ζ ≠ 0 := by
    intro h0
    have hζ1 : ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [hζ1, one_pow] at hhalf; norm_num at hhalf
  have h1pζ : (1 : CyclotomicField (2 ^ (n + 3)) ℚ) + ζ ≠ 0 := by
    intro h0
    have hζ1 : ζ = -1 := eq_neg_of_add_eq_zero_right h0
    have hev : Even (2 ^ (n + 2)) := ⟨2 ^ (n + 1), by rw [pow_succ]; ring⟩
    rw [hζ1, Even.neg_one_pow hev] at hhalf; norm_num at hhalf
  apply mul_right_cancel₀ (mul_ne_zero h1ζ h1pζ)
  have h1 : ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
        CyclotomicField (2 ^ (n + 3)) ℚ) * (1 - ζ) = -ζ ^ (2 ^ (n + 1)) * (1 + ζ) :=
    horieUnit_coe_mul_one_sub_zeta (n + 1)
  have h2 := congrArg (fullZ2Tau n) h1
  simp only [map_mul, map_sub, map_add, map_neg, map_one, map_pow] at h2
  have hτζ : fullZ2Tau n ζ = -ζ := fullZ2Tau_zeta n
  rw [hτζ, sub_neg_eq_add] at h2
  have heven : (-ζ) ^ (2 ^ (n + 1)) = ζ ^ (2 ^ (n + 1)) :=
    Even.neg_pow ⟨2 ^ n, by rw [pow_succ]; ring⟩ ζ
  rw [heven] at h2
  have hsq : (ζ ^ (2 ^ (n + 1))) ^ 2 = -1 := by
    rw [← pow_mul, show 2 ^ (n + 1) * 2 = 2 ^ (n + 2) by rw [pow_succ (n := n + 1)]]
    exact hhalf
  have hlhs : (((horieUnit (n + 1) *
        RingOfIntegers.mapAlgEquiv (z2Tau n) (horieUnit (n + 1)) :
        𝓞 (realCyclotomicFieldTwoPow (n + 3))) : realCyclotomicFieldTwoPow (n + 3)) :
        CyclotomicField (2 ^ (n + 3)) ℚ) =
      ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
        CyclotomicField (2 ^ (n + 3)) ℚ) *
      fullZ2Tau n ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
        CyclotomicField (2 ^ (n + 3)) ℚ) := by
    have hmul : ((horieUnit (n + 1) *
        RingOfIntegers.mapAlgEquiv (z2Tau n) (horieUnit (n + 1)) :
        𝓞 (realCyclotomicFieldTwoPow (n + 3))) : realCyclotomicFieldTwoPow (n + 3)) =
      (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
        z2Tau n (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) := rfl
    rw [hmul, IntermediateField.coe_mul, coe_z2Tau]
  have hrhs : (((-1 : 𝓞 (realCyclotomicFieldTwoPow (n + 3))) :
        realCyclotomicFieldTwoPow (n + 3)) : CyclotomicField (2 ^ (n + 3)) ℚ) = -1 := by
    push_cast; rfl
  rw [hlhs, hrhs]
  calc ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
          CyclotomicField (2 ^ (n + 3)) ℚ) *
        fullZ2Tau n ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
          CyclotomicField (2 ^ (n + 3)) ℚ) * ((1 - ζ) * (1 + ζ))
      = (((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
            CyclotomicField (2 ^ (n + 3)) ℚ) * (1 - ζ)) *
        (fullZ2Tau n ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) :
            CyclotomicField (2 ^ (n + 3)) ℚ) * (1 + ζ)) := by ring
    _ = (-ζ ^ (2 ^ (n + 1)) * (1 + ζ)) * (-ζ ^ (2 ^ (n + 1)) * (1 + -ζ)) := by rw [h1, h2]
    _ = (ζ ^ (2 ^ (n + 1))) ^ 2 * ((1 - ζ) * (1 + ζ)) := by ring
    _ = -1 * ((1 - ζ) * (1 + ζ)) := by rw [hsq]

@[simp] theorem relNormUnit_horieUnitU (n : ℕ) :
    relNormUnit n (horieUnitU (n + 1)) = -1 :=
  Units.ext (by rw [coe_relNormUnit, coe_horieUnitU, relNormInt_horieUnit]; rfl)

private lemma horieUnit_succ_decomp_exists (n : ℕ) :
    ∃ b : 𝓞 (realCyclotomicFieldTwoPow (n + 2)),
      horieUnit (n + 1) = twoPowTowerRingHom n (horieUnit n) +
        z2Gen (n + 1) * twoPowTowerRingHom n b := by
  have hsplit : horieUnit (n + 1) = twoPowTowerRingHom n (horieUnit n) +
      ∑ k ∈ Finset.range (2 ^ n), twoPowS (n + 3) (2 * (k : ℤ) + 1) := by
    have hL : horieUnit (n + 1) =
        1 + ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1) - 1), twoPowS (n + 3) (k : ℤ) :=
      horieUnit_def (n + 1)
    have hR : twoPowTowerRingHom n (horieUnit n) =
        1 + ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), twoPowS (n + 3) (2 * (j : ℤ)) := by
      rw [horieUnit_def n, map_add, map_one, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ twoPowTowerRingHom_twoPowS n (j : ℤ)
    have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1) - 1), twoPowS (n + 3) (k : ℤ) =
        (∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ n - 1), twoPowS (n + 3) (2 * (j : ℤ))) +
          ∑ k ∈ Finset.range (2 ^ n), twoPowS (n + 3) (2 * (k : ℤ) + 1) := by
      have hIcc : Finset.Icc (1 : ℕ) (2 ^ (n + 1) - 1) =
          (Finset.Icc (1 : ℕ) (2 ^ n - 1)).image (fun j ↦ 2 * j) ∪
            (Finset.range (2 ^ n)).image (fun k ↦ 2 * k + 1) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨hm1, hm2⟩
          rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨k, rfl⟩
          · left
            refine ⟨j, ⟨by omega, ?_⟩, by omega⟩
            have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
            have := Nat.one_le_two_pow (n := n)
            omega
          · right
            refine ⟨k, ?_, rfl⟩
            have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
            omega
        · rintro (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨k, hk, rfl⟩)
          · have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
            have := Nat.one_le_two_pow (n := n)
            omega
          · have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
            omega
      have hdisj : Disjoint ((Finset.Icc (1 : ℕ) (2 ^ n - 1)).image (fun j ↦ 2 * j))
          ((Finset.range (2 ^ n)).image (fun k ↦ 2 * k + 1)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        rcases Finset.mem_image.mp hm1 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp hm2 with ⟨k, _, hjk⟩
        omega
      rw [hIcc, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h ↦ by omega),
        Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [hL, hR, hsum, ← add_assoc]
  choose fb hfb using exists_odd_twoPowS_eq_z2Gen_mul n
  refine ⟨∑ k ∈ Finset.range (2 ^ n), fb k, ?_⟩
  rw [hsplit, map_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ hfb k

/-- The unique `b ∈ 𝓞 𝔹_n` such that `η_{n+1} = η_n + X_{n+1} · b`, i.e.,
`b = (η_{n+1} - η_n) / X_{n+1}`. -/
noncomputable def horieOddQuot (n : ℕ) : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) :=
  (horieUnit_succ_decomp_exists n).choose

theorem horieUnit_succ_eq_add_z2Gen_mul (n : ℕ) :
    horieUnit (n + 1) = twoPowTowerRingHom n (horieUnit n) +
      z2Gen (n + 1) * twoPowTowerRingHom n (horieOddQuot n) :=
  (horieUnit_succ_decomp_exists n).choose_spec

theorem horieUnit_sq_sub_eq_neg_one (n : ℕ) :
    horieUnit n ^ 2 - (z2Gen n + 2) * horieOddQuot n ^ 2 = -1 := by
  have h := relNormInt_horieUnit n
  rw [horieUnit_succ_eq_add_z2Gen_mul, relNormInt_add_z2Gen_mul] at h
  exact h

theorem horieOddQuot_ne_zero (n : ℕ) : horieOddQuot n ≠ 0 := by
  intro h0
  have h := congrArg (fun x : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) ↦
    realTwoPowEmbedding (n + 2) (x : realCyclotomicFieldTwoPow (n + 2)))
    (horieUnit_sq_sub_eq_neg_one n)
  rw [h0] at h
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (realTwoPowEmbedding (n + 2)
    (horieUnit n : realCyclotomicFieldTwoPow (n + 2)))]

end HorieUnit

/-! ### 4. Yoshizaki's `(1, 2)`-Type Expansion and Theorem `\label{pcfofXn}` -/

section PCFExpansions

/-- The `𝓞 𝔹_n`-element `2 / (1 + X_n)` appearing in Yoshizaki's `(1, 2)`-type PCF expansion. -/
noncomputable def yoshizakiElem (n : ℕ) : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) :=
  2 * (((twoPowDUnit (n + 2) (by omega) 1 odd_one)⁻¹ :
    (𝓞 (realCyclotomicFieldTwoPow (n + 2)))ˣ) : 𝓞 (realCyclotomicFieldTwoPow (n + 2)))

theorem realTwoPowEmbedding_yoshizakiElem (n : ℕ) :
    realTwoPowEmbedding (n + 2) (yoshizakiElem n : realCyclotomicFieldTwoPow (n + 2)) =
      2 / (1 + realTwoPowEmbedding (n + 2) (z2Gen n : realCyclotomicFieldTwoPow (n + 2))) := by
  have hmul : yoshizakiElem n * (1 + z2Gen n) = 2 := by
    rw [yoshizakiElem, z2Gen_def, ← twoPowD_def, ← val_twoPowDUnit (n + 2) (by omega) 1 odd_one,
      mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hpos : 0 < 1 + realTwoPowEmbedding (n + 2)
      (z2Gen n : realCyclotomicFieldTwoPow (n + 2)) := by
    linarith [realTwoPowEmbedding_z2Gen_nonneg n]
  have hemb := congrArg (fun x : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) ↦
    realTwoPowEmbedding (n + 2) (x : realCyclotomicFieldTwoPow (n + 2))) hmul
  simp only [map_mul, map_add, map_one, map_ofNat] at hemb
  exact (eq_div_iff hpos.ne').mpr hemb

/-- **Yoshizaki's Theorem 3.4** (`arXiv:2208.08347v1`, Section 5.1):
for every `n : ℕ`, `X_{n+1} = [1, \overline{2 / (1 + X_n), 2}]`. -/
theorem yoshizaki_theorem_3_4 (n : ℕ) :
    PCFConvergesTo [1]
      [realTwoPowEmbedding (n + 2) (yoshizakiElem n : realCyclotomicFieldTwoPow (n + 2)), 2]
      (by simp)
      (realTwoPowEmbedding (n + 3) (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))) := by
  set β : ℝ := realTwoPowEmbedding (n + 3) (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))
  set x₁ : ℝ := realTwoPowEmbedding (n + 2) (yoshizakiElem n : realCyclotomicFieldTwoPow (n + 2))
  have hβ_pos : 0 < β := realTwoPowEmbedding_z2Gen_pos (n := n + 1) (by omega)
  have hX_nonneg : 0 ≤ realTwoPowEmbedding (n + 2)
      (z2Gen n : realCyclotomicFieldTwoPow (n + 2)) := realTwoPowEmbedding_z2Gen_nonneg n
  have hx₁_eq : x₁ = 2 / (1 + realTwoPowEmbedding (n + 2)
      (z2Gen n : realCyclotomicFieldTwoPow (n + 2))) := realTwoPowEmbedding_yoshizakiElem n
  have hx₁_pos : 0 < x₁ := by rw [hx₁_eq]; positivity
  have hβ_sq : β ^ 2 = realTwoPowEmbedding (n + 2)
      (z2Gen n : realCyclotomicFieldTwoPow (n + 2)) + 2 := by
    have h0 := congrArg (fun x : 𝓞 (realCyclotomicFieldTwoPow (n + 3)) ↦
      realTwoPowEmbedding (n + 3) (x : realCyclotomicFieldTwoPow (n + 3))) (z2Gen_sq n)
    simp only [map_pow, realTwoPowEmbedding_twoPowTowerRingHom, map_add, map_ofNat] at h0
    exact h0
  have hV : InPCFVariety (β ^ 2) [1] [x₁, 2] := by
    rw [inPCFVariety_one_two_iff]
    constructor
    · ring
    · rw [hβ_sq, hx₁_eq]
      have hden : 1 + realTwoPowEmbedding (n + 2)
          (z2Gen n : realCyclotomicFieldTwoPow (n + 2)) ≠ 0 := by linarith
      field_simp [hden]
      ring
  have hE00 : pcfMatrixE [1] [x₁, 2] 0 0 = x₁ + 1 := by
    rw [pcfMatrixE_one_two]; simp
  have hE10 : pcfMatrixE [1] [x₁, 2] 1 0 = x₁ := by
    rw [pcfMatrixE_one_two]; simp
  have hpos : 0 < pcfMatrixE [1] [x₁, 2] 0 0 * pcfMatrixE [1] [x₁, 2] 1 0 * β := by
    rw [hE00, hE10]; positivity
  have hconv := pcfConvergesTo_of_inPCFVariety (pre := [1]) (per := [x₁, 2]) (by simp)
    hβ_pos.ne' hV (by rw [hE00]; linarith) (by rw [hE10]; linarith) (fun r ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
      fin_cases r
      · simp only [zero_add, List.take_succ_cons, List.take_zero, List.cons_append,
          List.nil_append, continuantMatrix_cons, continuantMatrix_nil, mul_one,
          simpStepMatrix_def, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
        positivity
      · simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
          continuantMatrix_cons, continuantMatrix_nil, mul_one, simpStepMatrix_def,
          Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
        nlinarith)
  rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)] at hconv

/-- First partial quotient `a₁ = ((η_{n+1} - η_n) X_{n+1} - 1) / η_n` in `𝓞 𝔹_n`. -/
noncomputable def z2PCF_a1 (n : ℕ) : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) :=
  ((z2Gen n + 2) * horieOddQuot n - 1) *
    (((horieUnitU n)⁻¹ : (𝓞 (realCyclotomicFieldTwoPow (n + 2)))ˣ) :
      𝓞 (realCyclotomicFieldTwoPow (n + 2)))

/-- Second partial quotient `a₂ = η_n` in `𝓞 𝔹_n`. -/
noncomputable def z2PCF_a2 (n : ℕ) : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) :=
  horieUnit n

/-- Third partial quotient `a₃ = ((η_{n+1} - η_n) / X_{n+1} - 1) / η_n` in `𝓞 𝔹_n`. -/
noncomputable def z2PCF_a3 (n : ℕ) : 𝓞 (realCyclotomicFieldTwoPow (n + 2)) :=
  (horieOddQuot n - 1) *
    (((horieUnitU n)⁻¹ : (𝓞 (realCyclotomicFieldTwoPow (n + 2)))ˣ) :
      𝓞 (realCyclotomicFieldTwoPow (n + 2)))

theorem z2PCF_a2_mul_a3_add_one (n : ℕ) :
    z2PCF_a2 n * z2PCF_a3 n + 1 = horieOddQuot n := by
  rw [z2PCF_a2, z2PCF_a3, ← coe_horieUnitU]
  let u := horieUnitU n
  calc (u : 𝓞 _) * ((horieOddQuot n - 1) * ((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _)) + 1
      = (horieOddQuot n - 1) * (((u : 𝓞 _) * ((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _))) + 1 := by ring
    _ = horieOddQuot n := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]; ring

theorem z2PCF_a1_mul_a2_add_one (n : ℕ) :
    z2PCF_a1 n * z2PCF_a2 n + 1 = (z2Gen n + 2) * horieOddQuot n := by
  rw [z2PCF_a1, z2PCF_a2, ← coe_horieUnitU]
  let u := horieUnitU n
  calc (((z2Gen n + 2) * horieOddQuot n - 1) * ((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _)) * (u : 𝓞 _) + 1
      = ((z2Gen n + 2) * horieOddQuot n - 1) *
          (((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _) * (u : 𝓞 _)) + 1 := by ring
    _ = (z2Gen n + 2) * horieOddQuot n := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]; ring

theorem z2PCF_E00 (n : ℕ) :
    z2PCF_a1 n * z2PCF_a2 n * z2PCF_a3 n + z2PCF_a1 n + z2PCF_a3 n = horieUnit n := by
  have h1 : z2PCF_a1 n * z2PCF_a2 n * z2PCF_a3 n + z2PCF_a1 n + z2PCF_a3 n =
      z2PCF_a1 n * (z2PCF_a2 n * z2PCF_a3 n + 1) + z2PCF_a3 n := by ring
  rw [h1, z2PCF_a2_mul_a3_add_one, z2PCF_a1, z2PCF_a3]
  have hsq : (z2Gen n + 2) * horieOddQuot n ^ 2 - 1 = horieUnit n ^ 2 := by
    linear_combination -horieUnit_sq_sub_eq_neg_one n
  let u := horieUnitU n
  calc (((z2Gen n + 2) * horieOddQuot n - 1) * ((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _)) * horieOddQuot n +
        (horieOddQuot n - 1) * ((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _)
      = ((z2Gen n + 2) * horieOddQuot n ^ 2 - 1) * ((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _) := by ring
    _ = horieUnit n ^ 2 * ((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _) := by rw [hsq]
    _ = (u : 𝓞 _) * ((u : 𝓞 _) * ((u⁻¹ : (𝓞 _)ˣ) : 𝓞 _)) := by
          rw [← coe_horieUnitU]; ring
    _ = horieUnit n := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, coe_horieUnitU]

/-- `(a₁, a₂, a₃) ∈ V(X_{n+1})_{0, 3}(𝓞 𝔹_n)`. -/
theorem inPCFVariety_z2PCF (n : ℕ) :
    InPCFVariety (z2Gen n + 2) [] [z2PCF_a1 n, z2PCF_a2 n, z2PCF_a3 n] := by
  rw [inPCFVariety_zero_three_iff]
  constructor
  · have h := z2PCF_E00 n
    have ha2 : z2PCF_a2 n = horieUnit n := rfl
    linear_combination ha2 - h
  · rw [z2PCF_a1_mul_a2_add_one, z2PCF_a2_mul_a3_add_one]

/-- Field-level formula `twoPowTowerEmb n (z2PCF_a1 n) = ((η_{n+1} - η_n) X_{n+1} - 1) / η_n`. -/
theorem twoPowTowerEmb_z2PCF_a1 (n : ℕ) :
    twoPowTowerEmb n (z2PCF_a1 n : realCyclotomicFieldTwoPow (n + 2)) =
      (((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) -
          twoPowTowerEmb n (horieUnit n : realCyclotomicFieldTwoPow (n + 2))) *
          (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) - 1) /
        twoPowTowerEmb n (horieUnit n : realCyclotomicFieldTwoPow (n + 2)) := by
  have hη_ne : twoPowTowerEmb n (horieUnit n : realCyclotomicFieldTwoPow (n + 2)) ≠ 0 := by
    refine (map_ne_zero_iff (twoPowTowerEmb n) (twoPowTowerEmb_injective n)).mpr ?_
    intro h0
    have h2 : horieUnit n = 0 := RingOfIntegers.coe_injective (by simpa using h0)
    have hu := isUnit_horieUnit n
    rw [h2] at hu
    exact not_isUnit_zero hu
  refine (eq_div_iff hη_ne).mpr ?_
  have hmul : z2PCF_a1 n * horieUnit n = (z2Gen n + 2) * horieOddQuot n - 1 := by
    have h := z2PCF_a1_mul_a2_add_one n
    have ha2 : z2PCF_a2 n = horieUnit n := rfl
    rw [ha2] at h; linear_combination h
  have hsub : (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) -
      twoPowTowerEmb n (horieUnit n : realCyclotomicFieldTwoPow (n + 2)) =
      (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
        twoPowTowerEmb n (horieOddQuot n : realCyclotomicFieldTwoPow (n + 2)) := by
    have h := congrArg RingOfIntegers.val (horieUnit_succ_eq_add_z2Gen_mul n)
    simp only [map_add, map_mul, coe_twoPowTowerRingHom] at h
    linear_combination h
  have hsq : (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) ^ 2 =
      twoPowTowerEmb n ((z2Gen n + 2 : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) :
        realCyclotomicFieldTwoPow (n + 2)) := by
    have h := congrArg RingOfIntegers.val (z2Gen_sq n)
    simpa [coe_twoPowTowerRingHom] using h
  rw [← map_mul, ← map_mul (algebraMap (𝓞 (realCyclotomicFieldTwoPow (n + 2)))
    (realCyclotomicFieldTwoPow (n + 2))), hmul, hsub]
  simp only [map_sub, map_mul, map_one, ← hsq]
  ring

/-- Field-level formula `twoPowTowerEmb n (z2PCF_a3 n) = ((η_{n+1} - η_n) / X_{n+1} - 1) / η_n`. -/
theorem twoPowTowerEmb_z2PCF_a3 (n : ℕ) :
    twoPowTowerEmb n (z2PCF_a3 n : realCyclotomicFieldTwoPow (n + 2)) =
      (((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) -
          twoPowTowerEmb n (horieUnit n : realCyclotomicFieldTwoPow (n + 2))) /
          (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) - 1) /
        twoPowTowerEmb n (horieUnit n : realCyclotomicFieldTwoPow (n + 2)) := by
  have hη_ne : twoPowTowerEmb n (horieUnit n : realCyclotomicFieldTwoPow (n + 2)) ≠ 0 := by
    refine (map_ne_zero_iff (twoPowTowerEmb n) (twoPowTowerEmb_injective n)).mpr ?_
    intro h0
    have h2 : horieUnit n = 0 := RingOfIntegers.coe_injective (by simpa using h0)
    have hu := isUnit_horieUnit n
    rw [h2] at hu
    exact not_isUnit_zero hu
  have hX_ne : (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) ≠ 0 := by
    intro h0
    exact z2Gen_ne_zero (n := n + 1) (by omega) (RingOfIntegers.coe_injective (by simpa using h0))
  have hdiv : ((horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) -
      twoPowTowerEmb n (horieUnit n : realCyclotomicFieldTwoPow (n + 2))) /
        (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) =
      twoPowTowerEmb n (horieOddQuot n : realCyclotomicFieldTwoPow (n + 2)) := by
    refine (div_eq_iff hX_ne).mpr ?_
    have h := congrArg RingOfIntegers.val (horieUnit_succ_eq_add_z2Gen_mul n)
    simp only [map_add, map_mul, coe_twoPowTowerRingHom] at h
    linear_combination h
  rw [hdiv]
  refine (eq_div_iff hη_ne).mpr ?_
  have hmul : z2PCF_a3 n * horieUnit n = horieOddQuot n - 1 := by
    have h := z2PCF_a2_mul_a3_add_one n
    have ha2 : z2PCF_a2 n = horieUnit n := rfl
    rw [ha2] at h; linear_combination h
  rw [← map_mul, ← map_mul (algebraMap (𝓞 (realCyclotomicFieldTwoPow (n + 2)))
    (realCyclotomicFieldTwoPow (n + 2))), hmul]
  simp only [map_sub, map_one]

/-- Real embedding `𝔹_{n+1} →ₐ[ℚ] ℝ` twisted by `σ ∈ Gal(𝔹_{n+1}/ℚ)`. -/
noncomputable def z2Emb (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ)) :
    realCyclotomicFieldTwoPow (n + 3) →ₐ[ℚ] ℝ :=
  (realTwoPowEmbedding (n + 3)).comp σ.toAlgHom

theorem z2Emb_def (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ)) :
    z2Emb n σ = (realTwoPowEmbedding (n + 3)).comp σ.toAlgHom := by rfl

@[simp] theorem z2Emb_apply (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ))
    (x : realCyclotomicFieldTwoPow (n + 3)) :
    z2Emb n σ x = realTwoPowEmbedding (n + 3) (σ x) := by rfl

/-- Restriction of `z2Emb n σ` to `𝓞 𝔹_n` along `twoPowTowerEmb n`. -/
noncomputable def z2BaseEmb (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ)) :
    𝓞 (realCyclotomicFieldTwoPow (n + 2)) →+* ℝ :=
  (z2Emb n σ).toRingHom.comp ((twoPowTowerEmb n).toRingHom.comp
    (algebraMap (𝓞 (realCyclotomicFieldTwoPow (n + 2)))
      (realCyclotomicFieldTwoPow (n + 2))))

theorem z2BaseEmb_def (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ)) :
    z2BaseEmb n σ = (z2Emb n σ).toRingHom.comp ((twoPowTowerEmb n).toRingHom.comp
      (algebraMap (𝓞 (realCyclotomicFieldTwoPow (n + 2)))
        (realCyclotomicFieldTwoPow (n + 2)))) := by rfl

@[simp] theorem z2BaseEmb_apply (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ))
    (x : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) :
    z2BaseEmb n σ x = z2Emb n σ (twoPowTowerEmb n x) := by rfl

theorem z2BaseEmb_one_apply (n : ℕ) (x : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) :
    z2BaseEmb n 1 x = realTwoPowEmbedding (n + 2) x := by
  rw [z2BaseEmb_apply, z2Emb_apply]
  exact realTwoPowEmbedding_twoPowTowerEmb n x

private lemma add_z2Gen_mul_eq_zero_imp (n : ℕ) {a b : realCyclotomicFieldTwoPow (n + 2)}
    (h : twoPowTowerEmb n a + (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
      twoPowTowerEmb n b = 0) : a = 0 ∧ b = 0 := by
  refine add_z2Gen_mul_injective_field n (a₂ := 0) (b₂ := 0) ?_
  rw [map_zero, mul_zero, add_zero]
  exact h

private lemma z2PCF_res_pos_ne_zero (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ))
    (a b : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) (hab : a ≠ 0 ∨ b ≠ 0) :
    z2BaseEmb n σ a +
      z2Emb n σ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) * z2BaseEmb n σ b ≠ 0 := by
  intro h0
  have hcomb : z2Emb n σ (twoPowTowerEmb n (a : realCyclotomicFieldTwoPow (n + 2)) +
      (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
        twoPowTowerEmb n (b : realCyclotomicFieldTwoPow (n + 2))) = 0 := by
    rw [map_add, map_mul]; exact h0
  obtain ⟨ha0, hb0⟩ :=
    add_z2Gen_mul_eq_zero_imp n ((map_eq_zero_iff (z2Emb n σ) (z2Emb n σ).injective).mp hcomb)
  rcases hab with ha | hb
  · exact ha (RingOfIntegers.coe_injective ha0)
  · exact hb (RingOfIntegers.coe_injective hb0)

private lemma z2PCF_res_neg_ne_zero (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ))
    (a b : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) (hab : a ≠ 0 ∨ b ≠ 0) :
    z2BaseEmb n σ a +
      -z2Emb n σ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) * z2BaseEmb n σ b ≠ 0 := by
  intro h0
  have hcomb : z2Emb n σ (twoPowTowerEmb n (a : realCyclotomicFieldTwoPow (n + 2)) +
      (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3)) *
        twoPowTowerEmb n (-(b : realCyclotomicFieldTwoPow (n + 2)))) = 0 := by
    rw [map_add, map_mul, map_neg, map_neg, mul_neg, ← neg_mul]; exact h0
  obtain ⟨ha0, hb0⟩ :=
    add_z2Gen_mul_eq_zero_imp n ((map_eq_zero_iff (z2Emb n σ) (z2Emb n σ).injective).mp hcomb)
  rcases hab with ha | hb
  · exact ha (RingOfIntegers.coe_injective ha0)
  · exact hb (RingOfIntegers.coe_injective (neg_eq_zero.mp hb0))

private lemma z2PCF_sign_iff {u v β t : ℝ} (hsum : u + β * v = t)
    (hprod : (u + β * v) * (u - β * v) = -1) :
    0 < u * v * β ↔ 1 < |t| := by
  set s : ℝ := u - β * v
  have hts : t * s = -1 := by rwa [hsum] at hprod
  have ht0 : t ≠ 0 := by intro h0; rw [h0, zero_mul] at hts; norm_num at hts
  have h4 : 4 * (u * v * β) = t ^ 2 - s ^ 2 := by rw [← hsum]; dsimp only [s]; ring
  have hs_sq : s ^ 2 = (t ^ 2)⁻¹ := by
    have : t ^ 2 * s ^ 2 = 1 := by
      calc t ^ 2 * s ^ 2 = (t * s) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hts]
        _ = 1 := by norm_num
    exact eq_inv_of_mul_eq_one_right this
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
  constructor
  · intro hpos
    have hgt : (t ^ 2)⁻¹ < t ^ 2 := by linarith
    have h1lt : 1 < t ^ 2 * t ^ 2 := by
      have := mul_lt_mul_of_pos_left hgt ht2_pos
      rwa [mul_inv_cancel₀ ht2_pos.ne'] at this
    have ht2_gt : 1 < t ^ 2 := by nlinarith
    rw [← sq_abs] at ht2_gt; nlinarith [abs_nonneg t]
  · intro hgt
    have ht2_gt : 1 < t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hinv_lt : (t ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht2_gt
    linarith

private lemma continuantMatrix_col0_ne_zero {R : Type*} [CommRing R] [IsDomain R] (l : List R) :
    continuantMatrix l 0 0 ≠ 0 ∨ continuantMatrix l 1 0 ≠ 0 := by
  have hdet : (continuantMatrix l).det ≠ 0 := by
    rw [det_continuantMatrix]
    exact pow_ne_zero _ (by norm_num)
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at hdet
  simp at hdet

/-- **Theorem `\label{pcfofXn}` (exact sign formula)** (`arXiv:2208.08347v1`, Section 5.1):
for every `n : ℕ` (corresponding to `n_paper = n + 1 ≥ 1`) and `σ ∈ Gal(𝔹_{n+1}/ℚ)`, the
purely periodic `(0, 3)`-type `ℤ[X_n]`-PCF `[\overline{σ(a₁), σ(a₂), σ(a₃)}]` converges to
`+σ(X_{n+1})` if `|σ(η_{n+1})| > 1` and to `-σ(X_{n+1})` otherwise. -/
theorem pcfofXn_exact (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ)) :
    PCFConvergesTo [] [z2BaseEmb n σ (z2PCF_a1 n), z2BaseEmb n σ (z2PCF_a2 n),
        z2BaseEmb n σ (z2PCF_a3 n)] (by simp)
      (if 1 < |z2Emb n σ (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3))|
        then z2Emb n σ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))
        else -z2Emb n σ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))) := by
  let φ := z2Emb n σ
  let f := z2BaseEmb n σ
  let g : 𝓞 (realCyclotomicFieldTwoPow (n + 3)) →+* ℝ :=
    φ.toRingHom.comp (algebraMap (𝓞 (realCyclotomicFieldTwoPow (n + 3)))
      (realCyclotomicFieldTwoPow (n + 3)))
  have hgf (x : 𝓞 (realCyclotomicFieldTwoPow (n + 2))) :
      g (twoPowTowerRingHom n x) = f x := rfl
  let β : ℝ := φ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))
  let lInt : List (𝓞 (realCyclotomicFieldTwoPow (n + 2))) :=
    [z2PCF_a1 n, z2PCF_a2 n, z2PCF_a3 n]
  let per : List ℝ := lInt.map f
  have hβ_ne : β ≠ 0 := by
    refine (map_ne_zero_iff φ φ.injective).mpr ?_
    intro h0
    exact z2Gen_ne_zero (n := n + 1) (by omega) (RingOfIntegers.coe_injective h0)
  have hβ_sq : β ^ 2 = f (z2Gen n + 2) := by
    have h0 := congrArg g (z2Gen_sq n)
    rw [map_pow, hgf] at h0
    exact h0
  have hmap : pcfMatrixE [] per = (pcfMatrixE [] lInt).map f :=
    (map_pcfMatrixE f [] lInt).symm
  have hV : InPCFVariety (β ^ 2) [] per := by
    have h0 := (inPCFVariety_def _ _ _).mp (inPCFVariety_z2PCF n)
    rw [inPCFVariety_def, hmap]
    refine ⟨by simp [per, lInt], ?_, ?_⟩
    · rw [Matrix.map_apply, Matrix.map_apply, ← map_sub, h0.2.1, map_zero]
    · rw [Matrix.map_apply, Matrix.map_apply, hβ_sq, ← map_mul, h0.2.2]
  have hE00 : pcfMatrixE [] per 0 0 = f (horieUnit n) := by
    rw [hmap, Matrix.map_apply, pcfMatrixE_zero_three, Matrix.of_apply, z2PCF_E00]
  have hE10 : pcfMatrixE [] per 1 0 = f (horieOddQuot n) := by
    rw [hmap, Matrix.map_apply, pcfMatrixE_zero_three, Matrix.of_apply, z2PCF_a2_mul_a3_add_one]
  have hu : pcfMatrixE [] per 0 0 ≠ 0 := by
    rw [hE00]
    refine (map_ne_zero_iff φ φ.injective).mpr <|
      (map_ne_zero_iff (twoPowTowerEmb n) (twoPowTowerEmb_injective n)).mpr ?_
    intro h0
    have h1 : horieUnit n = 0 := RingOfIntegers.coe_injective h0
    have hu' := isUnit_horieUnit n
    rw [h1] at hu'; exact not_isUnit_zero hu'
  have hv : pcfMatrixE [] per 1 0 ≠ 0 := by
    rw [hE10]
    refine (map_ne_zero_iff φ φ.injective).mpr <|
      (map_ne_zero_iff (twoPowTowerEmb n) (twoPowTowerEmb_injective n)).mpr ?_
    intro h0
    exact horieOddQuot_ne_zero n (RingOfIntegers.coe_injective h0)
  have hsum : pcfMatrixE [] per 0 0 + β * pcfMatrixE [] per 1 0 =
      φ (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3)) := by
    rw [hE00, hE10]
    have h0 := congrArg g (horieUnit_succ_eq_add_z2Gen_mul n)
    rw [map_add, map_mul, hgf, hgf] at h0
    exact h0.symm
  have hprod : (pcfMatrixE [] per 0 0 + β * pcfMatrixE [] per 1 0) *
      (pcfMatrixE [] per 0 0 - β * pcfMatrixE [] per 1 0) = -1 := by
    have h1 : (pcfMatrixE [] per 0 0 + β * pcfMatrixE [] per 1 0) *
        (pcfMatrixE [] per 0 0 - β * pcfMatrixE [] per 1 0) =
        f (horieUnit n ^ 2 - (z2Gen n + 2) * horieOddQuot n ^ 2) := by
      rw [hE00, hE10, map_sub, map_pow, map_mul, map_pow, ← hβ_sq]; ring
    rw [h1, horieUnit_sq_sub_eq_neg_one, map_neg, map_one]
  have hsign : (0 < pcfMatrixE [] per 0 0 * pcfMatrixE [] per 1 0 * β) ↔
      1 < |φ (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3))| :=
    z2PCF_sign_iff hsum hprod
  have hres : ∀ r : Fin per.length,
      let M := continuantMatrix ([] ++ per.take (r.val + 1))
      M 0 0 + (if 0 < pcfMatrixE [] per 0 0 * pcfMatrixE [] per 1 0 * β then β else -β) *
        M 1 0 ≠ 0 := by
    intro r
    dsimp only [List.nil_append]
    have htake : per.take (r.val + 1) = (lInt.take (r.val + 1)).map f := List.map_take.symm
    have hM : continuantMatrix (per.take (r.val + 1)) =
        (continuantMatrix (lInt.take (r.val + 1))).map f := by
      rw [htake, map_continuantMatrix]
    rw [hM, Matrix.map_apply, Matrix.map_apply]
    have hnz := continuantMatrix_col0_ne_zero (lInt.take (r.val + 1))
    split_ifs
    · exact z2PCF_res_pos_ne_zero n σ
        (continuantMatrix (lInt.take (r.val + 1)) 0 0)
        (continuantMatrix (lInt.take (r.val + 1)) 1 0) hnz
    · exact z2PCF_res_neg_ne_zero n σ
        (continuantMatrix (lInt.take (r.val + 1)) 0 0)
        (continuantMatrix (lInt.take (r.val + 1)) 1 0) hnz
  have hconv := pcfConvergesTo_of_inPCFVariety (pre := []) (per := per) (by simp [per, lInt])
    hβ_ne hV hu hv hres
  have hconv' : PCFConvergesTo [] per (by simp [per, lInt])
      (if 1 < |φ (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3))| then β else -β) := by
    simpa only [hsign] using hconv
  exact hconv'

/-- **Theorem `\label{pcfofXn}` (up-to-sign form)**: for every `n : ℕ` and
`σ ∈ Gal(𝔹_{n+1}/ℚ)`, the `(0, 3)`-type `ℤ[X_n]`-PCF converges to `±σ(X_{n+1})`. -/
theorem pcfofXn (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ)) :
    PCFConvergesTo [] [z2BaseEmb n σ (z2PCF_a1 n), z2BaseEmb n σ (z2PCF_a2 n),
        z2BaseEmb n σ (z2PCF_a3 n)] (by simp)
        (z2Emb n σ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))) ∨
      PCFConvergesTo [] [z2BaseEmb n σ (z2PCF_a1 n), z2BaseEmb n σ (z2PCF_a2 n),
        z2BaseEmb n σ (z2PCF_a3 n)] (by simp)
        (-z2Emb n σ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))) := by
  have h := pcfofXn_exact n σ
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h

/-- For `σ = 1`, `|η_{n+1}| > 1`, so the `(0, 3)`-type `ℤ[X_n]`-PCF converges strictly to
`+X_{n+1}`. -/
theorem pcfofXn_id (n : ℕ) :
    PCFConvergesTo [] [realTwoPowEmbedding (n + 2) (z2PCF_a1 n),
        realTwoPowEmbedding (n + 2) (z2PCF_a2 n),
        realTwoPowEmbedding (n + 2) (z2PCF_a3 n)] (by simp)
      (realTwoPowEmbedding (n + 3) (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))) := by
  have h := pcfofXn_exact n 1
  have hgt : 1 < |z2Emb n 1 (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3))| := by
    rw [z2Emb_apply]
    have h1 := one_lt_realTwoPowEmbedding_horieUnit (n := n + 1) (by omega)
    simpa [abs_of_pos (by linarith : (0 : ℝ) < _)] using h1
  rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hgt h0)] at h
  simpa [z2BaseEmb_one_apply, z2Emb_apply] using h

/-- **Shifted `(1, 3)`-type expansion `\label{13pcfofXn}`** (`arXiv:2208.08347v1`, Section 5.2):
`[σ(a₁), \overline{σ(a₂), σ(a₃), σ(a₁)}]` converges to the exact same limit as `\label{pcfofXn}`. -/
theorem pcfofXn_one_three (n : ℕ) (σ : Gal(realCyclotomicFieldTwoPow (n + 3)/ℚ)) :
    PCFConvergesTo [z2BaseEmb n σ (z2PCF_a1 n)]
      [z2BaseEmb n σ (z2PCF_a2 n), z2BaseEmb n σ (z2PCF_a3 n), z2BaseEmb n σ (z2PCF_a1 n)]
      (by simp)
      (if 1 < |z2Emb n σ (horieUnit (n + 1) : realCyclotomicFieldTwoPow (n + 3))|
        then z2Emb n σ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))
        else -z2Emb n σ (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))) :=
  (PCFConvergesTo.shift_one (a := z2BaseEmb n σ (z2PCF_a1 n))
    (b := [z2BaseEmb n σ (z2PCF_a2 n), z2BaseEmb n σ (z2PCF_a3 n)])
    (by simp) (by simp)).mpr (pcfofXn_exact n σ)

theorem pcfofXn_one_three_id (n : ℕ) :
    PCFConvergesTo [realTwoPowEmbedding (n + 2) (z2PCF_a1 n)]
      [realTwoPowEmbedding (n + 2) (z2PCF_a2 n),
       realTwoPowEmbedding (n + 2) (z2PCF_a3 n),
       realTwoPowEmbedding (n + 2) (z2PCF_a1 n)] (by simp)
      (realTwoPowEmbedding (n + 3) (z2Gen (n + 1) : realCyclotomicFieldTwoPow (n + 3))) :=
  (PCFConvergesTo.shift_one (a := realTwoPowEmbedding (n + 2) (z2PCF_a1 n))
    (b := [realTwoPowEmbedding (n + 2) (z2PCF_a2 n),
      realTwoPowEmbedding (n + 2) (z2PCF_a3 n)]) (by simp) (by simp)).mpr (pcfofXn_id n)

end PCFExpansions

end Papers.arxiv_2208_08347

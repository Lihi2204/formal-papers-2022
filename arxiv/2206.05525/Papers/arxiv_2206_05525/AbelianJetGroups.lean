module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Zhang, "Periodic multivariate formal
   power series", arXiv:2206.05525 (v1), https://arxiv.org/abs/2206.05525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPowerSeries.JetGroup

/-!
# Abelian Relative Congruence Kernels and 1D Jet Subgroup Classification

This module formalizes Section 4 and the Section 2 non-abelianness
remark (`main.tex` line 79) of `arXiv:2206.05525v1` on top of
`PaperLib.RingTheory.MvPowerSeries.JetGroup`, under standard Lean axioms:

1. **Filtration, abelian kernels, and power linearity**: filtration properties of
   `relCongruenceKernel`, the `1`-D affine rank `k - m`, abelianness for `0 < m < k ≤ 2m`, and
   power linearity plus the `jetMk` homogeneous isomorphism for
   `G_{k, k - 1}`.
2. **The twisted group `Ω_λ(R)`**: `OmegaGroup R lam` on `R × R`, its `s`-fold product formula,
   `Multiplicative (K × K) ≃* OmegaGroup K lam` for `(2 : K) ≠ 0`, and the char-`2` disproof.
3. **Classification of abelian `G_{i, j}(1, K)`**: the four unconditional isomorphisms over
   arbitrary fields `K` (`G_{1, 0}`, `G_{2k, m}`, `G_{2k + 1, k}`, `G_{2k + 1, m}`), sharp
   non-abelianness (including non-abelianness of `CoordAuto (Fin 1) K`), the `𝔽₂` edge-case
   abelian groups `G_2(1, ZMod 2)` and `G_3(1, ZMod 2)`, the line-311 `- x` counterexample and
   repair, and non-vacuity witnesses over `ℚ`.

## Main declarations

- `Papers.arxiv_2206_05525.relCongruenceKernel_zero`, `_self`, `_antitone`,
  `finrank_jetRelAffineSpace_finOne`, `isMulCommutative_relCongruenceKernel_of_lt`,
  `truncTotalFamily_pow_of_mem_congruenceSubgroup_pred`, `relCongruenceKernelPredEquivHomog`.
- `Papers.arxiv_2206_05525.OmegaGroup`, `OmegaGroup.instCommGroup`, `OmegaGroup.prod_fin_fst`,
  `OmegaGroup.prod_fin_snd`, `OmegaGroup.equivProdAdd`, `OmegaGroup.equivProdAddOfZero`,
  `Papers.arxiv_2206_05525.not_isMulEquiv_omegaGroup_zmod2_one`.
- `Papers.arxiv_2206_05525.jetGroupOneFinOneEquivUnits`,
  `relCongruenceKernelFinOneEvenEquiv`, `relCongruenceKernelFinOneMidEquiv`,
  `relCongruenceKernelFinOneOddEquiv`, `isMulCommutative_relCongruenceKernel_finOne_iff`,
  `isMulCommutative_jetGroup_finOne_iff`, `not_isMulCommutative_coordAuto`,
  `isMulCommutative_jetGroup_finOne_zmod2_two`, `isMulCommutative_jetGroup_finOne_zmod2_three`,
  `truncTotalFamily_two_mul_comm_of_mem_congruenceSubgroup`, `truncTotalFamily_two_mul_ne_add`.
- `Papers.arxiv_2206_05525.exists_commute_ne_one_omegaGroup_rat_two`,
  `exists_commute_ne_one_relCongruenceKernel_rat_five_two`,
  `exists_not_commute_relCongruenceKernel_rat_four_one`.

## Source correspondence

- `main.tex` (Section 2 line 79; Section 4,
  , lines 254–312):
  - line 79: `not_isMulCommutative_coordAuto`.
  - lines 258–261: `relCongruenceKernel_zero`, `_self`, `_antitone`,
    `finrank_jetRelAffineSpace_finOne`.
  -  (lines 263–282): `isMulCommutative_relCongruenceKernel_of_lt`.
  -  (lines 284–287): `relCongruenceKernelPredEquivHomog`,
    `truncTotalFamily_pow_of_mem_congruenceSubgroup_pred`.
  - lines 289–295: `OmegaGroup`, `OmegaGroup.prod_fin_fst`, `OmegaGroup.prod_fin_snd`,
    `OmegaGroup.equivProdAdd`.
  - Proposition (lines 298–309): `jetGroupOneFinOneEquivUnits`,
    `relCongruenceKernelFinOneEvenEquiv`, `relCongruenceKernelFinOneMidEquiv`,
    `relCongruenceKernelFinOneOddEquiv`, `isMulCommutative_relCongruenceKernel_finOne_iff`,
    `isMulCommutative_jetGroup_finOne_iff`.

## Formalization notes

- Line 294: `(K^2, +) → Ω_λ(K)` requires `(2 : K) ≠ 0` (`not_isMulEquiv_omegaGroup_zmod2_one`).
- Lines 298–305: omits `G_{0, 0}`, `G_{1, 1}` (`relCongruenceKernel_self`; `G_{k, k}` for `k ≥ 2`
  is already covered by `(ii)`/`(iv)` at `m = 2k` and `m = 2k + 1`) and over `𝔽₂` omits
  abelian `G_2(1, ZMod 2)` and `G_3(1, ZMod 2)` (`isMulCommutative_jetGroup_finOne_zmod2_two`,
  `isMulCommutative_jetGroup_finOne_zmod2_three`).
- Line 311: omits `- x` (`truncTotalFamily_two_mul_ne_add`, repaired in
  `truncTotalFamily_two_mul_comm_of_mem_congruenceSubgroup`).
-/

public section

namespace Papers.arxiv_2206_05525

open MvPowerSeries MvPowerSeries.CoordAuto

private lemma isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) [IsMulCommutative H] : IsMulCommutative G :=
  ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul]; exact IsMulCommutative.is_comm.comm _ _)⟩⟩

/-! ### Jet representative helpers and  /  -/

section JetRepHelpers

private noncomputable def jetRep (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ)
    (x : JetGroup σ R k) : CoordAuto σ R :=
  (jetMk_surjective σ R k x).choose

private lemma jetMk_jetRep (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ)
    (x : JetGroup σ R k) : jetMk σ R k (jetRep σ R k x) = x :=
  (jetMk_surjective σ R k x).choose_spec

private lemma truncTotalFamily_jetRep_eq {σ R : Type*} [CommRing R] [Finite σ] (k : ℕ)
    (x : JetGroup σ R k) (φ : CoordAuto σ R) (h : jetMk σ R k φ = x) :
    truncTotalFamily k (jetRep σ R k x : σ → MvPowerSeries σ R) =
      truncTotalFamily k (φ : σ → MvPowerSeries σ R) :=
  jetMk_eq_iff.mp ((jetMk_jetRep σ R k x).trans h.symm)

private lemma coeff_jetRep_eq {σ R : Type*} [CommRing R] [Finite σ] (k : ℕ)
    (x : JetGroup σ R k) (φ : CoordAuto σ R) (h : jetMk σ R k φ = x)
    {d : σ →₀ ℕ} (hd : d.degree ≤ k) (i : σ) :
    coeff d (jetRep σ R k x i) = coeff d (φ i) := by
  have hc := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i))
    (truncTotalFamily_jetRep_eq k x φ h)
  rwa [coeff_truncTotalFamily, coeff_truncTotalFamily, ite_eq_left hd, ite_eq_left hd] at hc

private lemma jetRep_mem_congruenceSubgroup {σ R : Type*} [CommRing R] [Finite σ] {m k : ℕ}
    (hmk : m ≤ k) {x : JetGroup σ R k} (hx : x ∈ relCongruenceKernel σ R k m) :
    jetRep σ R k x ∈ congruenceSubgroup σ R m :=
  (mem_relCongruenceKernel_iff hmk (jetRep σ R k x)).mp ((jetMk_jetRep σ R k x).symm ▸ hx)

end JetRepHelpers

section FiltrationAndPower

/-- The `0`-th relative congruence kernel `G_{k, 0}(σ, R)` is the full jet group `⊤`. -/
theorem relCongruenceKernel_zero (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    relCongruenceKernel σ R k 0 = ⊤ := by
  rw [relCongruenceKernel_def, congruenceSubgroup_zero,
    Subgroup.map_top_of_surjective _ (jetMk_surjective σ R k)]

/-- The `k`-th relative congruence kernel `G_{k, k}(σ, R)` is trivial (`⊥`). -/
theorem relCongruenceKernel_self (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ) :
    relCongruenceKernel σ R k k = ⊥ := by
  rw [relCongruenceKernel_eq_ker_jetProj σ R le_rfl, jetProj_refl, MonoidHom.ker_id]

/-- Antitonicity of `relCongruenceKernel σ R k` in the second index. -/
theorem relCongruenceKernel_antitone (σ R : Type*) [CommRing R] [Finite σ] (k : ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    relCongruenceKernel σ R k m₂ ≤ relCongruenceKernel σ R k m₁ := by
  rw [relCongruenceKernel_def, relCongruenceKernel_def]
  exact Subgroup.map_mono (congruenceSubgroup_antitone σ R hm)

/-- Dimension of `jetRelAffineSpace (Fin 1) K k m` for `m ≤ k`. -/
theorem finrank_jetRelAffineSpace_finOne (K : Type*) [Field K] {k m : ℕ} (hmk : m ≤ k) :
    Module.finrank K (jetRelAffineSpace (Fin 1) K k m) = k - m := by
  rw [finrank_jetRelAffineSpace, Fintype.card_fin, one_mul]
  have hsum : ∑ j ∈ Finset.Icc (m + 1) k, (1 + j - 1).choose j =
      ∑ _j ∈ Finset.Icc (m + 1) k, 1 := Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega

/-- Abelianness of relative congruence kernels: for `0 < m`, `m < k`, and `k ≤ 2 * m`,
`relCongruenceKernel σ R k m` is commutative. -/
theorem isMulCommutative_relCongruenceKernel_of_lt (σ R : Type*) [CommRing R] [Finite σ]
    {k m : ℕ} (hm : 0 < m) (hmk : m < k) (hk2m : k ≤ 2 * m) :
    IsMulCommutative (relCongruenceKernel σ R k m) := ⟨⟨fun x y ↦ Subtype.ext <| by
  have hx := jetRep_mem_congruenceSubgroup hmk.le x.2
  have hy := jetRep_mem_congruenceSubgroup hmk.le y.2
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← jetMk_jetRep σ R k x.1, ← jetMk_jetRep σ R k y.1,
    ← map_mul, ← map_mul, jetMk_eq_iff,
    truncTotalFamily_mul_of_mem_congruenceSubgroup_of_le hm (lt_trans hm hmk) hk2m hx hy,
    truncTotalFamily_mul_of_mem_congruenceSubgroup_of_le hm (lt_trans hm hmk) hk2m hy hx]
  abel⟩⟩

variable {σ R : Type*} [CommRing R] [Finite σ]

/-- Power linearity in `G_{k, k - 1}`: for `2 ≤ k` and `φ ∈ congruenceSubgroup σ R (k - 1)`,
`(φ ^ m)_{\le k} = X + m • φ_{[k]}`. -/
theorem truncTotalFamily_pow_of_mem_congruenceSubgroup_pred {k : ℕ} (hk : 2 ≤ k)
    {φ : CoordAuto σ R} (hφ : φ ∈ congruenceSubgroup σ R (k - 1)) (m : ℕ) :
    truncTotalFamily k ((φ ^ m : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      (X : σ → MvPowerSeries σ R) + m • homogCompFamily k (φ : σ → MvPowerSeries σ R) := by
  have htr := (mem_congruenceSubgroup_iff_of_pos (by omega)).mp hφ
  have hsub : truncTotalFamily k (φ : σ → MvPowerSeries σ R) - X =
      homogCompFamily k (φ : σ → MvPowerSeries σ R) := by
    rw [truncTotalFamily_eq_sum_homogCompFamily, Finset.sum_range_succ,
      ← show truncTotalFamily (k - 1) (φ : σ → MvPowerSeries σ R) =
        ∑ j ∈ Finset.range k, homogCompFamily j (φ : σ → MvPowerSeries σ R) by
          rw [truncTotalFamily_eq_sum_homogCompFamily, show k - 1 + 1 = k by omega],
      htr, add_sub_cancel_left]
  rw [← hsub]
  exact truncTotalFamily_pow_of_mem_congruenceSubgroup_of_le (by omega) (by omega) (by omega) hφ m

omit [Finite σ] in
private lemma mvPoly_coeff_X (i : σ) (d : σ →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial σ R).coeff d = coeff d (X i : MvPowerSeries σ R) := by
  classical
  simp [MvPolynomial.coeff_X, coeff_X, eq_comm]

private lemma truncTotal_homog_mem {k : ℕ} (hk : 2 ≤ k) {φ : CoordAuto σ R}
    (hφ : φ ∈ congruenceSubgroup σ R (k - 1)) (i : σ) :
    ((φ i).truncTotal (k + 1) - MvPolynomial.X i) ∈ MvPolynomial.homogeneousSubmodule σ R k := by
  classical
  rw [MvPolynomial.mem_homogeneousSubmodule]; intro d hd
  have hdeg : d.degree = Finsupp.weight 1 d := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [← hdeg]; by_contra hne; apply hd
  rw [MvPolynomial.coeff_sub, coeff_truncTotal_eq_ite]
  have htr := (mem_congruenceSubgroup_iff_of_pos (by omega)).mp hφ
  by_cases hdk : d.degree < k + 1
  · rw [ite_eq_left hdk, mvPoly_coeff_X]
    have hc := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i)) htr
    rw [coeff_truncTotalFamily, ite_eq_left (by omega : d.degree ≤ k - 1)] at hc
    rw [hc, sub_self]
  · rw [ite_eq_right hdk, zero_sub, neg_eq_zero, MvPolynomial.coeff_X, ite_eq_right]
    rintro rfl; simp at hdk; omega

/-- Adding degree-`k` (`2 ≤ k`) homogeneous polynomials to `X` defines a formal coordinate
automorphism. -/
theorem isFormalCoordAuto_X_add_homog {k : ℕ} (hk : 2 ≤ k)
    (p : σ → MvPolynomial.homogeneousSubmodule σ R k) :
    IsFormalCoordAuto (fun i ↦ X i + ((p i : MvPolynomial σ R) : MvPowerSeries σ R)) := by
  classical
  cases nonempty_fintype σ
  have hp_coeff : ∀ (i : σ) (d : σ →₀ ℕ), d.degree ≤ 1 →
      ((p i : MvPolynomial σ R)).coeff d = 0 := fun i d hd ↦ by
    have hmem := (p i).2; rw [MvPolynomial.mem_homogeneousSubmodule] at hmem
    exact hmem.coeff_eq_zero (by omega)
  refine isFormalCoordAuto_iff_isUnit_det.mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, hp_coeff i 0 (by simp)]
  · have hJ : originJacobian (fun i ↦ X i + ((p i : MvPolynomial σ R) : MvPowerSeries σ R)) =
        1 := by
      ext i j; rw [originJacobian_eq_coeff_single, map_add, MvPolynomial.coeff_coe,
        hp_coeff i (Finsupp.single j 1) (by simp), add_zero, ← originJacobian_eq_coeff_single,
        originJacobian_X]
    rw [hJ, Matrix.det_one]; exact isUnit_one

private lemma coeff_X_add_homog_le_pred {k : ℕ} (hk : 2 ≤ k)
    (p : σ → MvPolynomial.homogeneousSubmodule σ R k) :
    truncTotalFamily (k - 1)
        (fun i ↦ X i + ((p i : MvPolynomial σ R) : MvPowerSeries σ R)) = X := by
  classical
  funext i; ext d; rw [coeff_truncTotalFamily]
  split_ifs with hd
  · have hmem := (p i).2; rw [MvPolynomial.mem_homogeneousSubmodule] at hmem
    rw [map_add, MvPolynomial.coeff_coe, hmem.coeff_eq_zero (by omega), add_zero]
  · rw [coeff_X, ite_eq_right]; rintro rfl; simp at hd; omega

private lemma truncTotal_X_add_homog {k : ℕ} (hk : 2 ≤ k)
    (p : σ → MvPolynomial.homogeneousSubmodule σ R k) (i : σ) :
    (X i + ((p i : MvPolynomial σ R) : MvPowerSeries σ R)).truncTotal (k + 1) -
      MvPolynomial.X i = (p i : MvPolynomial σ R) := by
  classical
  ext d; rw [MvPolynomial.coeff_sub, coeff_truncTotal_eq_ite]
  have hmem := (p i).2; rw [MvPolynomial.mem_homogeneousSubmodule] at hmem
  split_ifs with hd
  · rw [map_add, MvPolynomial.coeff_coe, mvPoly_coeff_X, add_sub_cancel_left]
  · rw [MvPolynomial.coeff_X, ite_eq_right (by rintro rfl; simp at hd; omega),
      hmem.coeff_eq_zero (by omega), zero_sub, neg_zero]

/-- Explicit `jetMk`-level isomorphism
`relCongruenceKernel σ R k (k - 1) ≃* Multiplicative (σ → MvPolynomial.homogeneousSubmodule σ R k)`
for `2 ≤ k` and `[Finite σ]`, sending `jetMk σ R k φ` to `i ↦ (φ i).truncTotal (k + 1) - X i`. -/
noncomputable def relCongruenceKernelPredEquivHomog {k : ℕ} (hk : 2 ≤ k) :
    relCongruenceKernel σ R k (k - 1) ≃*
      Multiplicative (σ → MvPolynomial.homogeneousSubmodule σ R k) where
  toFun x := Multiplicative.ofAdd fun i ↦
    ⟨(jetRep σ R k x.1 i).truncTotal (k + 1) - MvPolynomial.X i,
      truncTotal_homog_mem hk (jetRep_mem_congruenceSubgroup (Nat.sub_le k 1) x.2) i⟩
  invFun p :=
    let q : CoordAuto σ R :=
      ⟨fun i ↦ X i + (((Multiplicative.toAdd p i : MvPolynomial σ R) : MvPowerSeries σ R)),
        isFormalCoordAuto_X_add_homog hk (Multiplicative.toAdd p)⟩
    ⟨jetMk σ R k q, (mem_relCongruenceKernel_iff (Nat.sub_le k 1) q).mpr
      ((mem_congruenceSubgroup_iff_of_pos (by omega)).mpr
        (coeff_X_add_homog_le_pred hk (Multiplicative.toAdd p)))⟩
  left_inv x := Subtype.ext <| Eq.trans (by
    classical
    rw [jetMk_eq_iff]; funext i; ext d; rw [coeff_truncTotalFamily, coeff_truncTotalFamily]
    split_ifs with hd
    · rw [coe_mk, map_add, toAdd_ofAdd, MvPolynomial.coeff_coe, MvPolynomial.coeff_sub,
        coeff_truncTotal_eq_ite, ite_eq_left (Nat.lt_succ_of_le hd), mvPoly_coeff_X]; ring
    · rfl) (jetMk_jetRep σ R k x.1)
  right_inv p := by
    classical
    apply Equiv.injective Multiplicative.toAdd; funext i; apply Subtype.ext; dsimp only
    let q : CoordAuto σ R :=
      ⟨fun i ↦ X i + (((Multiplicative.toAdd p i : MvPolynomial σ R) : MvPowerSeries σ R)),
        isFormalCoordAuto_X_add_homog hk (Multiplicative.toAdd p)⟩
    rw [toAdd_ofAdd]; ext d; rw [MvPolynomial.coeff_sub, coeff_truncTotal_eq_ite]
    have hmem := (Multiplicative.toAdd p i).2; rw [MvPolynomial.mem_homogeneousSubmodule] at hmem
    split_ifs with hd
    · rw [coeff_jetRep_eq k (jetMk σ R k q) q rfl (Nat.lt_succ_iff.mp hd) i, coe_mk, map_add,
        MvPolynomial.coeff_coe, mvPoly_coeff_X, add_sub_cancel_left]
    · rw [MvPolynomial.coeff_X, ite_eq_right (by rintro rfl; simp at hd; omega),
        hmem.coeff_eq_zero (by omega), zero_sub, neg_zero]
  map_mul' x y := by
    classical
    apply Equiv.injective Multiplicative.toAdd; rw [toAdd_mul]
    have hmul := truncTotalFamily_mul_of_mem_congruenceSubgroup_of_le (by omega : 1 ≤ k - 1)
      (by omega : 1 ≤ k) (by omega : k ≤ 2 * (k - 1))
      (jetRep_mem_congruenceSubgroup (Nat.sub_le k 1) x.2)
      (jetRep_mem_congruenceSubgroup (Nat.sub_le k 1) y.2)
    have hrep := truncTotalFamily_jetRep_eq k (x * y).1
      (jetRep σ R k x.1 * jetRep σ R k y.1) (by rw [map_mul, jetMk_jetRep, jetMk_jetRep]; rfl)
    funext i; apply Subtype.ext; ext d
    rw [toAdd_ofAdd, Pi.add_apply, toAdd_ofAdd, toAdd_ofAdd, Submodule.coe_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_sub, coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite,
      coeff_truncTotal_eq_ite]
    split_ifs with hd
    · have hle : d.degree ≤ k := Nat.lt_succ_iff.mp hd
      have hc := congrArg (fun f : σ → MvPowerSeries σ R ↦ coeff d (f i)) (hrep.trans hmul)
      simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub] at hc
      rw [coeff_truncTotalFamily, coeff_truncTotalFamily, coeff_truncTotalFamily,
        ite_eq_left hle, ite_eq_left hle, ite_eq_left hle] at hc
      rw [hc, mvPoly_coeff_X]; ring
    · rw [MvPolynomial.coeff_X, ite_eq_right (by rintro rfl; simp at hd; omega)]; ring

/-- Evaluation of `relCongruenceKernelPredEquivHomog` on `jetMk σ R k φ`. -/
@[simp] theorem relCongruenceKernelPredEquivHomog_mk {k : ℕ} (hk : 2 ≤ k)
    (φ : CoordAuto σ R) (hφ : jetMk σ R k φ ∈ relCongruenceKernel σ R k (k - 1)) (i : σ) :
    (Multiplicative.toAdd (relCongruenceKernelPredEquivHomog hk ⟨jetMk σ R k φ, hφ⟩) i :
        MvPolynomial σ R) = (φ i).truncTotal (k + 1) - MvPolynomial.X i := by
  ext d
  change ((jetRep σ R k (jetMk σ R k φ) i).truncTotal (k + 1) - MvPolynomial.X i).coeff d = _
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_truncTotal_eq_ite,
    coeff_truncTotal_eq_ite]
  split_ifs with hd
  · rw [coeff_jetRep_eq k (jetMk σ R k φ) φ rfl (Nat.lt_succ_iff.mp hd) i]
  · rfl

/-- Evaluation of `(relCongruenceKernelPredEquivHomog hk).symm` on `Multiplicative.ofAdd p`. -/
@[simp] theorem relCongruenceKernelPredEquivHomog_symm_ofAdd {k : ℕ} (hk : 2 ≤ k)
    (p : σ → MvPolynomial.homogeneousSubmodule σ R k) :
    ((relCongruenceKernelPredEquivHomog hk).symm (Multiplicative.ofAdd p) : JetGroup σ R k) =
      jetMk σ R k ⟨fun i ↦ X i + ((p i : MvPolynomial σ R) : MvPowerSeries σ R),
        isFormalCoordAuto_X_add_homog hk p⟩ := by
  let q : CoordAuto σ R :=
    ⟨fun i ↦ X i + ((p i : MvPolynomial σ R) : MvPowerSeries σ R),
      isFormalCoordAuto_X_add_homog hk p⟩
  have hq : jetMk σ R k q ∈ relCongruenceKernel σ R k (k - 1) :=
    (mem_relCongruenceKernel_iff (Nat.sub_le k 1) q).mpr
      ((mem_congruenceSubgroup_iff_of_pos (by omega)).mpr (coeff_X_add_homog_le_pred hk p))
  refine congrArg Subtype.val
    (((relCongruenceKernelPredEquivHomog (σ := σ) (R := R) hk).symm_apply_eq
      (y := ⟨jetMk σ R k q, hq⟩)).mpr ?_)
  apply Equiv.injective Multiplicative.toAdd; funext i; apply Subtype.ext
  rw [toAdd_ofAdd, relCongruenceKernelPredEquivHomog_mk hk q hq i]
  exact (truncTotal_X_add_homog hk p i).symm

end FiltrationAndPower

/-! ### The twisted commutative group `Ω_λ(R)` -/

section OmegaGroupSection

/-- The twisted commutative group `Ω_λ(R)` on `R × R` with multiplication
`(x₁, y₁) * (x₂, y₂) = (x₁ + x₂, y₁ + y₂ + lam * x₁ * x₂)`. -/
@[ext]
structure OmegaGroup (R : Type*) (lam : R) where
  /-- First coordinate of an element of `Ω_λ(R)`. -/
  fst : R
  /-- Second coordinate of an element of `Ω_λ(R)`. -/
  snd : R

namespace OmegaGroup

section Ops

variable {R : Type*} [CommRing R] {lam : R}

/-- Commutative group structure on `OmegaGroup R lam`. -/
instance instCommGroup : CommGroup (OmegaGroup R lam) where
  mul a b := ⟨a.fst + b.fst, a.snd + b.snd + lam * a.fst * b.fst⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.fst, -a.snd + lam * a.fst * a.fst⟩
  mul_assoc a b c := OmegaGroup.ext (add_assoc _ _ _) (by
    change a.snd + b.snd + lam * a.fst * b.fst + c.snd + lam * (a.fst + b.fst) * c.fst =
      a.snd + (b.snd + c.snd + lam * b.fst * c.fst) + lam * a.fst * (b.fst + c.fst); ring)
  one_mul a := OmegaGroup.ext (zero_add _) (by
    change 0 + a.snd + lam * 0 * a.fst = a.snd; ring)
  mul_one a := OmegaGroup.ext (add_zero _) (by
    change a.snd + 0 + lam * a.fst * 0 = a.snd; ring)
  inv_mul_cancel a := OmegaGroup.ext (neg_add_cancel _) (by
    change -a.snd + lam * a.fst * a.fst + a.snd + lam * (-a.fst) * a.fst = 0; ring)
  mul_comm a b := OmegaGroup.ext (add_comm _ _) (by
    change a.snd + b.snd + lam * a.fst * b.fst = b.snd + a.snd + lam * b.fst * a.fst; ring)

/-- Definitional formula for `1` in `OmegaGroup R lam`. -/
theorem one_def : (1 : OmegaGroup R lam) = ⟨0, 0⟩ := rfl
/-- Definitional formula for multiplication in `OmegaGroup R lam`. -/
theorem mul_def (a b : OmegaGroup R lam) :
    a * b = ⟨a.fst + b.fst, a.snd + b.snd + lam * a.fst * b.fst⟩ := rfl
/-- Definitional formula for inversion in `OmegaGroup R lam`. -/
theorem inv_def (a : OmegaGroup R lam) : a⁻¹ = ⟨-a.fst, -a.snd + lam * a.fst * a.fst⟩ := rfl
/-- First coordinate of `1` in `OmegaGroup R lam`. -/
@[simp, grind =] theorem one_fst : (1 : OmegaGroup R lam).fst = 0 := rfl
/-- Second coordinate of `1` in `OmegaGroup R lam`. -/
@[simp, grind =] theorem one_snd : (1 : OmegaGroup R lam).snd = 0 := rfl
/-- First coordinate of `a * b` in `OmegaGroup R lam`. -/
@[simp, grind =] theorem mul_fst (a b : OmegaGroup R lam) : (a * b).fst = a.fst + b.fst := rfl
/-- Second coordinate of `a * b` in `OmegaGroup R lam`. -/
@[simp, grind =] theorem mul_snd (a b : OmegaGroup R lam) :
    (a * b).snd = a.snd + b.snd + lam * a.fst * b.fst := rfl
/-- First coordinate of `a⁻¹` in `OmegaGroup R lam`. -/
@[simp, grind =] theorem inv_fst (a : OmegaGroup R lam) : a⁻¹.fst = -a.fst := rfl
/-- Second coordinate of `a⁻¹` in `OmegaGroup R lam`. -/
@[simp, grind =] theorem inv_snd (a : OmegaGroup R lam) :
    a⁻¹.snd = -a.snd + lam * a.fst * a.fst := rfl
/-- First coordinate of `a / b` in `OmegaGroup R lam`. -/
@[simp, grind =] theorem div_fst (a b : OmegaGroup R lam) : (a / b).fst = a.fst - b.fst := by
  rw [div_eq_mul_inv, mul_fst, inv_fst, sub_eq_add_neg]
/-- Second coordinate of `a / b` in `OmegaGroup R lam`. -/
@[simp, grind =] theorem div_snd (a b : OmegaGroup R lam) :
    (a / b).snd = a.snd - b.snd + lam * b.fst * (b.fst - a.fst) := by
  rw [div_eq_mul_inv, mul_snd, inv_snd, inv_fst]; ring

/-- Closed-form `ℕ`-power formula in `OmegaGroup R lam`. -/
theorem pow_eq (a : OmegaGroup R lam) (n : ℕ) :
    a ^ n = ⟨(n : R) * a.fst, (n : R) * a.snd + lam * (n.choose 2 : R) * a.fst ^ 2⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]; ext
    · rw [mul_fst, Nat.cast_succ]; ring
    · rw [mul_snd, Nat.cast_succ, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]; ring

/-- First coordinate of an `s`-fold finite product in `OmegaGroup R lam`. -/
theorem prod_fin_fst {s : ℕ} (f : Fin s → OmegaGroup R lam) :
    (∏ i : Fin s, f i).fst = ∑ i : Fin s, (f i).fst := by
  induction s with
  | zero => simp
  | succ s ih => rw [Fin.prod_univ_succ, mul_fst, ih, Fin.sum_univ_succ]

/-- Second coordinate of an `s`-fold finite product in `OmegaGroup R lam`. -/
theorem prod_fin_snd {s : ℕ} (f : Fin s → OmegaGroup R lam) :
    (∏ i : Fin s, f i).snd =
      ∑ i : Fin s, (f i).snd +
        lam * ∑ i : Fin s, ∑ j : Fin s with i < j, (f i).fst * (f j).fst := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.prod_univ_succ, mul_snd, ih, prod_fin_fst, Fin.sum_univ_succ]
    have hfirst : (∑ j : Fin (s + 1) with (0 : Fin (s + 1)) < j,
        (f 0).fst * (f j).fst) = (f 0).fst * ∑ i : Fin s, (f i.succ).fst := by
      rw [Finset.sum_filter, Fin.sum_univ_succ]; simp [Fin.succ_pos, Finset.mul_sum]
    have hrest : ∀ i : Fin s,
        (∑ j : Fin (s + 1) with i.succ < j, (f i.succ).fst * (f j).fst) =
          ∑ j : Fin s with i < j, (f i.succ).fst * (f j.succ).fst := fun i ↦ by
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]; simp
    rw [Fin.sum_univ_succ, hfirst, Finset.sum_congr rfl fun i _ ↦ hrest i]; ring

end Ops

/-- Explicit group isomorphism `Multiplicative (K × K) ≃* OmegaGroup K lam` when `(2 : K) ≠ 0`. -/
@[expose] def equivProdAdd {K : Type*} [Field K] {lam : K} (h2 : (2 : K) ≠ 0) :
    Multiplicative (K × K) ≃* OmegaGroup K lam where
  toFun p :=
    ⟨(Multiplicative.toAdd p).1,
      (Multiplicative.toAdd p).2 + (2 : K)⁻¹ * lam * (Multiplicative.toAdd p).1 ^ 2⟩
  invFun a := Multiplicative.ofAdd (a.fst, a.snd - (2 : K)⁻¹ * lam * a.fst ^ 2)
  left_inv p := by apply Equiv.injective Multiplicative.toAdd; ext <;> simp
  right_inv a := by ext <;> simp
  map_mul' p q := by
    have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h2
    ext
    · simp
    · simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, mul_snd]
      calc (Multiplicative.toAdd p).2 + (Multiplicative.toAdd q).2 +
              (2 : K)⁻¹ * lam * ((Multiplicative.toAdd p).1 + (Multiplicative.toAdd q).1) ^ 2
          = (Multiplicative.toAdd p).2 + (2 : K)⁻¹ * lam * (Multiplicative.toAdd p).1 ^ 2 +
              ((Multiplicative.toAdd q).2 + (2 : K)⁻¹ * lam * (Multiplicative.toAdd q).1 ^ 2) +
              lam * (Multiplicative.toAdd p).1 * (Multiplicative.toAdd q).1 *
                ((2 : K) * (2 : K)⁻¹) := by ring
        _ = _ := by rw [h2inv]; ring

/-- Evaluation of `OmegaGroup.equivProdAdd` on `Multiplicative.ofAdd p`. -/
@[simp] theorem equivProdAdd_apply {K : Type*} [Field K] {lam : K} (h2 : (2 : K) ≠ 0)
    (p : K × K) :
    (equivProdAdd (lam := lam) h2 (Multiplicative.ofAdd p) : OmegaGroup K lam) =
      ⟨p.1, p.2 + (2 : K)⁻¹ * lam * p.1 ^ 2⟩ := rfl

/-- Evaluation of `(OmegaGroup.equivProdAdd h2).symm` on `a : OmegaGroup K lam`. -/
@[simp] theorem equivProdAdd_symm_apply {K : Type*} [Field K] {lam : K} (h2 : (2 : K) ≠ 0)
    (a : OmegaGroup K lam) :
    (equivProdAdd h2).symm a = Multiplicative.ofAdd (a.fst, a.snd - (2 : K)⁻¹ * lam * a.fst ^ 2) :=
  rfl

/-- Canonical isomorphism `Multiplicative (R × R) ≃* OmegaGroup R 0` over any commutative ring
`R` (including characteristic `2`). -/
@[expose] def equivProdAddOfZero {R : Type*} [CommRing R] :
    Multiplicative (R × R) ≃* OmegaGroup R 0 where
  toFun p := ⟨(Multiplicative.toAdd p).1, (Multiplicative.toAdd p).2⟩
  invFun a := Multiplicative.ofAdd (a.fst, a.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp

/-- Evaluation of `OmegaGroup.equivProdAddOfZero` on `Multiplicative.ofAdd p`. -/
@[simp] theorem equivProdAddOfZero_apply {R : Type*} [CommRing R] (p : R × R) :
    (equivProdAddOfZero (R := R) (Multiplicative.ofAdd p) : OmegaGroup R 0) = ⟨p.1, p.2⟩ := rfl

/-- Evaluation of `(OmegaGroup.equivProdAddOfZero).symm` on `a : OmegaGroup R 0`. -/
@[simp] theorem equivProdAddOfZero_symm_apply {R : Type*} [CommRing R] (a : OmegaGroup R 0) :
    equivProdAddOfZero.symm a = Multiplicative.ofAdd (a.fst, a.snd) := rfl

end OmegaGroup

/-- Characteristic-`2` counterexample: `OmegaGroup (ZMod 2) 1` is not isomorphic to
`Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem not_isMulEquiv_omegaGroup_zmod2_one :
    ¬ Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* OmegaGroup (ZMod 2) 1) := by
  rintro ⟨e⟩
  let a : OmegaGroup (ZMod 2) 1 := ⟨1, 0⟩
  have ha2 : a ^ 2 ≠ 1 := fun h1 ↦ by
    have hsnd := congrArg OmegaGroup.snd h1
    rw [OmegaGroup.pow_eq, OmegaGroup.one_snd] at hsnd
    change (2 : ZMod 2) * 0 + 1 * ((Nat.choose 2 2 : ℕ) : ZMod 2) * 1 ^ 2 = 0 at hsnd
    revert hsnd; decide
  have hg2 : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1 := fun g ↦ by
    apply Equiv.injective Multiplicative.toAdd
    rw [toAdd_pow, toAdd_one]; ext <;> simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 from rfl]
  exact ha2 (calc a ^ 2 = (e (e.symm a)) ^ 2 := by rw [e.apply_symm_apply]
    _ = e ((e.symm a) ^ 2) := (map_pow e _ 2).symm
    _ = e 1 := by rw [hg2]
    _ = 1 := map_one e)

end OmegaGroupSection

/-! ### One-dimensional power series helpers -/

section FinOneHelpers

private lemma finOne_finsupp_eq (d : Fin 1 →₀ ℕ) : d = Finsupp.single 0 (d 0) :=
  Finsupp.ext fun i ↦ by rw [Fin.eq_zero i, Finsupp.single_eq_same]

private lemma finOne_degree_eq (d : Fin 1 →₀ ℕ) : d.degree = d 0 := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    Fin.sum_univ_one, smul_eq_mul, mul_one]

private lemma coeff_C_mul_X_pow_finOne {R : Type*} [CommRing R] (c : R) (n m : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) m) (C c * X 0 ^ n) = if m = n then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]; by_cases h : m = n <;> simp [h]

private lemma coeff_X_finOne_single {R : Type*} [CommRing R] (n : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) n) (X 0 : MvPowerSeries (Fin 1) R) =
      if n = 1 then 1 else 0 := by
  rw [coeff_X]; by_cases h : n = 1 <;> simp [h]

private lemma homogCompFamily_finOne {R : Type*} [CommRing R] (n : ℕ)
    (f : Fin 1 → MvPowerSeries (Fin 1) R) :
    homogCompFamily n f = fun _ ↦ C (coeff (Finsupp.single 0 n) (f 0)) * X 0 ^ n := by
  funext i; ext d; rw [Fin.eq_zero i, coeff_homogCompFamily, coeff_C_mul, coeff_X_pow]
  by_cases hd : d.degree = n
  · have hds : d = Finsupp.single 0 n := by rw [finOne_finsupp_eq d, ← finOne_degree_eq d, hd]
    simp [hds]
  · have hne : d ≠ Finsupp.single 0 n := fun h ↦ hd (by rw [h, Finsupp.degree_single])
    simp [hd, hne]

private lemma order_C_mul_X_pow {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    ((n : ℕ) : ℕ∞) ≤ (C c * X 0 ^ n : MvPowerSeries (Fin 1) R).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [finOne_finsupp_eq d, coeff_C_mul_X_pow_finOne, ite_eq_right]
  rw [finOne_degree_eq] at hd; omega

private lemma isFormalCoordAuto_X_add_higher {R : Type*} [CommRing R]
    (p : MvPowerSeries (Fin 1) R) (hp : ((2 : ℕ) : ℕ∞) ≤ p.order) :
    IsFormalCoordAuto (fun _ : Fin 1 ↦ X 0 + p) := by
  refine isFormalCoordAuto_iff_isUnit_det.mpr ⟨fun _ ↦ ?_, ?_⟩
  · rw [map_add, constantCoeff_X, zero_add, ← coeff_zero_eq_constantCoeff_apply,
      coeff_of_lt_order (lt_of_lt_of_le (by simp) hp)]
  · have hJ : originJacobian (fun _ : Fin 1 ↦ X 0 + p) = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, originJacobian_eq_coeff_single, map_add,
        coeff_of_lt_order (lt_of_lt_of_le (by simp) hp), add_zero,
        ← originJacobian_eq_coeff_single, originJacobian_X]
    rw [hJ, Matrix.det_one]; exact isUnit_one

private noncomputable def finOneShiftAuto {R : Type*} [CommRing R]
    (p : MvPowerSeries (Fin 1) R) (hp : ((2 : ℕ) : ℕ∞) ≤ p.order) : CoordAuto (Fin 1) R :=
  ⟨fun _ ↦ X 0 + p, isFormalCoordAuto_X_add_higher p hp⟩

private lemma finOneShiftAuto_apply {R : Type*} [CommRing R]
    (p : MvPowerSeries (Fin 1) R) (hp : ((2 : ℕ) : ℕ∞) ≤ p.order) (i : Fin 1) :
    (finOneShiftAuto p hp : Fin 1 → MvPowerSeries (Fin 1) R) i = X 0 + p := rfl

private lemma finOneShiftAuto_mem {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    {p : MvPowerSeries (Fin 1) R} (hp : ((m + 1 : ℕ) : ℕ∞) ≤ p.order) :
    finOneShiftAuto p (le_trans (by exact_mod_cast (by omega : 2 ≤ m + 1)) hp) ∈
      congruenceSubgroup (Fin 1) R m := by
  rw [mem_congruenceSubgroup_iff_order]
  intro i; rw [Fin.eq_zero i, finOneShiftAuto_apply]; simpa [add_sub_cancel_left] using hp

private noncomputable def finOnePolyOfCoeff {R : Type*} [CommRing R] (m N : ℕ) (c : ℕ → R) :
    MvPowerSeries (Fin 1) R :=
  ∑ j ∈ Finset.Icc (m + 1) N, C (c j) * X 0 ^ j

private lemma order_finOnePolyOfCoeff {R : Type*} [CommRing R] (m N : ℕ) (c : ℕ → R) :
    ((m + 1 : ℕ) : ℕ∞) ≤ (finOnePolyOfCoeff m N c).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [finOnePolyOfCoeff, map_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj; rw [finOne_finsupp_eq d, coeff_C_mul_X_pow_finOne, ite_eq_right]
  rw [finOne_degree_eq] at hd; omega

private lemma coeff_finOnePolyOfCoeff {R : Type*} [CommRing R] (m N : ℕ) (c : ℕ → R) (d : ℕ) :
    coeff (Finsupp.single 0 d) (finOnePolyOfCoeff m N c) =
      if m + 1 ≤ d ∧ d ≤ N then c d else 0 := by
  rw [finOnePolyOfCoeff, map_sum]; simp_rw [coeff_C_mul_X_pow_finOne]
  split_ifs with hd
  · rw [Finset.sum_eq_single d (fun _ _ h ↦ ite_eq_right (ne_comm.mp h))
      (fun h ↦ absurd (Finset.mem_Icc.mpr hd) h), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [ite_eq_right]; rintro rfl; exact hd hj

private lemma jetMk_finOnePolyOfCoeff_congr {R : Type*} [CommRing R] {m N : ℕ}
    (hm : 1 ≤ m) {φ : CoordAuto (Fin 1) R} (hφ : φ ∈ congruenceSubgroup (Fin 1) R m)
    {c : ℕ → R} (hc : ∀ j, m + 1 ≤ j → j ≤ N → c j = coeff (Finsupp.single 0 j) (φ 0)) :
    jetMk (Fin 1) R N (finOneShiftAuto (finOnePolyOfCoeff m N c)
        (le_trans (by exact_mod_cast (by omega : 2 ≤ m + 1)) (order_finOnePolyOfCoeff _ _ _))) =
      jetMk (Fin 1) R N φ := by
  rw [jetMk_eq_iff]; funext i; ext d
  rw [Fin.eq_zero i, coeff_truncTotalFamily, coeff_truncTotalFamily]
  split_ifs with hd
  · rw [finOneShiftAuto_apply, map_add, finOne_finsupp_eq d, coeff_finOnePolyOfCoeff]
    rw [finOne_degree_eq] at hd
    by_cases hdm : d 0 ≤ m
    · have hX := congrArg (fun f : Fin 1 → MvPowerSeries (Fin 1) R ↦
        coeff (Finsupp.single 0 (d 0)) (f 0)) ((mem_congruenceSubgroup_iff_of_pos hm).mp hφ)
      rw [coeff_truncTotalFamily, ite_eq_left (by simp [hdm])] at hX
      rw [ite_eq_right (by omega), add_zero, hX]
    · rw [coeff_X_finOne_single, ite_eq_right (by omega), zero_add,
        ite_eq_left ⟨by omega, hd⟩, hc (d 0) (by omega) hd]
  · rfl

private lemma coeff_jetRep_finOnePolyOfCoeff {R : Type*} [CommRing R] {m N : ℕ}
    (hm : 1 ≤ m) {c : ℕ → R} {d : ℕ} (hd1 : m + 1 ≤ d) (hd2 : d ≤ N) :
    coeff (Finsupp.single 0 d) (jetRep (Fin 1) R N (jetMk (Fin 1) R N (finOneShiftAuto
        (finOnePolyOfCoeff m N c) (le_trans (by exact_mod_cast (by omega : 2 ≤ m + 1))
          (order_finOnePolyOfCoeff _ _ _)))) 0) = c d := by
  have hdeg : (Finsupp.single (0 : Fin 1) d).degree ≤ N := by rw [Finsupp.degree_single]; exact hd2
  rw [coeff_jetRep_eq N _ _ rfl hdeg 0, finOneShiftAuto_apply, map_add, coeff_X_finOne_single,
    ite_eq_right (by omega), zero_add, coeff_finOnePolyOfCoeff, ite_eq_left ⟨hd1, hd2⟩]

private lemma jetMk_finOne_ne_of_coeff {R : Type*} [CommRing R] {N d : ℕ} (hd : d ≤ N)
    {φ ψ : CoordAuto (Fin 1) R}
    (h : coeff (Finsupp.single 0 d) (φ 0) ≠ coeff (Finsupp.single 0 d) (ψ 0)) :
    jetMk (Fin 1) R N φ ≠ jetMk (Fin 1) R N ψ := fun hmk ↦ by
  rw [jetMk_eq_iff] at hmk
  have hc := congrArg (fun f : Fin 1 → MvPowerSeries (Fin 1) R ↦
    coeff (Finsupp.single 0 d) (f 0)) hmk
  rw [coeff_truncTotalFamily, coeff_truncTotalFamily,
    ite_eq_left (by rw [Finsupp.degree_single]; exact hd),
    ite_eq_left (by rw [Finsupp.degree_single]; exact hd)] at hc
  exact h hc

end FinOneHelpers

/-! ### Four unconditional `1`-dimensional abelian isomorphisms -/

section FinOneAbelianIsos

section CaseOne

private def glFinOneEquivUnits (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 1) R ≃* Rˣ where
  toFun A := Matrix.GeneralLinearGroup.det A
  invFun u := Matrix.GeneralLinearGroup.scalar (Fin 1) u
  left_inv A := Matrix.GeneralLinearGroup.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  right_inv u := Units.ext <| by simp
  map_mul' A B := map_mul _ A B

private lemma isMulCommutative_jetGroup_finOne_one_ring (R : Type*) [CommRing R] :
    IsMulCommutative (JetGroup (Fin 1) R 1) :=
  isMulCommutative_of_mulEquiv ((jetGroupOneEquivGL (Fin 1) R).trans (glFinOneEquivUnits R))

/-- First-order one-dimensional jet group isomorphism `G_1(1, K) ≃* Kˣ` over every field `K`. -/
noncomputable def jetGroupOneFinOneEquivUnits (K : Type*) [Field K] :
    JetGroup (Fin 1) K 1 ≃* Kˣ :=
  (jetGroupOneEquivGL (Fin 1) K).trans (glFinOneEquivUnits K)

/-- Evaluation of `jetGroupOneFinOneEquivUnits` on `jetMk (Fin 1) K 1 φ`. -/
@[simp] theorem jetGroupOneFinOneEquivUnits_mk {K : Type*} [Field K] (φ : CoordAuto (Fin 1) K) :
    (jetGroupOneFinOneEquivUnits K (jetMk (Fin 1) K 1 φ) : K) =
      coeff (Finsupp.single 0 1) (φ 0) := by
  rw [jetGroupOneFinOneEquivUnits, MulEquiv.trans_apply, jetGroupOneEquivGL_apply]
  change (Matrix.GeneralLinearGroup.det (jacobianHom φ) : K) = _
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one, jacobianHom_apply,
    originJacobian_eq_coeff_single]

/-- Commutativity of `G_1(1, K)` over every field `K`. -/
theorem isMulCommutative_jetGroup_finOne_one (K : Type*) [Field K] :
    IsMulCommutative (JetGroup (Fin 1) K 1) :=
  isMulCommutative_jetGroup_finOne_one_ring K

end CaseOne

section CaseEvenAndOdd

private lemma coeff_linearized_mul_finOne {R : Type*} [CommRing R] {N m : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hN2m : N ≤ 2 * m) {φ ψ : CoordAuto (Fin 1) R}
    (hφ : φ ∈ congruenceSubgroup (Fin 1) R m) (hψ : ψ ∈ congruenceSubgroup (Fin 1) R m)
    {d : ℕ} (hd1 : m + 1 ≤ d) (hd2 : d ≤ N) :
    coeff (Finsupp.single 0 d)
        (((φ * ψ : CoordAuto (Fin 1) R) : Fin 1 → MvPowerSeries (Fin 1) R) 0) =
      coeff (Finsupp.single 0 d) (φ 0) + coeff (Finsupp.single 0 d) (ψ 0) := by
  have hc := congrArg (fun f : Fin 1 → MvPowerSeries (Fin 1) R ↦
      coeff (Finsupp.single 0 d) (f 0))
    (truncTotalFamily_mul_of_mem_congruenceSubgroup_of_le hm hN hN2m hφ hψ)
  rw [coeff_truncTotalFamily, ite_eq_left (by simp [hd2])] at hc
  simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub, coeff_truncTotalFamily,
    Finsupp.degree_single, hd2, ↓reduceIte] at hc
  rw [hc, coeff_X_finOne_single, ite_eq_right (by omega)]; ring

private lemma order_X_add_finSum_ge {R : Type*} [CommRing R] (N m : ℕ)
    (c : Fin (N - m) → R) :
    ((m + 1 : ℕ) : ℕ∞) ≤
      (∑ idx : Fin (N - m), C (c idx) * X 0 ^ (m + 1 + idx.1) : MvPowerSeries (Fin 1) R).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [map_sum]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [finOne_finsupp_eq d, coeff_C_mul_X_pow_finOne, ite_eq_right]
  rw [finOne_degree_eq] at hd; omega

/-- Adding a finite linear combination of monomials `X₀^{m+1}, ..., X₀^N` (`1 ≤ m`) to `X₀`
defines a formal coordinate automorphism in one variable. -/
theorem isFormalCoordAuto_X_add_finSum {R : Type*} [CommRing R] {N m : ℕ} (hm : 1 ≤ m)
    (c : Fin (N - m) → R) :
    IsFormalCoordAuto (fun _ : Fin 1 ↦
      X 0 + ∑ idx : Fin (N - m), C (c idx) * X 0 ^ (m + 1 + idx.1)) :=
  isFormalCoordAuto_X_add_higher _
    (le_trans (by exact_mod_cast (by omega : 2 ≤ m + 1)) (order_X_add_finSum_ge N m c))

/-- General linear abelian isomorphism for `1 ≤ m ≤ N ≤ 2 * m`. -/
noncomputable def relCongruenceKernelFinOneEquivFun {K : Type*} [Field K] {N m : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hN2m : N ≤ 2 * m) :
    relCongruenceKernel (Fin 1) K N m ≃* Multiplicative (Fin (N - m) → K) where
  toFun x := Multiplicative.ofAdd fun idx : Fin (N - m) ↦
    coeff (Finsupp.single 0 (m + 1 + idx.1)) (jetRep (Fin 1) K N x.1 0)
  invFun c :=
    let p := finOnePolyOfCoeff m N fun j ↦
      if h : m + 1 ≤ j ∧ j ≤ N then Multiplicative.toAdd c ⟨j - (m + 1), by omega⟩ else 0
    ⟨jetMk (Fin 1) K N (finOneShiftAuto p
        (le_trans (by exact_mod_cast (by omega : 2 ≤ m + 1)) (order_finOnePolyOfCoeff _ _ _))),
      (mem_relCongruenceKernel_iff hmN _).mpr
        (finOneShiftAuto_mem hm (order_finOnePolyOfCoeff _ _ _))⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    refine (jetMk_finOnePolyOfCoeff_congr hm (jetRep_mem_congruenceSubgroup hmN x.2)
      fun j hj1 hj2 ↦ ?_).trans (jetMk_jetRep (Fin 1) K N x.1)
    rw [toAdd_ofAdd, dite_eq_left ⟨hj1, hj2⟩, show m + 1 + (j - (m + 1)) = j by omega]
  right_inv c := by
    apply Equiv.injective Multiplicative.toAdd; funext idx; dsimp only
    rw [toAdd_ofAdd, coeff_jetRep_finOnePolyOfCoeff hm (by omega) (by omega),
      dite_eq_left (by omega)]
    exact congrArg (Multiplicative.toAdd c) (Fin.ext (by dsimp; omega))
  map_mul' x y := by
    apply Equiv.injective Multiplicative.toAdd; rw [toAdd_mul]; funext idx
    have hdeg : (Finsupp.single (0 : Fin 1) (m + 1 + idx.1)).degree ≤ N := by
      rw [Finsupp.degree_single]; omega
    rw [toAdd_ofAdd, Pi.add_apply, toAdd_ofAdd, toAdd_ofAdd,
      coeff_jetRep_eq N (x * y).1 (jetRep (Fin 1) K N x.1 * jetRep (Fin 1) K N y.1)
        (by rw [map_mul, jetMk_jetRep, jetMk_jetRep]; rfl) hdeg 0]
    exact coeff_linearized_mul_finOne hm (by omega) hN2m
      (jetRep_mem_congruenceSubgroup hmN x.2) (jetRep_mem_congruenceSubgroup hmN y.2)
      (by omega) (by omega)

/-- Evaluation of `relCongruenceKernelFinOneEquivFun` on `jetMk (Fin 1) K N φ`. -/
@[simp] theorem relCongruenceKernelFinOneEquivFun_mk {K : Type*} [Field K] {N m : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hN2m : N ≤ 2 * m) (φ : CoordAuto (Fin 1) K)
    (hφ : jetMk (Fin 1) K N φ ∈ relCongruenceKernel (Fin 1) K N m) :
    relCongruenceKernelFinOneEquivFun hm hmN hN2m ⟨jetMk (Fin 1) K N φ, hφ⟩ =
      Multiplicative.ofAdd fun idx : Fin (N - m) ↦
        coeff (Finsupp.single 0 (m + 1 + idx.1)) (φ 0) := by
  apply Equiv.injective Multiplicative.toAdd; funext idx
  have hdeg : (Finsupp.single (0 : Fin 1) (m + 1 + idx.1)).degree ≤ N := by
    rw [Finsupp.degree_single]; omega
  change (coeff (Finsupp.single 0 (m + 1 + idx.1))
    (jetRep (Fin 1) K N (jetMk (Fin 1) K N φ) 0)) = _
  rw [coeff_jetRep_eq N (jetMk (Fin 1) K N φ) φ rfl hdeg 0, toAdd_ofAdd]

/-- Inverse evaluation of `relCongruenceKernelFinOneEquivFun` on `Multiplicative.ofAdd c`. -/
@[simp] theorem relCongruenceKernelFinOneEquivFun_symm_ofAdd {K : Type*} [Field K] {N m : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (hN2m : N ≤ 2 * m) (c : Fin (N - m) → K) :
    ((relCongruenceKernelFinOneEquivFun (K := K) hm hmN hN2m).symm (Multiplicative.ofAdd c) :
        JetGroup (Fin 1) K N) =
      jetMk (Fin 1) K N ⟨fun _ : Fin 1 ↦
        X 0 + ∑ idx : Fin (N - m), C (c idx) * X 0 ^ (m + 1 + idx.1),
        isFormalCoordAuto_X_add_finSum hm c⟩ := by
  let q : CoordAuto (Fin 1) K :=
    ⟨fun _ : Fin 1 ↦ X 0 + ∑ idx : Fin (N - m), C (c idx) * X 0 ^ (m + 1 + idx.1),
      isFormalCoordAuto_X_add_finSum hm c⟩
  have hq : jetMk (Fin 1) K N q ∈ relCongruenceKernel (Fin 1) K N m := by
    rw [mem_relCongruenceKernel_iff hmN, mem_congruenceSubgroup_iff_order]
    intro i; rw [Fin.eq_zero i]
    simpa [q, coe_mk, add_sub_cancel_left] using order_X_add_finSum_ge N m c
  refine congrArg Subtype.val
    (((relCongruenceKernelFinOneEquivFun (K := K) hm hmN hN2m).symm_apply_eq
      (y := ⟨jetMk (Fin 1) K N q, hq⟩)).mpr ?_)
  rw [relCongruenceKernelFinOneEquivFun_mk]
  apply Equiv.injective Multiplicative.toAdd; funext idx
  rw [toAdd_ofAdd, toAdd_ofAdd]; symm
  change coeff (Finsupp.single (0 : Fin 1) (m + 1 + idx.1))
    (X 0 + ∑ j : Fin (N - m), C (c j) * X 0 ^ (m + 1 + j.1)) = c idx
  rw [map_add, coeff_X_finOne_single, ite_eq_right (by omega), zero_add, map_sum]
  simp_rw [coeff_C_mul_X_pow_finOne]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hj; rw [ite_eq_right]; intro heq; exact hj (Fin.ext (by omega))
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Isomorphism `G_{2k, m}(1, K) ≃* Multiplicative (Fin (2 * k - m) → K)` for `1 ≤ k` and
`k ≤ m ≤ 2 * k`. -/
noncomputable def relCongruenceKernelFinOneEvenEquiv {K : Type*} [Field K] {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : m ≤ 2 * k) :
    relCongruenceKernel (Fin 1) K (2 * k) m ≃* Multiplicative (Fin (2 * k - m) → K) :=
  relCongruenceKernelFinOneEquivFun (by omega) hmk (by omega)

/-- Forward evaluation of `relCongruenceKernelFinOneEvenEquiv` on `jetMk (Fin 1) K (2 * k) φ`. -/
@[simp] theorem relCongruenceKernelFinOneEvenEquiv_mk {K : Type*} [Field K] {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : m ≤ 2 * k) (φ : CoordAuto (Fin 1) K)
    (hφ : jetMk (Fin 1) K (2 * k) φ ∈ relCongruenceKernel (Fin 1) K (2 * k) m) :
    relCongruenceKernelFinOneEvenEquiv hk hkm hmk ⟨jetMk (Fin 1) K (2 * k) φ, hφ⟩ =
      Multiplicative.ofAdd fun idx : Fin (2 * k - m) ↦
        coeff (Finsupp.single 0 (m + 1 + idx.1)) (φ 0) :=
  relCongruenceKernelFinOneEquivFun_mk (by omega) hmk (by omega) φ hφ

/-- Inverse evaluation of `relCongruenceKernelFinOneEvenEquiv` on `Multiplicative.ofAdd c`. -/
@[simp] theorem relCongruenceKernelFinOneEvenEquiv_symm_ofAdd {K : Type*} [Field K] {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : m ≤ 2 * k) (c : Fin (2 * k - m) → K) :
    ((relCongruenceKernelFinOneEvenEquiv (K := K) hk hkm hmk).symm (Multiplicative.ofAdd c) :
        JetGroup (Fin 1) K (2 * k)) =
      jetMk (Fin 1) K (2 * k) ⟨fun _ : Fin 1 ↦
        X 0 + ∑ idx : Fin (2 * k - m), C (c idx) * X 0 ^ (m + 1 + idx.1),
        isFormalCoordAuto_X_add_finSum (by omega) c⟩ :=
  relCongruenceKernelFinOneEquivFun_symm_ofAdd (by omega) hmk (by omega) c

/-- Commutativity of `G_{2k, m}(1, K)` for `1 ≤ k` and `k ≤ m ≤ 2k`. -/
theorem isMulCommutative_relCongruenceKernel_finOne_even {K : Type*} [Field K] {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : m ≤ 2 * k) :
    IsMulCommutative (relCongruenceKernel (Fin 1) K (2 * k) m) :=
  isMulCommutative_of_mulEquiv (relCongruenceKernelFinOneEvenEquiv hk hkm hmk)

/-- Isomorphism `G_{2k + 1, m}(1, K) ≃* Multiplicative (Fin (2 * k + 1 - m) → K)` for
`k + 1 ≤ m ≤ 2 * k + 1`. -/
noncomputable def relCongruenceKernelFinOneOddEquiv {K : Type*} [Field K] {k m : ℕ}
    (hkm : k + 1 ≤ m) (hmk : m ≤ 2 * k + 1) :
    relCongruenceKernel (Fin 1) K (2 * k + 1) m ≃* Multiplicative (Fin (2 * k + 1 - m) → K) :=
  relCongruenceKernelFinOneEquivFun (by omega) hmk (by omega)

/-- Forward evaluation of `relCongruenceKernelFinOneOddEquiv` on
`jetMk (Fin 1) K (2 * k + 1) φ`. -/
@[simp] theorem relCongruenceKernelFinOneOddEquiv_mk {K : Type*} [Field K] {k m : ℕ}
    (hkm : k + 1 ≤ m) (hmk : m ≤ 2 * k + 1) (φ : CoordAuto (Fin 1) K)
    (hφ : jetMk (Fin 1) K (2 * k + 1) φ ∈ relCongruenceKernel (Fin 1) K (2 * k + 1) m) :
    relCongruenceKernelFinOneOddEquiv hkm hmk ⟨jetMk (Fin 1) K (2 * k + 1) φ, hφ⟩ =
      Multiplicative.ofAdd fun idx : Fin (2 * k + 1 - m) ↦
        coeff (Finsupp.single 0 (m + 1 + idx.1)) (φ 0) :=
  relCongruenceKernelFinOneEquivFun_mk (by omega) hmk (by omega) φ hφ

/-- Inverse evaluation of `relCongruenceKernelFinOneOddEquiv` on `Multiplicative.ofAdd c`. -/
@[simp] theorem relCongruenceKernelFinOneOddEquiv_symm_ofAdd {K : Type*} [Field K] {k m : ℕ}
    (hkm : k + 1 ≤ m) (hmk : m ≤ 2 * k + 1) (c : Fin (2 * k + 1 - m) → K) :
    ((relCongruenceKernelFinOneOddEquiv (K := K) hkm hmk).symm (Multiplicative.ofAdd c) :
        JetGroup (Fin 1) K (2 * k + 1)) =
      jetMk (Fin 1) K (2 * k + 1) ⟨fun _ : Fin 1 ↦
        X 0 + ∑ idx : Fin (2 * k + 1 - m), C (c idx) * X 0 ^ (m + 1 + idx.1),
        isFormalCoordAuto_X_add_finSum (by omega) c⟩ :=
  relCongruenceKernelFinOneEquivFun_symm_ofAdd (by omega) hmk (by omega) c

/-- Commutativity of `G_{2k + 1, m}(1, K)` for `k + 1 ≤ m ≤ 2k + 1`. -/
theorem isMulCommutative_relCongruenceKernel_finOne_odd {K : Type*} [Field K] {k m : ℕ}
    (hkm : k + 1 ≤ m) (hmk : m ≤ 2 * k + 1) :
    IsMulCommutative (relCongruenceKernel (Fin 1) K (2 * k + 1) m) :=
  isMulCommutative_of_mulEquiv (relCongruenceKernelFinOneOddEquiv hkm hmk)

end CaseEvenAndOdd

section CaseMid

private lemma coeff_C_mul_add_pow_of_le {R : Type*} [CommRing R] {k d : ℕ}
    (hd : d ≤ 2 * k + 1) (a b : R) :
    coeff (Finsupp.single 0 d)
        (C a * (X 0 + C b * X 0 ^ (k + 1) : MvPowerSeries (Fin 1) R) ^ (k + 1)) =
      (if d = k + 1 then a else 0) +
        (if d = 2 * k + 1 then ((k + 1 : ℕ) : R) * a * b else 0) := by
  rw [add_pow]
  have hterm : ∀ r ∈ Finset.range (k + 2),
      C a * (X 0 ^ r * (C b * X 0 ^ (k + 1)) ^ (k + 1 - r) *
        ((k + 1).choose r : MvPowerSeries (Fin 1) R)) =
        C (a * b ^ (k + 1 - r) * ((k + 1).choose r : R)) *
          X 0 ^ (r + (k + 1) * (k + 1 - r)) := fun r _ ↦ by
    calc C a * (X 0 ^ r * (C b * X 0 ^ (k + 1)) ^ (k + 1 - r) *
            ((k + 1).choose r : MvPowerSeries (Fin 1) R))
        = (C a * C (b ^ (k + 1 - r)) * C ((k + 1).choose r : R)) *
            (X 0 ^ r * X 0 ^ ((k + 1) * (k + 1 - r))) := by
          rw [mul_pow, ← pow_mul, ← map_pow C,
            show ((k + 1).choose r : MvPowerSeries (Fin 1) R) = C ((k + 1).choose r : R) from
              (map_natCast C _).symm]
          ring1
      _ = C (a * b ^ (k + 1 - r) * ((k + 1).choose r : R)) *
            X 0 ^ (r + (k + 1) * (k + 1 - r)) := by
          rw [← map_mul C, ← map_mul C, ← pow_add]
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, map_sum]; simp_rw [coeff_C_mul_X_pow_finOne]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have htail : ∑ r ∈ Finset.range k,
      (if d = r + (k + 1) * (k + 1 - r) then a * b ^ (k + 1 - r) * ((k + 1).choose r : R)
        else 0) = 0 := Finset.sum_eq_zero fun r hr ↦ by
    rw [Finset.mem_range] at hr
    have hmul : 2 * k + 2 ≤ (k + 1) * (k + 1 - r) :=
      calc 2 * k + 2 = (k + 1) * 2 := by ring
        _ ≤ (k + 1) * (k + 1 - r) := Nat.mul_le_mul_left (k + 1) (by omega)
    rw [ite_eq_right]; intro hde; omega
  rw [htail, zero_add,
    show k + (k + 1) * (k + 1 - k) = 2 * k + 1 by rw [show k + 1 - k = 1 by omega, mul_one]; omega,
    show k + 1 + (k + 1) * (k + 1 - (k + 1)) = k + 1 by rw [Nat.sub_self, mul_zero, add_zero],
    show k + 1 - k = 1 by omega, pow_one, Nat.choose_succ_self_right, Nat.sub_self, pow_zero,
    mul_one, Nat.choose_self, Nat.cast_one, mul_one]
  by_cases h1 : d = k + 1
  · subst h1; by_cases hk0 : k = 0
    · subst hk0; simp; ring
    · simp [show k ≠ 2 * k by omega]
  · by_cases h2 : d = 2 * k + 1
    · subst h2; simp [show 2 * k ≠ k by omega]; ring
    · simp [h1, h2]

private lemma substComp_mid_finOne_coeff {R : Type*} [CommRing R] {k d : ℕ} (hk : 1 ≤ k)
    (hd1 : k + 1 ≤ d) (hd2 : d ≤ 2 * k + 1) {φ ψ : CoordAuto (Fin 1) R}
    (hφ : φ ∈ congruenceSubgroup (Fin 1) R k) (hψ : ψ ∈ congruenceSubgroup (Fin 1) R k) :
    coeff (Finsupp.single 0 d)
        (((φ * ψ : CoordAuto (Fin 1) R) : Fin 1 → MvPowerSeries (Fin 1) R) 0) =
      coeff (Finsupp.single 0 d) (φ 0) + coeff (Finsupp.single 0 d) (ψ 0) +
        if d = 2 * k + 1 then
          ((k + 1 : ℕ) : R) *
            coeff (Finsupp.single 0 (k + 1)) (φ 0) * coeff (Finsupp.single 0 (k + 1)) (ψ 0)
        else 0 := by
  let S : ℕ → R := fun j ↦ coeff (Finsupp.single 0 d) (truncTotalFamily (2 * k + 1)
    (substComp (homogCompFamily j (φ : Fin 1 → MvPowerSeries (Fin 1) R))
      (truncTotalFamily (2 * k + 1 + 1 - j) (ψ : Fin 1 → MvPowerSeries (Fin 1) R))) 0)
  have htrφ := (mem_congruenceSubgroup_iff_of_pos hk).mp hφ
  have htrψ := (mem_congruenceSubgroup_iff_of_pos hk).mp hψ
  have hc := congrArg (fun f : Fin 1 → MvPowerSeries (Fin 1) R ↦ coeff (Finsupp.single 0 d) (f 0))
    (truncTotalFamily_substComp φ.constantCoeff_apply ψ.constantCoeff_apply (2 * k + 1))
  rw [← coe_mul, coeff_truncTotalFamily, ite_eq_left (by simp [hd2]), Finset.sum_apply, map_sum,
    ← Finset.Ico_succ_right_eq_Icc, show Order.succ (2 * k + 1) = 2 * k + 2 from rfl,
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ 2 * k + 2),
    ← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ k + 1) (by omega : k + 1 ≤ 2 * k + 2),
    ← Finset.sum_Ico_consecutive _ (by omega : k + 1 ≤ k + 2) (by omega : k + 2 ≤ 2 * k + 2),
    show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton,
    show Finset.Ico (k + 1) (k + 2) = {k + 1} from by ext a; simp, Finset.sum_singleton] at hc
  have hj1 : S 1 = coeff (Finsupp.single 0 d) (ψ 0) := by
    have hφ1 : homogCompFamily 1 (φ : Fin 1 → MvPowerSeries (Fin 1) R) = X := by
      rw [← homogCompFamily_truncTotalFamily_of_le hk (φ : _), htrφ, homogCompFamily_one_X]
    dsimp only [S]
    rw [hφ1, X_substComp fun i ↦ by rw [constantCoeff_truncTotalFamily, ψ.constantCoeff_apply],
      show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, truncTotalFamily_idem, coeff_truncTotalFamily,
      ite_eq_left (by simp [hd2])]
  have hjmid : ∑ j ∈ Finset.Ico 2 (k + 1), S j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [Finset.mem_Ico] at hj; dsimp only [S]
    have hφj : homogCompFamily j (φ : Fin 1 → MvPowerSeries (Fin 1) R) = 0 := by
      rw [← homogCompFamily_truncTotalFamily_of_le (by omega : j ≤ k) (φ : _), htrφ,
        homogCompFamily_X_of_ne (by omega)]
    have hsub0 : substComp (0 : Fin 1 → MvPowerSeries (Fin 1) R)
        (truncTotalFamily (2 * k + 1 + 1 - j) (ψ : Fin 1 → MvPowerSeries (Fin 1) R)) = 0 :=
      funext fun i ↦ by
        rw [substComp_apply, Pi.zero_apply, ← map_zero (C (R := R) (σ := Fin 1)), subst_C,
          map_zero]
    rw [hφj, hsub0, truncTotalFamily_zero_arg, Pi.zero_apply, map_zero]
  have hjk1 : S (k + 1) = (if d = k + 1 then coeff (Finsupp.single 0 (k + 1)) (φ 0) else 0) +
      (if d = 2 * k + 1 then ((k + 1 : ℕ) : R) *
        coeff (Finsupp.single 0 (k + 1)) (φ 0) * coeff (Finsupp.single 0 (k + 1)) (ψ 0)
      else 0) := by
    have hψk1 : truncTotalFamily (2 * k + 1 + 1 - (k + 1)) (ψ : Fin 1 → MvPowerSeries (Fin 1) R) =
        fun _ ↦ X 0 + C (coeff (Finsupp.single 0 (k + 1)) (ψ 0)) * X 0 ^ (k + 1) := by
      rw [show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega, truncTotalFamily_eq_sum_homogCompFamily,
        Finset.sum_range_succ, ← show truncTotalFamily k (ψ : Fin 1 → MvPowerSeries (Fin 1) R) =
          ∑ j ∈ Finset.range (k + 1), homogCompFamily j (ψ : Fin 1 → MvPowerSeries (Fin 1) R) by
          rw [truncTotalFamily_eq_sum_homogCompFamily],
        htrψ, homogCompFamily_finOne]
      funext i; rw [Fin.eq_zero i, Pi.add_apply]
    have hs := hasSubst_of_constantCoeff_zero fun _ : Fin 1 ↦ show constantCoeff
        ((X 0 + C (coeff (Finsupp.single 0 (k + 1)) (ψ 0)) * X 0 ^ (k + 1) :
          MvPowerSeries (Fin 1) R)) = 0 by
      rw [map_add, constantCoeff_X, zero_add, map_mul, constantCoeff_C, map_pow,
        constantCoeff_X, zero_pow (by omega), mul_zero]
    dsimp only [S]
    rw [coeff_truncTotalFamily, ite_eq_left (by simp [hd2]), homogCompFamily_finOne, hψk1,
      substComp_apply, ← substAlgHom_apply hs, map_mul, map_pow, substAlgHom_apply hs, subst_C,
      substAlgHom_apply hs, subst_X hs]
    exact coeff_C_mul_add_pow_of_le hd2 _ _
  have hjhi : ∑ j ∈ Finset.Ico (k + 2) (2 * k + 2), S j =
      if k + 2 ≤ d then coeff (Finsupp.single 0 d) (φ 0) else 0 := by
    have hterm : ∀ j ∈ Finset.Ico (k + 2) (2 * k + 2),
        S j = if d = j then coeff (Finsupp.single 0 d) (φ 0) else 0 := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; dsimp only [S]
      have hψj : truncTotalFamily (2 * k + 1 + 1 - j) (ψ : Fin 1 → MvPowerSeries (Fin 1) R) =
          X := by
        rw [← truncTotalFamily_truncTotalFamily_of_le (by omega : 2 * k + 1 + 1 - j ≤ k) (ψ : _),
          htrψ, truncTotalFamily_X_of_pos (by omega)]
      rw [hψj, substComp_X_right, coeff_truncTotalFamily, ite_eq_left (by simp [hd2]),
        coeff_homogCompFamily, Finsupp.degree_single]
    rw [Finset.sum_congr rfl hterm]
    by_cases hdk2 : k + 2 ≤ d
    · rw [ite_eq_left hdk2, Finset.sum_eq_single d (fun _ _ h ↦ ite_eq_right (ne_comm.mp h))
        (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨hdk2, by omega⟩) h), ite_eq_left rfl]
    · rw [ite_eq_right hdk2, Finset.sum_eq_zero]
      intro j hj; rw [Finset.mem_Ico] at hj; rw [ite_eq_right (by omega)]
  change _ = S 1 + ((∑ j ∈ Finset.Ico 2 (k + 1), S j) +
    (S (k + 1) + ∑ j ∈ Finset.Ico (k + 2) (2 * k + 2), S j)) at hc
  rw [hc, hj1, hjmid, hjk1, hjhi, zero_add]
  by_cases hdk1 : d = k + 1
  · subst hdk1; rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ k + 2 ≤ k + 1),
      ite_eq_right (by omega : k + 1 ≠ 2 * k + 1)]; ring
  · rw [ite_eq_right hdk1, ite_eq_left (by omega : k + 2 ≤ d)]; ring

private noncomputable def relCongruenceKernelFinOneMidEquivRing {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) :
    relCongruenceKernel (Fin 1) R (2 * k + 1) k ≃*
      Multiplicative (Fin (k - 1) → R) × OmegaGroup R ((k + 1 : ℕ) : R) where
  toFun x :=
    (Multiplicative.ofAdd fun idx : Fin (k - 1) ↦
        coeff (Finsupp.single 0 (k + 2 + idx.1)) (jetRep (Fin 1) R (2 * k + 1) x.1 0),
      ⟨coeff (Finsupp.single 0 (k + 1)) (jetRep (Fin 1) R (2 * k + 1) x.1 0),
        coeff (Finsupp.single 0 (2 * k + 1)) (jetRep (Fin 1) R (2 * k + 1) x.1 0)⟩)
  invFun p :=
    let poly := finOnePolyOfCoeff k (2 * k + 1) fun j ↦
      if j = k + 1 then p.2.fst
      else if j = 2 * k + 1 then p.2.snd
      else if h : k + 2 ≤ j ∧ j ≤ 2 * k then Multiplicative.toAdd p.1 ⟨j - (k + 2), by omega⟩
      else 0
    ⟨jetMk (Fin 1) R (2 * k + 1) (finOneShiftAuto poly
        (le_trans (by exact_mod_cast (by omega : 2 ≤ k + 1)) (order_finOnePolyOfCoeff _ _ _))),
      (mem_relCongruenceKernel_iff (by omega : k ≤ 2 * k + 1) _).mpr
        (finOneShiftAuto_mem hk (order_finOnePolyOfCoeff _ _ _))⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    refine (jetMk_finOnePolyOfCoeff_congr hk
      (jetRep_mem_congruenceSubgroup (by omega : k ≤ 2 * k + 1) x.2) fun j hj1 hj2 ↦ ?_).trans
      (jetMk_jetRep (Fin 1) R (2 * k + 1) x.1)
    by_cases h1 : j = k + 1
    · rw [ite_eq_left h1, h1]
    · by_cases h2 : j = 2 * k + 1
      · rw [ite_eq_right h1, ite_eq_left h2, h2]
      · rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left ⟨by omega, by omega⟩, toAdd_ofAdd,
          show k + 2 + (j - (k + 2)) = j by omega]
  right_inv p := by
    dsimp only; ext1
    · apply Equiv.injective Multiplicative.toAdd; funext idx
      rw [toAdd_ofAdd, coeff_jetRep_finOnePolyOfCoeff hk (by omega) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg (Multiplicative.toAdd p.1) (Fin.ext (by dsimp; omega))
    · ext
      · rw [coeff_jetRep_finOnePolyOfCoeff hk le_rfl (by omega), ite_eq_left rfl]
      · rw [coeff_jetRep_finOnePolyOfCoeff hk (by omega) le_rfl, ite_eq_right (by omega),
          ite_eq_left rfl]
  map_mul' x y := by
    have hrep : ∀ m : ℕ, m ≤ 2 * k + 1 →
        coeff (Finsupp.single 0 m) (jetRep (Fin 1) R (2 * k + 1) (x * y).1 0) =
          coeff (Finsupp.single 0 m)
            (((jetRep (Fin 1) R (2 * k + 1) x.1 * jetRep (Fin 1) R (2 * k + 1) y.1 :
              CoordAuto (Fin 1) R) : Fin 1 → MvPowerSeries (Fin 1) R) 0) := fun m hm ↦
      coeff_jetRep_eq (2 * k + 1) (x * y).1 _
        (by rw [map_mul, jetMk_jetRep, jetMk_jetRep]; rfl)
        (by rw [Finsupp.degree_single]; exact hm) 0
    have hx := jetRep_mem_congruenceSubgroup (by omega : k ≤ 2 * k + 1) x.2
    have hy := jetRep_mem_congruenceSubgroup (by omega : k ≤ 2 * k + 1) y.2
    ext1
    · apply Equiv.injective Multiplicative.toAdd; funext idx; dsimp only
      rw [Prod.fst_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply,
        hrep (k + 2 + idx.1) (by omega),
        substComp_mid_finOne_coeff hk (by omega) (by omega) hx hy, ite_eq_right (by omega),
        add_zero]
    · dsimp only; ext
      · rw [Prod.snd_mul, OmegaGroup.mul_fst, hrep (k + 1) (by omega),
          substComp_mid_finOne_coeff hk le_rfl (by omega) hx hy, ite_eq_right (by omega), add_zero]
      · rw [Prod.snd_mul, OmegaGroup.mul_snd, hrep (2 * k + 1) le_rfl,
          substComp_mid_finOne_coeff hk (by omega) le_rfl hx hy, ite_eq_left rfl]

/-- For `1 ≤ k`, `relCongruenceKernel (Fin 1) K (2 * k + 1) k ≃*
Multiplicative (Fin (k - 1) → K) × OmegaGroup K ((k + 1 : ℕ) : K)`. -/
noncomputable def relCongruenceKernelFinOneMidEquiv {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k) :
    relCongruenceKernel (Fin 1) K (2 * k + 1) k ≃*
      Multiplicative (Fin (k - 1) → K) × OmegaGroup K ((k + 1 : ℕ) : K) :=
  relCongruenceKernelFinOneMidEquivRing hk

/-- Evaluation of `relCongruenceKernelFinOneMidEquiv` on `jetMk (Fin 1) K (2 * k + 1) φ`. -/
@[simp] theorem relCongruenceKernelFinOneMidEquiv_mk {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    (φ : CoordAuto (Fin 1) K)
    (hφ : jetMk (Fin 1) K (2 * k + 1) φ ∈ relCongruenceKernel (Fin 1) K (2 * k + 1) k) :
    relCongruenceKernelFinOneMidEquiv hk ⟨jetMk (Fin 1) K (2 * k + 1) φ, hφ⟩ =
      (Multiplicative.ofAdd fun idx : Fin (k - 1) ↦
          coeff (Finsupp.single 0 (k + 2 + idx.1)) (φ 0),
        ⟨coeff (Finsupp.single 0 (k + 1)) (φ 0), coeff (Finsupp.single 0 (2 * k + 1)) (φ 0)⟩) := by
  have hc : ∀ m : ℕ, m ≤ 2 * k + 1 →
      coeff (Finsupp.single 0 m) (jetRep (Fin 1) K (2 * k + 1) (jetMk (Fin 1) K (2 * k + 1) φ) 0) =
        coeff (Finsupp.single 0 m) (φ 0) := fun m hm ↦
    coeff_jetRep_eq (2 * k + 1) (jetMk (Fin 1) K (2 * k + 1) φ) φ rfl
      (by rw [Finsupp.degree_single]; exact hm) 0
  ext1
  · apply Equiv.injective Multiplicative.toAdd; funext idx
    change (coeff (Finsupp.single 0 (k + 2 + idx.1))
      (jetRep (Fin 1) K (2 * k + 1) (jetMk (Fin 1) K (2 * k + 1) φ) 0)) = _
    rw [hc (k + 2 + idx.1) (by omega), toAdd_ofAdd]
  · ext
    · exact hc (k + 1) (by omega)
    · exact hc (2 * k + 1) le_rfl

/-- Commutativity of `G_{2k + 1, k}(1, K)` over every field `K` (`1 ≤ k`). -/
theorem isMulCommutative_relCongruenceKernel_finOne_mid {K : Type*} [Field K] {k : ℕ}
    (hk : 1 ≤ k) :
    IsMulCommutative (relCongruenceKernel (Fin 1) K (2 * k + 1) k) :=
  isMulCommutative_of_mulEquiv (relCongruenceKernelFinOneMidEquiv hk)

end CaseMid

end FinOneAbelianIsos

/-! ### Sharp non-abelianness, `1`-D classification, and `𝔽₂` / line-311 errata -/

section NonAbelianAndClassification

private lemma coeff_X_add_X_pow_pow {R : Type*} [CommRing R] {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    coeff (Finsupp.single 0 (a + b - 1))
        ((X 0 + X 0 ^ a : MvPowerSeries (Fin 1) R) ^ b) = (b : R) := by
  rw [add_pow]
  have hterm : ∀ r ∈ Finset.range (b + 1),
      X 0 ^ r * (X 0 ^ a) ^ (b - r) * (b.choose r : MvPowerSeries (Fin 1) R) =
        C (b.choose r : R) * X 0 ^ (r + a * (b - r)) := fun r _ ↦ by
    rw [← pow_mul, show (b.choose r : MvPowerSeries (Fin 1) R) = C (b.choose r : R) from
      (map_natCast C _).symm, mul_comm (X 0 ^ r * X 0 ^ (a * (b - r))), pow_add]
  rw [Finset.sum_congr rfl hterm, map_sum]; simp_rw [coeff_C_mul_X_pow_finOne]
  have hsplit : ∀ f : ℕ → R,
      ∑ r ∈ Finset.range b, f r = (∑ r ∈ Finset.range (b - 1), f r) + f (b - 1) := fun f ↦ by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  rw [Finset.sum_range_succ, hsplit]
  have htail : ∑ r ∈ Finset.range (b - 1),
      (if a + b - 1 = r + a * (b - r) then (b.choose r : R) else 0) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr
      have h1 : 2 * (b - r - 1) ≤ a * (b - r - 1) := Nat.mul_le_mul_right _ ha
      have h2 : a * (b - r) = a * (b - r - 1) + a := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      rw [ite_eq_right]; intro heq; omega
  rw [htail, zero_add,
    show b - 1 + a * (b - (b - 1)) = a + b - 1 by
      rw [show b - (b - 1) = 1 by omega, mul_one]; omega,
    show b + a * (b - b) = b by rw [Nat.sub_self, mul_zero, add_zero],
    ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  have hch := Nat.choose_succ_self_right (b - 1)
  rw [show b - 1 + 1 = b by omega] at hch; rw [hch]

private lemma coeff_subst_shear_pair {R : Type*} [CommRing R] {j a b : ℕ}
    (hj : 1 ≤ j) (hb : b = j + 1 ∨ b = j + 2) (hab : a + b = 2 * j + 3) :
    coeff (Finsupp.single 0 (2 * j + 2))
        (subst (fun _ : Fin 1 ↦ (X 0 + X 0 ^ a : MvPowerSeries (Fin 1) R))
          (X 0 + X 0 ^ b : MvPowerSeries (Fin 1) R)) = (b : R) := by
  have hs : HasSubst (fun _ : Fin 1 ↦ (X 0 + X 0 ^ a : MvPowerSeries (Fin 1) R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by
      rw [map_add, constantCoeff_X, zero_add, map_pow, constantCoeff_X, zero_pow (by omega)]
  rw [← substAlgHom_apply hs, map_add, map_pow, substAlgHom_apply hs, subst_X hs, map_add,
    map_add, coeff_X_finOne_single, ite_eq_right (by omega), zero_add,
    ← one_mul (X 0 ^ a : MvPowerSeries (Fin 1) R), ← map_one C,
    coeff_C_mul_X_pow_finOne, ite_eq_right (by omega), zero_add]
  simpa [show a + b - 1 = 2 * j + 2 by omega] using
    coeff_X_add_X_pow_pow (R := R) (by omega : 2 ≤ a) (by omega : 2 ≤ b)

private lemma not_commute_shear_finOne {R : Type*} [CommRing R] [Nontrivial R] {i j : ℕ}
    (hj : 1 ≤ j) (hji : 2 * j + 2 ≤ i) :
    ∃ x y : relCongruenceKernel (Fin 1) R i j, ¬ Commute x y := by
  have hord1 : ((j + 1 : ℕ) : ℕ∞) ≤ (X 0 ^ (j + 1) : MvPowerSeries (Fin 1) R).order := by
    simpa using order_C_mul_X_pow (1 : R) (j + 1)
  have hord2 : ((j + 2 : ℕ) : ℕ∞) ≤ (X 0 ^ (j + 2) : MvPowerSeries (Fin 1) R).order := by
    simpa using order_C_mul_X_pow (1 : R) (j + 2)
  let φ := finOneShiftAuto (X 0 ^ (j + 1))
    (le_trans (by exact_mod_cast (by omega : 2 ≤ j + 1)) hord1)
  let ψ := finOneShiftAuto (X 0 ^ (j + 2))
    (le_trans (by exact_mod_cast (by omega : 2 ≤ j + 2)) hord2)
  refine ⟨⟨jetMk (Fin 1) R i φ, (mem_relCongruenceKernel_iff (by omega : j ≤ i) φ).mpr
      (finOneShiftAuto_mem hj hord1)⟩,
    ⟨jetMk (Fin 1) R i ψ, (mem_relCongruenceKernel_iff (by omega : j ≤ i) ψ).mpr
      (finOneShiftAuto_mem (by omega) (le_trans (by exact_mod_cast (by omega : j + 1 ≤ j + 2))
        hord2))⟩, fun hcomm ↦ ?_⟩
  have hne : jetMk (Fin 1) R i (φ * ψ) ≠ jetMk (Fin 1) R i (ψ * φ) :=
    jetMk_finOne_ne_of_coeff hji (by
      rw [coe_mul, coe_mul, substComp_apply, substComp_apply]
      change coeff (Finsupp.single 0 (2 * j + 2))
          (subst (fun _ : Fin 1 ↦ (X 0 + X 0 ^ (j + 2) : MvPowerSeries (Fin 1) R))
            (X 0 + X 0 ^ (j + 1) : MvPowerSeries (Fin 1) R)) ≠
        coeff (Finsupp.single 0 (2 * j + 2))
          (subst (fun _ : Fin 1 ↦ (X 0 + X 0 ^ (j + 1) : MvPowerSeries (Fin 1) R))
            (X 0 + X 0 ^ (j + 2) : MvPowerSeries (Fin 1) R))
      rw [coeff_subst_shear_pair hj (Or.inl rfl) (by omega),
        coeff_subst_shear_pair hj (Or.inr rfl) (by omega)]
      intro h
      exact one_ne_zero (calc (1 : R) = ((j + 2 : ℕ) : R) - ((j + 1 : ℕ) : R) := by push_cast; ring
        _ = 0 := sub_eq_zero.mpr h.symm))
  exact hne (by simpa [Subtype.ext_iff, Commute, SemiconjBy] using hcomm)

/-- Non-abelianness of `G_{i, j}(1, K)` for every field `K` whenever `1 ≤ j` and `2 * j + 2 ≤ i`. -/
theorem not_isMulCommutative_relCongruenceKernel_finOne {K : Type*} [Field K] {i j : ℕ}
    (hj : 1 ≤ j) (hji : 2 * j + 2 ≤ i) :
    ¬ IsMulCommutative (relCongruenceKernel (Fin 1) K i j) := fun hcomm ↦ by
  obtain ⟨x, y, hnc⟩ := not_commute_shear_finOne (R := K) hj hji
  exact hnc (hcomm.is_comm.comm x y)

/-- Sharp classification of abelian `G_{i, j}(1, K)` for `1 ≤ j ≤ i` over any field `K`. -/
theorem isMulCommutative_relCongruenceKernel_finOne_iff {K : Type*} [Field K] {i j : ℕ}
    (hj : 1 ≤ j) (hji : j ≤ i) :
    IsMulCommutative (relCongruenceKernel (Fin 1) K i j) ↔ i ≤ 2 * j + 1 := by
  constructor
  · intro hcomm; by_contra hlt
    exact not_isMulCommutative_relCongruenceKernel_finOne hj (by omega) hcomm
  · intro hi
    rcases le_or_gt i (2 * j) with h2j | h2j
    · exact isMulCommutative_relCongruenceKernel h2j
    · have heq : i = 2 * j + 1 := by omega
      subst heq; exact isMulCommutative_relCongruenceKernel_finOne_mid hj

/-- Non-abelianness of `G_i(1, K)` (`j = 0`) for `2 ≤ i` whenever `Nontrivial Kˣ`. -/
theorem not_isMulCommutative_jetGroup_finOne {K : Type*} [Field K] [Nontrivial Kˣ] {i : ℕ}
    (hi : 2 ≤ i) : ¬ IsMulCommutative (JetGroup (Fin 1) K i) := by
  intro hcomm
  obtain ⟨a, ha1⟩ := exists_ne (1 : Kˣ)
  let A : Matrix (Fin 1) (Fin 1) K := Matrix.diagonal fun _ ↦ (a : K)
  let φ : CoordAuto (Fin 1) K := ⟨linearFamily A, isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨constantCoeff_linearFamily A, by
      rw [originJacobian_linearFamily, Matrix.det_diagonal, Fin.prod_univ_one]; exact a.isUnit⟩⟩
  have hord2 : ((2 : ℕ) : ℕ∞) ≤ (X 0 ^ 2 : MvPowerSeries (Fin 1) K).order := by
    simpa using order_C_mul_X_pow (1 : K) 2
  let ψ := finOneShiftAuto (X 0 ^ 2) hord2
  have hφ0 : (φ : Fin 1 → MvPowerSeries (Fin 1) K) 0 = C (a : K) * X 0 := by
    change linearFamily A 0 = _; rw [linearFamily_apply, Fin.sum_univ_one]; simp [A]
  have hφψ : coeff (Finsupp.single 0 2)
      (((φ * ψ : CoordAuto (Fin 1) K) : Fin 1 → MvPowerSeries (Fin 1) K) 0) = (a : K) := by
    have hs := hasSubst_of_constantCoeff_zero ψ.constantCoeff_apply
    rw [coe_mul, substComp_apply, hφ0, ← substAlgHom_apply hs, map_mul, substAlgHom_apply hs,
      subst_C, substAlgHom_apply hs, subst_X hs, finOneShiftAuto_apply, mul_add, map_add,
      coeff_C_mul, coeff_X_finOne_single, ite_eq_right (by decide), mul_zero, zero_add,
      coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  have hψφ : coeff (Finsupp.single 0 2)
      (((ψ * φ : CoordAuto (Fin 1) K) : Fin 1 → MvPowerSeries (Fin 1) K) 0) = (a : K) ^ 2 := by
    have hs := hasSubst_of_constantCoeff_zero φ.constantCoeff_apply
    rw [coe_mul, substComp_apply, finOneShiftAuto_apply, ← substAlgHom_apply hs, map_add,
      map_pow, substAlgHom_apply hs, subst_X hs, hφ0, mul_pow, ← map_pow C, map_add,
      coeff_C_mul, coeff_X_finOne_single, ite_eq_right (by decide), mul_zero, zero_add,
      coeff_C_mul_X_pow_finOne, ite_eq_left rfl]
  have hmk : jetMk (Fin 1) K i (φ * ψ) = jetMk (Fin 1) K i (ψ * φ) := by
    rw [map_mul, map_mul, hcomm.is_comm.comm]
  exact jetMk_finOne_ne_of_coeff hi (fun h ↦ by
    rw [hφψ, hψφ] at h
    rcases mul_eq_zero.mp (calc (a : K) * (1 - (a : K)) = (a : K) - (a : K) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h) with hz | h1z
    · exact a.ne_zero hz
    · exact ha1 (Units.ext (sub_eq_zero.mp h1z).symm)) hmk

/-- Sharp classification of abelian `G_i(1, K)` (`j = 0`, `1 ≤ i`) whenever `Nontrivial Kˣ`. -/
theorem isMulCommutative_jetGroup_finOne_iff {K : Type*} [Field K] [Nontrivial Kˣ] {i : ℕ}
    (hi : 1 ≤ i) : IsMulCommutative (JetGroup (Fin 1) K i) ↔ i = 1 := by
  constructor
  · intro hcomm; by_contra hne; exact not_isMulCommutative_jetGroup_finOne (by omega) hcomm
  · rintro rfl; exact isMulCommutative_jetGroup_finOne_one K

/-- Non-abelianness of the formal coordinate automorphism group `CoordAuto (Fin 1) K`
whenever `Nontrivial Kˣ`. -/
theorem not_isMulCommutative_coordAuto (K : Type*) [Field K] [Nontrivial Kˣ] :
    ¬ IsMulCommutative (CoordAuto (Fin 1) K) := fun hcomm ↦
  not_isMulCommutative_jetGroup_finOne (K := K) (i := 2) le_rfl ⟨⟨fun x y ↦ by
    obtain ⟨φ, rfl⟩ := jetMk_surjective (Fin 1) K 2 x
    obtain ⟨ψ, rfl⟩ := jetMk_surjective (Fin 1) K 2 y
    rw [← map_mul, ← map_mul, hcomm.is_comm.comm]⟩⟩

private lemma congruenceSubgroup_one_zmod2 : congruenceSubgroup (Fin 1) (ZMod 2) 1 = ⊤ := by
  rw [eq_top_iff]; intro φ _
  rw [congruenceSubgroup_one, mem_ker_jacobianHom_iff]
  have hdet := φ.isUnit_det_originJacobian
  rw [Matrix.det_fin_one] at hdet
  have h01 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have h00 : originJacobian (φ : Fin 1 → MvPowerSeries (Fin 1) (ZMod 2)) 0 0 = 1 := by
    rcases h01 (originJacobian (φ : Fin 1 → MvPowerSeries (Fin 1) (ZMod 2)) 0 0) with hz | ho
    · exact absurd hz hdet.ne_zero
    · exact ho
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, h00, Matrix.one_apply_eq]

private lemma isMulCommutative_jetGroup_zmod2_of_rel {k : ℕ}
    (hcomm : IsMulCommutative (relCongruenceKernel (Fin 1) (ZMod 2) k 1)) :
    IsMulCommutative (JetGroup (Fin 1) (ZMod 2) k) := by
  have htop : relCongruenceKernel (Fin 1) (ZMod 2) k 1 = ⊤ := by
    rw [relCongruenceKernel_def, congruenceSubgroup_one_zmod2,
      Subgroup.map_top_of_surjective _ (jetMk_surjective (Fin 1) (ZMod 2) k)]
  exact isMulCommutative_of_mulEquiv
    ((Subgroup.topEquiv.symm).trans (MulEquiv.subgroupCongr htop.symm))

/-- Exceptional `𝔽₂` abelianness: `JetGroup (Fin 1) (ZMod 2) 2` is commutative. -/
theorem isMulCommutative_jetGroup_finOne_zmod2_two :
    IsMulCommutative (JetGroup (Fin 1) (ZMod 2) 2) :=
  isMulCommutative_jetGroup_zmod2_of_rel (isMulCommutative_relCongruenceKernel (by decide))

/-- Exceptional `𝔽₂` abelianness: `JetGroup (Fin 1) (ZMod 2) 3` is commutative. -/
theorem isMulCommutative_jetGroup_finOne_zmod2_three :
    IsMulCommutative (JetGroup (Fin 1) (ZMod 2) 3) :=
  isMulCommutative_jetGroup_zmod2_of_rel
    (isMulCommutative_of_mulEquiv (relCongruenceKernelFinOneMidEquivRing (R := ZMod 2) le_rfl))

/-- Complete abelian characterization for `G_i(1, ZMod 2)`: `JetGroup (Fin 1) (ZMod 2) i` is
commutative if and only if `i ≤ 3`. -/
theorem isMulCommutative_jetGroup_finOne_zmod2_iff {i : ℕ} :
    IsMulCommutative (JetGroup (Fin 1) (ZMod 2) i) ↔ i ≤ 3 := by
  constructor
  · intro hcomm; by_contra hlt
    have hi4 : 2 * 1 + 2 ≤ i := by omega
    obtain ⟨x, y, hnc⟩ := not_commute_shear_finOne (R := ZMod 2) (j := 1) le_rfl hi4
    exact hnc (Subtype.ext (hcomm.is_comm.comm x.1 y.1))
  · intro hi; interval_cases i
    · exact ⟨⟨fun a b ↦ @Subsingleton.elim _ (subsingleton_jetGroup_zero _ _) _ _⟩⟩
    · exact isMulCommutative_jetGroup_finOne_one_ring (ZMod 2)
    · exact isMulCommutative_jetGroup_finOne_zmod2_two
    · exact isMulCommutative_jetGroup_finOne_zmod2_three

/-- Linearized multiplication identity in `G_{2k, k}`: for `1 ≤ k` and
`φ, ψ ∈ congruenceSubgroup σ R k`,
`(φ * ψ)_{\le 2k} = (ψ * φ)_{\le 2k} = X + (φ_{\le 2k} - X) + (ψ_{\le 2k} - X)`. -/
theorem truncTotalFamily_two_mul_comm_of_mem_congruenceSubgroup {σ R : Type*} [CommRing R]
    [Finite σ] {k : ℕ} (hk : 1 ≤ k) {φ ψ : CoordAuto σ R}
    (hφ : φ ∈ congruenceSubgroup σ R k) (hψ : ψ ∈ congruenceSubgroup σ R k) :
    truncTotalFamily (2 * k) ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      truncTotalFamily (2 * k) ((ψ * φ : CoordAuto σ R) : σ → MvPowerSeries σ R) ∧
    truncTotalFamily (2 * k) ((φ * ψ : CoordAuto σ R) : σ → MvPowerSeries σ R) =
      (X : σ → MvPowerSeries σ R) +
        (truncTotalFamily (2 * k) (φ : σ → MvPowerSeries σ R) - X) +
        (truncTotalFamily (2 * k) (ψ : σ → MvPowerSeries σ R) - X) := by
  have h1 := truncTotalFamily_mul_of_mem_congruenceSubgroup hk hφ hψ
  have h2 := truncTotalFamily_mul_of_mem_congruenceSubgroup hk hψ hφ
  exact ⟨by rw [h1, h2]; abel, h1⟩

/-- Counterexample in `G_{2k, k}(1, R)` over any nontrivial commutative ring `R` (`1 ≤ k`):
`(φ * ψ)_{\le 2k} ≠ (φ + ψ)_{\le 2k}`, witnessed by `φ = ψ = 1`. -/
theorem truncTotalFamily_two_mul_ne_add {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ φ ψ : CoordAuto (Fin 1) R,
      φ ∈ congruenceSubgroup (Fin 1) R k ∧ ψ ∈ congruenceSubgroup (Fin 1) R k ∧
        truncTotalFamily (2 * k) ((φ * ψ : CoordAuto (Fin 1) R) : Fin 1 → MvPowerSeries (Fin 1) R) ≠
          truncTotalFamily (2 * k)
            ((φ : Fin 1 → MvPowerSeries (Fin 1) R) + (ψ : Fin 1 → MvPowerSeries (Fin 1) R)) := by
  refine ⟨1, 1, (congruenceSubgroup (Fin 1) R k).one_mem,
    (congruenceSubgroup (Fin 1) R k).one_mem, fun heq ↦ ?_⟩
  have hc := congrArg (fun f : Fin 1 → MvPowerSeries (Fin 1) R ↦
    coeff (Finsupp.single 0 1) (f 0)) heq
  rw [mul_one, coe_one, truncTotalFamily_add, Pi.add_apply, map_add, coeff_truncTotalFamily,
    ite_eq_left (by simp; omega), coeff_index_single_self_X] at hc
  exact one_ne_zero (add_eq_left.mp hc.symm)

end NonAbelianAndClassification

/-! ### Non-vacuity witnesses over `ℚ` -/

section NonVacuityWitnesses

/-- Non-vacuity witness in `OmegaGroup ℚ 2`. -/
theorem exists_commute_ne_one_omegaGroup_rat_two :
    ∃ a b : OmegaGroup ℚ 2, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b ∧ Commute a b ∧ a * b ≠ 1 := by
  refine ⟨⟨1, 0⟩, ⟨2, 1⟩, ?_, ?_, ?_, mul_comm _ _, ?_⟩ <;>
    exact fun h ↦ by have := congrArg OmegaGroup.fst h; norm_num at this

/-- Non-vacuity witness in `relCongruenceKernel (Fin 1) ℚ 5 2`. -/
theorem exists_commute_ne_one_relCongruenceKernel_rat_five_two :
    ∃ x y : relCongruenceKernel (Fin 1) ℚ 5 2,
      x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y ∧ Commute x y := by
  have hord1 : ((3 : ℕ) : ℕ∞) ≤ (X 0 ^ 3 : MvPowerSeries (Fin 1) ℚ).order := by
    simpa using order_C_mul_X_pow (1 : ℚ) 3
  have hord2 := order_C_mul_X_pow (2 : ℚ) 3
  let φ := finOneShiftAuto (X 0 ^ 3) (le_trans (by decide) hord1)
  let ψ := finOneShiftAuto (C 2 * X 0 ^ 3) (le_trans (by decide) hord2)
  let x : relCongruenceKernel (Fin 1) ℚ 5 2 :=
    ⟨jetMk (Fin 1) ℚ 5 φ, (mem_relCongruenceKernel_iff (by decide : 2 ≤ 5) φ).mpr
      (finOneShiftAuto_mem (by decide) hord1)⟩
  let y : relCongruenceKernel (Fin 1) ℚ 5 2 :=
    ⟨jetMk (Fin 1) ℚ 5 ψ, (mem_relCongruenceKernel_iff (by decide : 2 ≤ 5) ψ).mpr
      (finOneShiftAuto_mem (by decide) hord2)⟩
  have hφ3 : coeff (Finsupp.single 0 3) (φ 0) = 1 := by
    rw [finOneShiftAuto_apply, map_add, coeff_X_finOne_single, ite_eq_right (by decide), zero_add,
      ← one_mul (X 0 ^ 3 : MvPowerSeries (Fin 1) ℚ), ← map_one C, coeff_C_mul_X_pow_finOne,
      ite_eq_left rfl]
  have hψ3 : coeff (Finsupp.single 0 3) (ψ 0) = 2 := by
    rw [finOneShiftAuto_apply, map_add, coeff_X_finOne_single, ite_eq_right (by decide), zero_add,
      coeff_C_mul_X_pow_finOne, ite_eq_left rfl]
  have h13 : coeff (Finsupp.single 0 3) ((1 : CoordAuto (Fin 1) ℚ) 0) = 0 := by
    rw [coe_one, coeff_X_finOne_single, ite_eq_right (by decide)]
  refine ⟨x, y, fun hx ↦ ?_, fun hy ↦ ?_, fun hxy ↦ ?_,
    (isMulCommutative_relCongruenceKernel_finOne_mid (K := ℚ) (k := 2)
      (by decide)).is_comm.comm x y⟩
  · exact jetMk_finOne_ne_of_coeff (d := 3) (by decide) (by rw [hφ3, h13]; norm_num)
      ((congrArg Subtype.val hx).trans (map_one (jetMk (Fin 1) ℚ 5)).symm)
  · exact jetMk_finOne_ne_of_coeff (d := 3) (by decide) (by rw [hψ3, h13]; norm_num)
      ((congrArg Subtype.val hy).trans (map_one (jetMk (Fin 1) ℚ 5)).symm)
  · exact jetMk_finOne_ne_of_coeff (d := 3) (by decide) (by rw [hφ3, hψ3]; norm_num)
      (congrArg Subtype.val hxy)

/-- Non-vacuity witness in `relCongruenceKernel (Fin 1) ℚ 4 1`. -/
theorem exists_not_commute_relCongruenceKernel_rat_four_one :
    ∃ x y : relCongruenceKernel (Fin 1) ℚ 4 1, x ≠ 1 ∧ y ≠ 1 ∧ ¬ Commute x y := by
  obtain ⟨x, y, hnc⟩ := not_commute_shear_finOne (R := ℚ) (i := 4) (j := 1) le_rfl (by decide)
  refine ⟨x, y, ?_, ?_, hnc⟩
  · rintro rfl; exact hnc (Commute.one_left y)
  · rintro rfl; exact hnc (Commute.one_right x)

end NonVacuityWitnesses

end Papers.arxiv_2206_05525

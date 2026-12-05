module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, Uttam Kumar
   Sinha, "Matrix-Valued Gabor Frames over LCA Groups for Operators", arXiv:2209.08551,
   https://arxiv.org/abs/2209.08551. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2209_08551.GaborOperators

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Torus Tight Gabor Frame Benchmark (`Example 2.3`)

Formalization of Example 2.3 of `arXiv:2209.08551`: on the torus group
$G = \mathbb{T}$ (`Circle`) with lattice $\Lambda = \{0, \frac{1}{8}, \dots, \frac{7}{8}\}$,
dual lattice $\Lambda^\perp = 8\mathbb{Z}$, and window functions
$\phi_1, \phi_2 \in L^2(\mathbb{T})$ whose Fourier transforms are $\chi_{\mathbb{Z}_8}$ and
$\frac{1}{2}\chi_{\mathbb{Z}_8}$, the Gabor systems $\{E_{8m}T_k\phi_1\}$ and
$\{E_{8m}T_k\phi_2\}$ form $8$-tight and $2$-tight frames for $L^2(\mathbb{T})$. Also provides
reusable $2\times 2$ matrix-valued torus frame sums for the counterexamples and applications in
Sections 3 and 4.

## Main declarations

- `omega8`, `torusLattice8`, `torusLattice8EquivFin8`, `isLCALattice_torusLattice8`.
- `torusDualLattice8`, `isLCALattice_torusDualLattice8`, `torusDualLattice8EquivInt`.
- `torusWindow1`, `torusWindow2`, `isTightFrame_torusWindow1_int`, `isTightFrame_torusWindow1`,
  `isTightFrame_torusWindow2_int`, `isTightFrame_torusWindow2`.
- `sum_torusWindow12_inner_sq`, `torusAntidiagWindows`, `isMatrixTightGaborFrame_torusAntidiag`.

## Source correspondence

Formalizes Example 2.3 of `arXiv:2209.08551` and supplies the underlying
$10$-tight matrix-valued torus Gabor frame used in Remarks 3.2, 3.3, 3.6 and Examples 3.11, 4.2,
4.4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal lp
open scoped Papers.arxiv_2209_08551.FrobeniusScope

namespace Papers.arxiv_2209_08551

/-! ### Section 2.3: Torus Gabor Tight-Frame Benchmark (`Example 2.3`) -/

section TorusExample

private lemma circle_coe_pow (z : Circle) (n : ℕ) : ((z ^ n : Circle) : ℂ) = (z : ℂ) ^ n :=
  Circle.coe_pow z n

private lemma circle_coe_zpow (z : Circle) (n : ℤ) : ((z ^ n : Circle) : ℂ) = (z : ℂ) ^ n :=
  Circle.coe_zpow z n

private lemma circle_coe_mul (z w : Circle) : ((z * w : Circle) : ℂ) = (z : ℂ) * (w : ℂ) :=
  Circle.coe_mul z w

private lemma circle_coe_inv (z : Circle) : ((z⁻¹ : Circle) : ℂ) = (z : ℂ)⁻¹ :=
  Circle.coe_inv z

private lemma circle_conj_coe (z : Circle) : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ :=
  (Circle.coe_inv_eq_conj z).symm.trans (Circle.coe_inv z)

/-- Primitive 8th root of unity `ω₈ = exp(2πi / 8)` on `Circle`. -/
def omega8 : Circle := Circle.exp (2 * Real.pi / 8)

theorem omega8_coe :
    (omega8 : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 8) := by
  simp only [omega8, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; ring

private theorem isPrimitiveRoot_omega8 : IsPrimitiveRoot (omega8 : ℂ) 8 := by
  rw [omega8_coe]
  exact Complex.isPrimitiveRoot_exp 8 (by norm_num)

theorem omega8_pow_eight : omega8 ^ 8 = 1 :=
  Circle.ext (by simpa [circle_coe_pow] using isPrimitiveRoot_omega8.pow_eq_one)

/-- The finite cyclic lattice `Λ = {0, 1/8, ..., 7/8}` (multiplicatively, 8th roots of unity)
inside `Circle`. -/
def torusLattice8 : Subgroup Circle where
  carrier := {z : Circle | z ^ 8 = 1}
  one_mem' := one_pow 8
  mul_mem' {a b} ha hb := by
    change (a * b) ^ 8 = 1
    rw [mul_pow, show a ^ 8 = 1 from ha, show b ^ 8 = 1 from hb, one_mul]
  inv_mem' {a} ha := by
    change a⁻¹ ^ 8 = 1
    rw [inv_pow, show a ^ 8 = 1 from ha, inv_one]

@[simp, grind =]
theorem mem_torusLattice8 {z : Circle} : z ∈ torusLattice8 ↔ z ^ 8 = 1 := Iff.rfl

theorem omega8_pow_mem_torusLattice8 (j : Fin 8) : omega8 ^ (j : ℕ) ∈ torusLattice8 := by
  rw [mem_torusLattice8, ← pow_mul, mul_comm, pow_mul, omega8_pow_eight, one_pow]

theorem torusLattice8_exists_pow (z : torusLattice8) :
    ∃ j : Fin 8, omega8 ^ (j : ℕ) = z.1 := by
  have hz8 : (z.1 : ℂ) ^ 8 = 1 := by
    simpa [circle_coe_pow] using congrArg (fun w : Circle ↦ (w : ℂ)) z.2
  obtain ⟨k, hklt, hkeq⟩ := isPrimitiveRoot_omega8.eq_pow_of_pow_eq_one hz8
  exact ⟨⟨k, hklt⟩, Circle.ext (by simpa [circle_coe_pow] using hkeq)⟩

/-- Explicit bijection `Fin 8 ≃ torusLattice8` sending `j ↦ ω₈^j`. -/
def torusLattice8EquivFin8 : Fin 8 ≃ torusLattice8 where
  toFun j := ⟨omega8 ^ (j : ℕ), omega8_pow_mem_torusLattice8 j⟩
  invFun z := (torusLattice8_exists_pow z).choose
  left_inv j := by
    have h :=
      (torusLattice8_exists_pow ⟨omega8 ^ (j : ℕ), omega8_pow_mem_torusLattice8 j⟩).choose_spec
    have hc := congrArg (fun w : Circle ↦ (w : ℂ)) h
    simp only [circle_coe_pow] at hc
    exact Fin.ext (isPrimitiveRoot_omega8.pow_inj
      (torusLattice8_exists_pow _).choose.isLt j.isLt hc)
  right_inv z := Subtype.ext (torusLattice8_exists_pow z).choose_spec

theorem torusLattice8EquivFin8_apply (j : Fin 8) :
    (torusLattice8EquivFin8 j : Circle) = omega8 ^ (j : ℕ) := rfl

instance instFintypeTorusLattice8 : Fintype torusLattice8 :=
  Fintype.ofEquiv (Fin 8) torusLattice8EquivFin8

/-- `torusLattice8` is a lattice in `Circle`. -/
theorem isLCALattice_torusLattice8 : IsLCALattice torusLattice8 :=
  ⟨inferInstance, inferInstance⟩

/-- The dual lattice `Λ^⊥` of `torusLattice8` inside `PontryaginDual Circle`. -/
def torusDualLattice8 : Subgroup (PontryaginDual Circle) :=
  torusLattice8.pontryaginAnnihilator

/-- `torusDualLattice8` is a lattice in `PontryaginDual Circle`. -/
theorem isLCALattice_torusDualLattice8 : IsLCALattice torusDualLattice8 :=
  let _ : IsLCALattice torusLattice8 := isLCALattice_torusLattice8
  IsLCALattice.pontryaginAnnihilator torusLattice8

private lemma zpowEquiv_ofAdd (m : ℤ) :
    PontryaginDual.zpowEquiv (Multiplicative.ofAdd m) = PontryaginDual.zpowHom m :=
  PontryaginDual.ext fun z ↦ by simp

theorem mem_torusDualLattice8_zpowHom_iff (m : ℤ) :
    PontryaginDual.zpowHom m ∈ torusDualLattice8 ↔ (8 : ℤ) ∣ m := by
  rw [torusDualLattice8, Subgroup.mem_pontryaginAnnihilator]
  constructor
  · intro h
    have hω : (omega8 : ℂ) ^ m = 1 := by
      have h1 := congrArg (fun w : Circle ↦ (w : ℂ))
        (h omega8 (by simpa [mem_torusLattice8] using omega8_pow_eight))
      simpa [PontryaginDual.zpowHom_apply, circle_coe_zpow] using h1
    have hsplit : m = 8 * (m / 8) + m % 8 := by omega
    have hrem : (omega8 : ℂ) ^ (m % 8) = 1 := by
      have h8 : (omega8 : ℂ) ^ (8 : ℤ) = 1 := by simpa using isPrimitiveRoot_omega8.pow_eq_one
      have hq : ((omega8 : ℂ) ^ (8 : ℤ)) ^ (m / 8) = 1 := by rw [h8, one_zpow]
      conv_lhs at hω => rw [hsplit]
      rw [zpow_add₀ (isPrimitiveRoot_omega8.ne_zero (by norm_num)), zpow_mul, hq, one_mul] at hω
      exact hω
    have hnat : (omega8 : ℂ) ^ (m % 8).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num))]; exact hrem
    have hdvd : 8 ∣ (m % 8).toNat := isPrimitiveRoot_omega8.dvd_of_pow_eq_one _ hnat
    have hlt : (m % 8).toNat < 8 := by omega
    have hzero : (m % 8).toNat = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    have hm0 : m % 8 = 0 := by omega
    rw [hsplit, hm0, add_zero]; exact dvd_mul_right 8 (m / 8)
  · rintro ⟨k, rfl⟩ z hz
    rw [PontryaginDual.zpowHom_apply]
    have hz8 : z ^ (8 : ℤ) = 1 := (zpow_natCast z 8).trans (mem_torusLattice8.mp hz)
    rw [zpow_mul z 8 k, hz8, one_zpow]

/-- Multiplicative isomorphism `torusDualLattice8 ≃* Multiplicative ℤ` identifying
`8ℤ ≃ ℤ`. -/
def torusDualLattice8EquivInt : torusDualLattice8 ≃* Multiplicative ℤ where
  toFun χ := Multiplicative.ofAdd (((PontryaginDual.zpowEquiv.symm χ.1).toAdd) / 8)
  invFun k := ⟨PontryaginDual.zpowHom (8 * k.toAdd),
    (mem_torusDualLattice8_zpowHom_iff (8 * k.toAdd)).mpr ⟨k.toAdd, rfl⟩⟩
  left_inv χ := by
    ext1
    have hmem : PontryaginDual.zpowHom ((PontryaginDual.zpowEquiv.symm χ.1).toAdd) ∈
        torusDualLattice8 := by
      rw [← zpowEquiv_ofAdd, ofAdd_toAdd, ContinuousMulEquiv.apply_symm_apply]; exact χ.2
    obtain ⟨k, hk⟩ := (mem_torusDualLattice8_zpowHom_iff _).mp hmem
    change PontryaginDual.zpowHom (8 * ((PontryaginDual.zpowEquiv.symm χ.1).toAdd / 8)) = χ.1
    rw [show 8 * ((PontryaginDual.zpowEquiv.symm χ.1).toAdd / 8) =
        (PontryaginDual.zpowEquiv.symm χ.1).toAdd by omega,
      ← zpowEquiv_ofAdd, ofAdd_toAdd, ContinuousMulEquiv.apply_symm_apply]
  right_inv k := by
    apply Multiplicative.toAdd.injective
    change (PontryaginDual.zpowEquiv.symm (PontryaginDual.zpowHom (8 * k.toAdd))).toAdd / 8 =
      k.toAdd
    rw [← zpowEquiv_ofAdd, ContinuousMulEquiv.symm_apply_apply, toAdd_ofAdd]; omega
  map_mul' χ₁ χ₂ := by
    apply Multiplicative.toAdd.injective
    have h1 : PontryaginDual.zpowHom ((PontryaginDual.zpowEquiv.symm χ₁.1).toAdd) ∈
        torusDualLattice8 := by
      rw [← zpowEquiv_ofAdd, ofAdd_toAdd, ContinuousMulEquiv.apply_symm_apply]; exact χ₁.2
    have h2 : PontryaginDual.zpowHom ((PontryaginDual.zpowEquiv.symm χ₂.1).toAdd) ∈
        torusDualLattice8 := by
      rw [← zpowEquiv_ofAdd, ofAdd_toAdd, ContinuousMulEquiv.apply_symm_apply]; exact χ₂.2
    obtain ⟨k₁, hk₁⟩ := (mem_torusDualLattice8_zpowHom_iff _).mp h1
    obtain ⟨k₂, hk₂⟩ := (mem_torusDualLattice8_zpowHom_iff _).mp h2
    change (PontryaginDual.zpowEquiv.symm (χ₁.1 * χ₂.1)).toAdd / 8 =
      (PontryaginDual.zpowEquiv.symm χ₁.1).toAdd / 8 +
        (PontryaginDual.zpowEquiv.symm χ₂.1).toAdd / 8
    rw [map_mul, toAdd_mul, hk₁, hk₂]; omega

theorem torusDualLattice8EquivInt_symm_apply (k : ℤ) :
    (torusDualLattice8EquivInt.symm (Multiplicative.ofAdd k) : PontryaginDual Circle) =
      PontryaginDual.zpowHom (8 * k) := rfl

section TorusFrames

/-- First torus Gabor window `φ₁ ∈ L²(Circle)` with `φ₁^ = χ_{0,...,7}`. -/
def torusWindow1 : Lp ℂ 2 (TauCeti.haarProb Circle) :=
  ∑ r ∈ Finset.range 8, PontryaginDual.toLp (PontryaginDual.zpowHom (r : ℤ))

theorem torusWindow1_def :
    torusWindow1 = ∑ r ∈ Finset.range 8, PontryaginDual.toLp (PontryaginDual.zpowHom (r : ℤ)) :=
  rfl

/-- Second torus Gabor window `φ₂ = (1/2) φ₁ ∈ L²(Circle)` with `φ₂^ = (1/2) χ_{0,...,7}`. -/
def torusWindow2 : Lp ℂ 2 (TauCeti.haarProb Circle) :=
  (1 / 2 : ℂ) • torusWindow1

theorem torusWindow2_def : torusWindow2 = (1 / 2 : ℂ) • torusWindow1 := rfl

private lemma lcaTranslate_zpowHom (k : Circle) (r : ℤ) :
    lcaTranslate (TauCeti.haarProb Circle) k (PontryaginDual.toLp (PontryaginDual.zpowHom r)) =
      ((k : ℂ) ^ (-r : ℤ)) • PontryaginDual.toLp (PontryaginDual.zpowHom r) := by
  ext1
  filter_upwards [coeFn_lcaTranslate (TauCeti.haarProb Circle) k
      (PontryaginDual.toLp (PontryaginDual.zpowHom r)),
    (measurePreserving_mul_right (TauCeti.haarProb Circle) k⁻¹).quasiMeasurePreserving.ae_eq_comp
      (PontryaginDual.coeFn_toLp (PontryaginDual.zpowHom r)),
    Lp.coeFn_smul ((k : ℂ) ^ (-r : ℤ)) (PontryaginDual.toLp (PontryaginDual.zpowHom r)),
    PontryaginDual.coeFn_toLp (PontryaginDual.zpowHom r)] with x hx1 hx2 hx3 hx4
  rw [hx1]
  have hx2' : (PontryaginDual.toLp (PontryaginDual.zpowHom r)) (x * k⁻¹) =
      ((PontryaginDual.zpowHom r (x * k⁻¹) : Circle) : ℂ) := hx2
  rw [hx2', hx3, Pi.smul_apply, hx4]
  simp only [PontryaginDual.zpowHom_apply, circle_coe_zpow, smul_eq_mul, circle_coe_mul,
    circle_coe_inv]
  rw [mul_zpow, inv_zpow, zpow_neg, mul_comm ((x : ℂ) ^ r)]

private lemma lcaModulate_zpowHom (m r : ℤ) :
    lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom m)
      (PontryaginDual.toLp (PontryaginDual.zpowHom r)) =
      PontryaginDual.toLp (PontryaginDual.zpowHom (r + m)) := by
  ext1
  filter_upwards [coeFn_lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom m)
    (PontryaginDual.toLp (PontryaginDual.zpowHom r)),
    PontryaginDual.coeFn_toLp (PontryaginDual.zpowHom r),
    PontryaginDual.coeFn_toLp (PontryaginDual.zpowHom (r + m))] with x h1 h2 h3
  rw [h1, smul_eq_mul, h2, h3]
  simp only [PontryaginDual.zpowHom_apply, circle_coe_zpow]
  rw [← zpow_add₀ (Circle.coe_ne_zero x), add_comm m r]

private lemma sum_omega8_pow_diff (r s : ℕ) (hr : r < 8) (hs : s < 8) :
    (∑ j : Fin 8, (omega8 : ℂ) ^ (((s : ℤ) - (r : ℤ)) * (j : ℕ))) =
      if r = s then 8 else 0 := by
  split_ifs with hrs
  · subst hrs; simp
  · set ζ : ℂ := (omega8 : ℂ) ^ ((s : ℤ) - (r : ℤ))
    have hζ_pow : ζ ^ 8 = 1 := by
      dsimp [ζ]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        isPrimitiveRoot_omega8.pow_eq_one, one_zpow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hpos : 0 < (s - r : ℤ).natAbs := by omega
      have hlt : (s - r : ℤ).natAbs < 8 := by omega
      have hpow : (omega8 : ℂ) ^ (s - r : ℤ).natAbs = 1 := by
        rcases le_total r s with hrs' | hsr'
        · rw [show (s - r : ℤ).natAbs = s - r by omega, ← zpow_natCast,
            show ((s - r : ℕ) : ℤ) = (s : ℤ) - (r : ℤ) by omega]; exact h1
        · rw [show (s - r : ℤ).natAbs = r - s by omega, ← zpow_natCast,
            show ((r - s : ℕ) : ℤ) = -((s : ℤ) - (r : ℤ)) by omega, zpow_neg]
          change ζ⁻¹ = 1; rw [h1, inv_one]
      exact absurd (Nat.le_of_dvd hpos (isPrimitiveRoot_omega8.dvd_of_pow_eq_one _ hpow)) (by omega)
    have hgeom : (ζ - 1) * ∑ j ∈ Finset.range 8, ζ ^ j = ζ ^ 8 - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hζ_pow, sub_self] at hgeom
    have h0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) 8] at h0
    convert h0 using 2 with j _
    dsimp [ζ]; rw [← zpow_natCast, ← zpow_mul]

private lemma sum_torusLattice8_inner_sq (f : Lp ℂ 2 (TauCeti.haarProb Circle)) (m : ℤ) :
    (∑ k : torusLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom (8 * m))
          (lcaTranslate (TauCeti.haarProb Circle) k.1 torusWindow1), f⟫_ℂ‖ ^ 2) =
      8 * ∑ r : Fin 8,
        ‖⟪PontryaginDual.toLp (PontryaginDual.zpowHom ((r : ℤ) + 8 * m)), f⟫_ℂ‖ ^ 2 := by
  let c : ℤ → ℂ := fun q ↦ ⟪PontryaginDual.toLp (PontryaginDual.zpowHom q), f⟫_ℂ
  have hatom : ∀ k : torusLattice8,
      ⟪lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom (8 * m))
          (lcaTranslate (TauCeti.haarProb Circle) k.1 torusWindow1), f⟫_ℂ =
        ∑ r : Fin 8, (k.1 : ℂ) ^ (r : ℕ) * c ((r : ℤ) + 8 * m) := fun k ↦ by
    dsimp only [torusWindow1]
    simp only [map_sum, lcaTranslate_zpowHom, map_smul, lcaModulate_zpowHom,
      sum_inner, inner_smul_left]
    rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
      starRingEnd ℂ ((k.1 : ℂ) ^ (-(r : ℤ))) * c ((r : ℤ) + 8 * m)) 8]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconj : starRingEnd ℂ ((k.1 : ℂ) ^ (-(r : ℤ))) = (k.1 : ℂ) ^ (r : ℕ) := by
      rw [zpow_neg, map_inv₀, map_zpow₀, circle_conj_coe, inv_zpow, inv_inv, zpow_natCast]
    rw [hconj]
  simp_rw [hatom]
  have heq : (∑ k : torusLattice8,
      ‖∑ r : Fin 8, (k.1 : ℂ) ^ (r : ℕ) * c ((r : ℤ) + 8 * m)‖ ^ 2) =
      ∑ j : Fin 8,
        ‖∑ r : Fin 8, ((omega8 : ℂ) ^ (r : ℕ)) ^ (j : ℕ) * c ((r : ℤ) + 8 * m)‖ ^ 2 := by
    rw [← Fintype.sum_equiv torusLattice8EquivFin8.symm _
      (fun j ↦ ‖∑ r : Fin 8, ((omega8 : ℂ) ^ (r : ℕ)) ^ (j : ℕ) * c ((r : ℤ) + 8 * m)‖ ^ 2)]
    intro k
    have hk : ((torusLattice8EquivFin8 (torusLattice8EquivFin8.symm k) : Circle) : ℂ) =
        (k.1 : ℂ) :=
      congrArg (fun w : Circle ↦ (w : ℂ))
        (congrArg Subtype.val (torusLattice8EquivFin8.apply_symm_apply k))
    change ‖∑ r : Fin 8, (k.1 : ℂ) ^ (r : ℕ) * c ((r : ℤ) + 8 * m)‖ ^ 2 =
      ‖∑ r : Fin 8, ((omega8 : ℂ) ^ (r : ℕ)) ^ (torusLattice8EquivFin8.symm k : ℕ) *
        c ((r : ℤ) + 8 * m)‖ ^ 2
    congr 2
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [← hk, torusLattice8EquivFin8_apply, circle_coe_pow, ← pow_mul, mul_comm, pow_mul]
  rw [heq]
  have hcomplex : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj z, mul_comm]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, hcomplex, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ r s : Fin 8,
      (∑ j : Fin 8,
        starRingEnd ℂ (((omega8 : ℂ) ^ (r : ℕ)) ^ (j : ℕ)) *
          starRingEnd ℂ (c ((r : ℤ) + 8 * m)) *
          (((omega8 : ℂ) ^ (s : ℕ)) ^ (j : ℕ) * c ((s : ℤ) + 8 * m))) =
        starRingEnd ℂ (c ((r : ℤ) + 8 * m)) * c ((s : ℤ) + 8 * m) *
          (if (r : ℕ) = (s : ℕ) then (8 : ℂ) else 0) := fun r s ↦ by
    have heq_j : ∀ j : Fin 8,
        starRingEnd ℂ (((omega8 : ℂ) ^ (r : ℕ)) ^ (j : ℕ)) *
          starRingEnd ℂ (c ((r : ℤ) + 8 * m)) *
          (((omega8 : ℂ) ^ (s : ℕ)) ^ (j : ℕ) * c ((s : ℤ) + 8 * m)) =
          starRingEnd ℂ (c ((r : ℤ) + 8 * m)) * c ((s : ℤ) + 8 * m) *
            (omega8 : ℂ) ^ (((s : ℤ) - (r : ℤ)) * (j : ℕ)) := fun j ↦ by
      have hconj : starRingEnd ℂ (((omega8 : ℂ) ^ (r : ℕ)) ^ (j : ℕ)) =
          (omega8 : ℂ) ^ (-((r : ℤ) * (j : ℕ))) := by
        rw [← pow_mul, map_pow, circle_conj_coe, inv_pow, ← zpow_natCast, ← zpow_neg]
        push_cast; rfl
      have hpos : ((omega8 : ℂ) ^ (s : ℕ)) ^ (j : ℕ) =
          (omega8 : ℂ) ^ ((s : ℤ) * (j : ℕ)) := by
        rw [← pow_mul, ← zpow_natCast]; push_cast; rfl
      rw [hconj, hpos, show ((s : ℤ) - (r : ℤ)) * (j : ℕ) =
          (s : ℤ) * (j : ℕ) + (-((r : ℤ) * (j : ℕ))) by ring,
        zpow_add₀ (isPrimitiveRoot_omega8.ne_zero (by norm_num))]
      ring
    simp_rw [heq_j, ← Finset.mul_sum]
    have hdiff : (∑ j : Fin 8, (omega8 : ℂ) ^ (((s : ℤ) - (r : ℤ)) * (j : ℕ))) =
        if (r : ℕ) = (s : ℕ) then (8 : ℂ) else 0 :=
      sum_omega8_pow_diff r.1 s.1 r.2 s.2
    rw [hdiff]
  calc ∑ s : Fin 8, ∑ j : Fin 8, ∑ r : Fin 8,
        starRingEnd ℂ (((omega8 : ℂ) ^ (r : ℕ)) ^ (j : ℕ)) *
          starRingEnd ℂ (c ((r : ℤ) + 8 * m)) *
          (((omega8 : ℂ) ^ (s : ℕ)) ^ (j : ℕ) * c ((s : ℤ) + 8 * m))
      = ∑ r : Fin 8, ∑ s : Fin 8, ∑ j : Fin 8,
          starRingEnd ℂ (((omega8 : ℂ) ^ (r : ℕ)) ^ (j : ℕ)) *
            starRingEnd ℂ (c ((r : ℤ) + 8 * m)) *
            (((omega8 : ℂ) ^ (s : ℕ)) ^ (j : ℕ) * c ((s : ℤ) + 8 * m)) :=
        (Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ r : Fin 8, ∑ s : Fin 8,
          starRingEnd ℂ (c ((r : ℤ) + 8 * m)) * c ((s : ℤ) + 8 * m) *
            (if (r : ℕ) = (s : ℕ) then (8 : ℂ) else 0) :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ hterm r s
    _ = ∑ r : Fin 8, (8 : ℂ) * (starRingEnd ℂ (c ((r : ℤ) + 8 * m)) * c ((r : ℤ) + 8 * m)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_eq_single r (fun s _ hs ↦ by
          have : (r : ℕ) ≠ (s : ℕ) := fun h ↦ hs (Fin.ext h).symm
          simp [this]) (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
        simp [mul_comm]

private def intMod8Equiv : ℤ × Fin 8 ≃ ℤ where
  toFun p := (p.2 : ℤ) + 8 * p.1
  invFun q := (q / 8, ⟨(q % 8).toNat, by omega⟩)
  left_inv p := by ext <;> dsimp only <;> omega
  right_inv q := by
    dsimp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg q (by norm_num))]
    omega

/-- The torus Gabor system generated by `torusWindow1` over `torusLattice8 × ℤ` is an
`8`-tight Gabor frame for `L²(Circle)`. -/
theorem isTightFrame_torusWindow1_int :
    InnerProductSpace.IsTightFrame ℂ
      (fun p : torusLattice8 × ℤ ↦
        lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom (8 * p.2))
          (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow1)) 8 := by
  rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨by norm_num, le_rfl, fun f ↦ ?_⟩
  have hparseval : HasSum (fun q : ℤ ↦
      ‖⟪PontryaginDual.toLp (PontryaginDual.zpowHom q), f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
    have hb := (PontryaginDual.hilbertBasis (G := Circle)).isParsevalFrame
    rw [InnerProductSpace.isParsevalFrame_iff,
      InnerProductSpace.isHilbertFrame_iff] at hb
    have hsum : HasSum (fun χ : PontryaginDual Circle ↦
        ‖⟪PontryaginDual.toLp χ, f⟫_ℂ‖ ^ 2)
        (∑' χ : PontryaginDual Circle, ‖⟪PontryaginDual.toLp χ, f⟫_ℂ‖ ^ 2) := by
      simpa only [PontryaginDual.coe_hilbertBasis] using (hb.2.2 f).1.hasSum
    have hval : (∑' χ : PontryaginDual Circle, ‖⟪PontryaginDual.toLp χ, f⟫_ℂ‖ ^ 2) = ‖f‖ ^ 2 := by
      have hl := (hb.2.2 f).2.1; have hu := (hb.2.2 f).2.2
      simp only [one_mul, PontryaginDual.coe_hilbertBasis] at hl hu
      exact le_antisymm hu hl
    rw [hval] at hsum
    have hcomp := ((Multiplicative.ofAdd.trans PontryaginDual.zpowEquiv.toEquiv).hasSum_iff
      (f := fun χ : PontryaginDual Circle ↦ ‖⟪PontryaginDual.toLp χ, f⟫_ℂ‖ ^ 2)).mpr hsum
    refine hcomp.congr_fun fun q ↦ ?_
    change ‖⟪PontryaginDual.toLp (PontryaginDual.zpowHom q), f⟫_ℂ‖ ^ 2 =
      ‖⟪PontryaginDual.toLp (PontryaginDual.zpowEquiv (Multiplicative.ofAdd q)), f⟫_ℂ‖ ^ 2
    rw [zpowEquiv_ofAdd]
  have hdiv := intMod8Equiv.hasSum_iff.mpr (hparseval.mul_left 8)
  let s : torusLattice8 × ℤ → ℝ := fun p ↦
    ‖⟪lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom (8 * p.2))
        (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow1), f⟫_ℂ‖ ^ 2
  let g : ℤ × Fin 8 → ℝ := fun p ↦
    8 * ‖⟪PontryaginDual.toLp (PontryaginDual.zpowHom ((p.2 : ℤ) + 8 * p.1)), f⟫_ℂ‖ ^ 2
  have hg_sum : Summable g := hdiv.summable
  have hg_slice : Summable (fun m : ℤ ↦ ∑ r : Fin 8, g (m, r)) :=
    summable_sum fun r _ ↦ hg_sum.comp_injective fun m₁ m₂ h ↦ by simpa using h
  have htsum_g : (∑' m : ℤ, ∑ r : Fin 8, g (m, r)) = 8 * ‖f‖ ^ 2 := by
    have htsum_r : (fun m : ℤ ↦ ∑ r : Fin 8, g (m, r)) = fun m : ℤ ↦ ∑' r : Fin 8, g (m, r) :=
      funext fun m ↦ (tsum_fintype _).symm
    rw [htsum_r, ← hg_sum.tsum_prod' (fun m ↦ (hasSum_fintype _).summable)]
    exact hdiv.tsum_eq
  have hs_slice_eq : (fun m : ℤ ↦ ∑ k : torusLattice8, s (k, m)) =
      fun m : ℤ ↦ ∑ r : Fin 8, g (m, r) :=
    funext fun m ↦ (sum_torusLattice8_inner_sq f m).trans (Finset.mul_sum _ _ _)
  have hs_slice : Summable (fun m : ℤ ↦ ∑ k : torusLattice8, s (k, m)) := by
    rw [hs_slice_eq]; exact hg_slice
  have hs_summable : Summable s := by
    classical
    refine summable_of_sum_le (c := ∑' m : ℤ, ∑ k : torusLattice8, s (k, m))
      (fun _ ↦ sq_nonneg _) fun S ↦ ?_
    have hsub : S ⊆ (Finset.univ : Finset torusLattice8) ×ˢ (S.image Prod.snd) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    calc ∑ p ∈ S, s p
        ≤ ∑ p ∈ (Finset.univ : Finset torusLattice8) ×ˢ (S.image Prod.snd), s p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = ∑ m ∈ S.image Prod.snd, ∑ k : torusLattice8, s (k, m) := Finset.sum_product_right _ _ _
      _ ≤ ∑' m : ℤ, ∑ k : torusLattice8, s (k, m) :=
          hs_slice.sum_le_tsum _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_tsum : (∑' p : torusLattice8 × ℤ, s p) = 8 * ‖f‖ ^ 2 := by
    have hcomm : (∑' p : torusLattice8 × ℤ, s p) = ∑' p : ℤ × torusLattice8, s (p.2, p.1) :=
      ((Equiv.prodComm ℤ torusLattice8).tsum_eq (fun p : torusLattice8 × ℤ ↦ s p)).symm
    have hs_comm : Summable (fun p : ℤ × torusLattice8 ↦ s (p.2, p.1)) :=
      (Equiv.prodComm ℤ torusLattice8).summable_iff.mpr hs_summable
    have hfin : (fun m : ℤ ↦ ∑' k : torusLattice8, s (k, m)) =
        fun m : ℤ ↦ ∑ k : torusLattice8, s (k, m) :=
      funext fun m ↦ tsum_fintype _
    rw [hcomm, hs_comm.tsum_prod' (fun m ↦ (hasSum_fintype _).summable), hfin, hs_slice_eq]
    exact htsum_g
  exact ⟨hs_summable, hs_tsum.ge, hs_tsum.le⟩

/-- The torus Gabor system generated by `torusWindow1` over `torusLattice8 × torusDualLattice8`
is an `8`-tight Gabor frame for `L²(Circle)`. -/
theorem isTightFrame_torusWindow1 :
    InnerProductSpace.IsTightFrame ℂ
      (fun p : torusLattice8 × torusDualLattice8 ↦
        lcaModulate (TauCeti.haarProb Circle) p.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow1)) 8 := by
  let e : torusLattice8 × ℤ ≃ torusLattice8 × torusDualLattice8 :=
    Equiv.prodCongr (Equiv.refl torusLattice8)
      (Multiplicative.ofAdd.trans torusDualLattice8EquivInt.symm.toEquiv)
  rw [InnerProductSpace.isTightFrame_iff] at *
  refine (InnerProductSpace.isHilbertFrame_comp_equiv_iff (𝕜 := ℂ) e).mp ?_
  simpa [Function.comp_def, e, torusDualLattice8EquivInt_symm_apply] using
    isTightFrame_torusWindow1_int

/-- The torus Gabor system generated by `torusWindow2` over `torusLattice8 × ℤ` is a
`2`-tight Gabor frame for `L²(Circle)`. -/
theorem isTightFrame_torusWindow2_int :
    InnerProductSpace.IsTightFrame ℂ
      (fun p : torusLattice8 × ℤ ↦
        lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom (8 * p.2))
          (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow2)) 2 := by
  rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨by norm_num, le_rfl, fun f ↦ ?_⟩
  have h1 := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp isTightFrame_torusWindow1_int)).2.2 f
  have hterm : ∀ p : torusLattice8 × ℤ,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom (8 * p.2))
          (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow2), f⟫_ℂ‖ ^ 2 =
        (1 / 4 : ℝ) *
          ‖⟪lcaModulate (TauCeti.haarProb Circle) (PontryaginDual.zpowHom (8 * p.2))
              (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow1), f⟫_ℂ‖ ^ 2 := fun p ↦ by
    rw [torusWindow2, map_smul, map_smul, inner_smul_left, norm_mul, mul_pow]
    have hnorm : ‖starRingEnd ℂ (1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by
      simp only [RCLike.norm_conj, one_div, norm_inv, RCLike.norm_ofNat]; norm_num
    rw [hnorm]
  simp_rw [hterm]
  refine ⟨h1.1.mul_left (1 / 4), ?_, ?_⟩ <;> rw [tsum_mul_left] <;> linarith [h1.2.1, h1.2.2]

/-- The torus Gabor system generated by `torusWindow2` over `torusLattice8 × torusDualLattice8`
is a `2`-tight Gabor frame for `L²(Circle)`. -/
theorem isTightFrame_torusWindow2 :
    InnerProductSpace.IsTightFrame ℂ
      (fun p : torusLattice8 × torusDualLattice8 ↦
        lcaModulate (TauCeti.haarProb Circle) p.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow2)) 2 := by
  let e : torusLattice8 × ℤ ≃ torusLattice8 × torusDualLattice8 :=
    Equiv.prodCongr (Equiv.refl torusLattice8)
      (Multiplicative.ofAdd.trans torusDualLattice8EquivInt.symm.toEquiv)
  rw [InnerProductSpace.isTightFrame_iff] at *
  refine (InnerProductSpace.isHilbertFrame_comp_equiv_iff (𝕜 := ℂ) e).mp ?_
  simpa [Function.comp_def, e, torusDualLattice8EquivInt_symm_apply] using
    isTightFrame_torusWindow2_int

/-- Pair `(φ₁, φ₂)` of torus Gabor windows indexed by `Fin 2`. -/
def torusWindowPair : Fin 2 → Lp ℂ 2 (TauCeti.haarProb Circle) :=
  ![torusWindow1, torusWindow2]

theorem torusWindowPair_def : torusWindowPair = ![torusWindow1, torusWindow2] := rfl

@[simp]
theorem torusWindowPair_zero : torusWindowPair 0 = torusWindow1 := rfl

@[simp]
theorem torusWindowPair_one : torusWindowPair 1 = torusWindow2 := rfl

/-- Combined scalar frame sum for `{E_{8m} T_k φ_l}_{l ∈ {1,2}, k ∈ Λ, m ∈ 8ℤ}`: equals
`10 * ‖f‖^2`. -/
theorem sum_torusWindow12_inner_sq (f : Lp ℂ 2 (TauCeti.haarProb Circle)) :
    Summable (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)), f⟫_ℂ‖ ^ 2) ∧
    (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)), f⟫_ℂ‖ ^ 2) =
      10 * ‖f‖ ^ 2 := by
  have h1 := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp isTightFrame_torusWindow1)).2.2 f
  have h2 := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp isTightFrame_torusWindow2)).2.2 f
  have hslice : ∀ l : Fin 2,
      Summable (fun q : torusLattice8 × torusDualLattice8 ↦
        ‖⟪lcaModulate (TauCeti.haarProb Circle) q.2.1
            (lcaTranslate (TauCeti.haarProb Circle) q.1.1 (torusWindowPair l)), f⟫_ℂ‖ ^ 2) := by
    intro l; fin_cases l
    · exact h1.1
    · exact h2.1
  have hsum : Summable (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)), f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨hslice, (hasSum_fintype _).summable⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' hslice, tsum_fintype, Fin.sum_univ_two]
  have hs0 : (∑' q : torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) q.2.1
          (lcaTranslate (TauCeti.haarProb Circle) q.1.1 (torusWindowPair 0)), f⟫_ℂ‖ ^ 2) =
      8 * ‖f‖ ^ 2 := le_antisymm h1.2.2 h1.2.1
  have hs1 : (∑' q : torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) q.2.1
          (lcaTranslate (TauCeti.haarProb Circle) q.1.1 (torusWindowPair 1)), f⟫_ℂ‖ ^ 2) =
      2 * ‖f‖ ^ 2 := le_antisymm h2.2.2 h2.2.1
  rw [hs0, hs1]; ring

/-- Antidiagonal `2 × 2` matrix windows `Φ₁ = [[0, φ₁], [φ₂, 0]]` and
`Φ₂ = [[0, φ₂], [φ₁, 0]]` on `Circle`. -/
def torusAntidiagWindows : Fin 2 → Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
  ![ofEntryLp !![0, torusWindow1; torusWindow2, 0],
    ofEntryLp !![0, torusWindow2; torusWindow1, 0]]

theorem torusAntidiagWindows_def :
    torusAntidiagWindows =
      ![ofEntryLp !![0, torusWindow1; torusWindow2, 0],
        ofEntryLp !![0, torusWindow2; torusWindow1, 0]] := rfl

@[simp]
theorem torusAntidiagWindows_zero :
    torusAntidiagWindows 0 = ofEntryLp !![0, torusWindow1; torusWindow2, 0] := rfl

@[simp]
theorem torusAntidiagWindows_one :
    torusAntidiagWindows 1 = ofEntryLp !![0, torusWindow2; torusWindow1, 0] := rfl

private lemma torusAntidiag_atom_norm_sq
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle))
    (p : Fin 2 × torusLattice8 × torusDualLattice8) :
    ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        torusAntidiagWindows p) f‖ ^ 2 =
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
        entryLp f 0 1⟫_ℂ‖ ^ 2 +
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
        entryLp f 1 1⟫_ℂ‖ ^ 2 +
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 0 0⟫_ℂ‖ ^ 2 +
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 1 0⟫_ℂ‖ ^ 2 := by
  rcases p with ⟨l, k, m⟩
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, matrixGaborAtom_apply, torusAntidiagWindows,
    ContinuousMulEquiv.refl_apply, matrixInner_apply, entryLp_lcaModulate,
    entryLp_lcaTranslate, Complex.normSq_eq_norm_sq]
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, sub_self, sub_zero, torusWindowPair,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      entryLp_ofEntryLp, Matrix.of_apply,
      map_zero, inner_zero_right, zero_add, add_zero, add_assoc, norm_inner_symm]

/-- The antidiagonal torus Gabor system `{E_{8m} T_k Φ_l}_{l ∈ {1,2}, k ∈ Λ, m ∈ 8ℤ}` is a
`10`-tight matrix-valued Gabor frame for `L²(Circle, ℂ^{2×2})`. -/
theorem isMatrixTightGaborFrame_torusAntidiag :
    IsMatrixTightFrame (TauCeti.haarProb Circle)
      (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        torusAntidiagWindows) 10 := by
  rw [isMatrixTightFrame_iff, isMatrixFrame_iff]
  refine ⟨by norm_num, le_rfl, fun f ↦ ?_⟩
  have h01 := sum_torusWindow12_inner_sq (entryLp f 0 1)
  have h11 := sum_torusWindow12_inner_sq (entryLp f 1 1)
  have h00 := sum_torusWindow12_inner_sq (entryLp f 0 0)
  have h10 := sum_torusWindow12_inner_sq (entryLp f 1 0)
  simp_rw [torusAntidiag_atom_norm_sq f]
  let e : (Fin 2 × torusLattice8 × torusDualLattice8) ≃
      (Fin 2 × torusLattice8 × torusDualLattice8) :=
    Equiv.prodCongr ⟨fun i ↦ 1 - i, fun i ↦ 1 - i, fun i ↦ by fin_cases i <;> rfl,
      fun i ↦ by fin_cases i <;> rfl⟩ (Equiv.refl _)
  have hswap00 : Summable (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 0 0⟫_ℂ‖ ^ 2) :=
    e.summable_iff.mpr h00.1
  have hswap10 : Summable (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 1 0⟫_ℂ‖ ^ 2) :=
    e.summable_iff.mpr h10.1
  have htsum_swap00 : (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 0 0⟫_ℂ‖ ^ 2) = 10 * ‖entryLp f 0 0‖ ^ 2 :=
    (e.tsum_eq (fun p ↦ ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
      (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
      entryLp f 0 0⟫_ℂ‖ ^ 2)).trans h00.2
  have htsum_swap10 : (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 1 0⟫_ℂ‖ ^ 2) = 10 * ‖entryLp f 1 0‖ ^ 2 :=
    (e.tsum_eq (fun p ↦ ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
      (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
      entryLp f 1 0⟫_ℂ‖ ^ 2)).trans h10.2
  have hsum_all := ((h01.1.add h11.1).add hswap00).add hswap10
  have heq_all : (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
      (‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
        entryLp f 0 1⟫_ℂ‖ ^ 2 +
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair p.1)),
        entryLp f 1 1⟫_ℂ‖ ^ 2 +
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 0 0⟫_ℂ‖ ^ 2 +
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 (torusWindowPair (1 - p.1))),
        entryLp f 1 0⟫_ℂ‖ ^ 2)) = 10 * ‖f‖ ^ 2 := by
    rw [((h01.1.add h11.1).add hswap00).tsum_add hswap10,
      (h01.1.add h11.1).tsum_add hswap00, h01.1.tsum_add h11.1,
      h01.2, h11.2, htsum_swap00, htsum_swap10, norm_sq_eq_sum_norm_sq_entryLp f]
    simp only [Fin.sum_univ_two]; ring
  exact ⟨hsum_all, heq_all.ge, heq_all.le⟩

end TorusFrames

end TorusExample

end Papers.arxiv_2209_08551

end

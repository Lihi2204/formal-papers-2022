module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.PSeries

/-!
# Translation-Invariant Sequence Banach Algebras and Sobolev Toeplitz Matrices

Foundational definitions, algebraic identities, norm bounds, series completeness, and smoothing
estimates for translation-invariant sequence Banach algebras, `(τ, γ)`-distal sequences, and
Sobolev-weighted Toeplitz matrices over `ℤ^d` (`Fin d → ℤ`).

## Main declarations

- **Lattice norm and Japanese bracket (`japaneseBracket`)**:
  `Papers.arxiv_2201_07405.one_le_norm_of_ne_zero`, `Papers.arxiv_2201_07405.japaneseBracket`,
  `Papers.arxiv_2201_07405.finite_norm_le`,
  `Papers.arxiv_2201_07405.summable_japaneseBracket_rpow_neg`,
  `Papers.arxiv_2201_07405.summable_japaneseBracket_rpow_neg_two_mul`,
  `Papers.arxiv_2201_07405.summable_inv_japaneseBracket_rpow_two_mul`.
- **Translation-invariant sequence Banach algebras (`TransInvSeqBanachAlgebra`)**:
  `Papers.arxiv_2201_07405.TransInvSeqBanachAlgebra`, `Papers.arxiv_2201_07405.norm_toSeq_le`,
  `Papers.arxiv_2201_07405.bddAbove_range_norm_toSeq`,
  `Papers.arxiv_2201_07405.ciSup_norm_toSeq_le`,
  `Papers.arxiv_2201_07405.instTransInvSeqBanachAlgebraBoundedContinuousFunction`,
  `Papers.arxiv_2201_07405.exists_transInvSeqBanachAlgebra_shift_isometry_witness`,
  `Papers.arxiv_2201_07405.exists_non_isometric_weighted_shift_fin1`.
- **Distal sequences (`IsDistalSeq`)**:
  `Papers.arxiv_2201_07405.IsDistalSeq`, `Papers.arxiv_2201_07405.IsDistalSeq.sub_ne_zero`,
  `Papers.arxiv_2201_07405.IsDistalSeq.injective`,
  `Papers.arxiv_2201_07405.IsDistalSeq.invElem`,
  `Papers.arxiv_2201_07405.IsDistalSeq.norm_invElem_le_japaneseBracket`,
  `Papers.arxiv_2201_07405.isDistalSeq_linear_fin1`,
  `Papers.arxiv_2201_07405.not_isDistalSeq_zero_fin1`.
- **Sobolev Toeplitz matrices, series completeness, and matrix operations**:
  `Papers.arxiv_2201_07405.diagSeq`, `Papers.arxiv_2201_07405.MemToeplitz`,
  `Papers.arxiv_2201_07405.diagElem`,
  `Papers.arxiv_2201_07405.MemSobolev`, `Papers.arxiv_2201_07405.sobolevNorm`,
  `Papers.arxiv_2201_07405.sobolevNorm_add_le`, `Papers.arxiv_2201_07405.sobolevNorm_mono`,
  `Papers.arxiv_2201_07405.norm_diagElem_le_sobolevNorm`,
  `Papers.arxiv_2201_07405.norm_entry_le_sobolevNorm`,
  `Papers.arxiv_2201_07405.matrixSeries`, `Papers.arxiv_2201_07405.memSobolev_matrixSeries`,
  `Papers.arxiv_2201_07405.sobolevNorm_matrixSeries_le`,
  `Papers.arxiv_2201_07405.sobolevNorm_matrixSeries_sub_sum_range_le`,
  `Papers.arxiv_2201_07405.MemSobolevInf`, `Papers.arxiv_2201_07405.idMatrix`,
  `Papers.arxiv_2201_07405.diagMatrix`,
  `Papers.arxiv_2201_07405.diagOfElem`, `Papers.arxiv_2201_07405.mainDiag`,
  `Papers.arxiv_2201_07405.MemDiagInf`,
  `Papers.arxiv_2201_07405.transposeMatrix`, `mulMatrix`, `Papers.arxiv_2201_07405.commMatrix`,
  `Papers.arxiv_2201_07405.IsRealMatrix`, `Papers.arxiv_2201_07405.IsSymmMatrix`.
- **Smoothing operator (`smoothOp`)**:
  `smoothOp`, `Papers.arxiv_2201_07405.memSobolevInf_smoothOp`,
  `Papers.arxiv_2201_07405.sobolevNorm_smoothOp_le_max`,
  `Papers.arxiv_2201_07405.sobolevNorm_smoothOp_le`,
  `Papers.arxiv_2201_07405.sobolevNorm_sub_smoothOp_le`,
  `Papers.arxiv_2201_07405.not_sobolevNorm_smoothOp_le_half`.

## Source correspondence

- `main.tex`:
  - Section 2.1, Eq. `\eqref{infb}`: `TransInvSeqBanachAlgebra`, `norm_toSeq_le`,
    `ciSup_norm_toSeq_le`.
  - Section 2.2 (`DC_𝔅(τ, γ)`): `IsDistalSeq`, `IsDistalSeq.invElem`.
  - Section 2.3, Eq. `\eqref{sob}`, and Section 3.1: `japaneseBracket`, `diagSeq`, `MemToeplitz`,
    `diagElem`, `MemSobolev`, `sobolevNorm`, `MemSobolevInf`, `MemDiagInf`, `idMatrix`,
    `diagMatrix`, `mainDiag`, `transposeMatrix`, `mulMatrix`, `commMatrix`.
  - Section 3.3, Definition `\label{smdf}` and Lemma `\label{smooth}`: `smoothOp`,
    `memSobolevInf_smoothOp`, `sobolevNorm_smoothOp_le_max`, `sobolevNorm_smoothOp_le`,
    `sobolevNorm_sub_smoothOp_le`, `not_sobolevNorm_smoothOp_le_half`.

## Implementation notes

- In Lemma `\label{smooth}`, inequality `\eqref{smooth1}` claims `‖S_θ X‖_s ≤ θ^{s - s'} ‖X‖_{s'}`
  for all `θ > 0` and `s ≥ s' ≥ 0`. Because `⟨0⟩ = max(1, |0|) = 1` in `\eqref{sob}`, this fails
  for `0 < θ < 1` (refuted at `d = 1`, `θ = 1 / 2`, `X = I`, `s' = 0`, `s = 1` in
  `not_sobolevNorm_smoothOp_le_half`). The sharp bound valid for all `θ` is
  `(max 1 θ)^{s - s'} ‖X‖_{s'}` (`sobolevNorm_smoothOp_le_max`), which specializes to
  `θ^{s - s'} ‖X‖_{s'}` whenever `1 ≤ θ` (`sobolevNorm_smoothOp_le`, covering all Nash–Moser
  scales `θ_l = θ_0 Θ^l ≥ θ_0 > 1` in Section 4).
-/

@[expose] public section

open scoped BoundedContinuousFunction

namespace Papers.arxiv_2201_07405

/-! ### 1. Lattice `Fin d → ℤ` and Japanese bracket -/

section Lattice

/-- Any nonzero vector `k : Fin d → ℤ` has `ℓ^∞` sup-norm at least `1`. -/
theorem one_le_norm_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ ‖k‖ := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hk
  have h2 : (1 : ℝ) ≤ ‖k v‖ := by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hv
  exact h2.trans (norm_le_pi_norm k v)

/-- The Japanese bracket `⟨k⟩ = max 1 ‖k‖` on `Fin d → ℤ` with respect to the `ℓ^∞` norm. -/
def japaneseBracket {d : ℕ} (k : Fin d → ℤ) : ℝ := max 1 ‖k‖

theorem japaneseBracket_def {d : ℕ} (k : Fin d → ℤ) : japaneseBracket k = max 1 ‖k‖ := rfl

@[simp, grind =] theorem japaneseBracket_zero {d : ℕ} : japaneseBracket (0 : Fin d → ℤ) = 1 := by
  simp [japaneseBracket]

@[simp, grind =] theorem japaneseBracket_neg {d : ℕ} (k : Fin d → ℤ) :
    japaneseBracket (-k) = japaneseBracket k := by simp [japaneseBracket]

theorem japaneseBracket_sub_comm {d : ℕ} (i j : Fin d → ℤ) :
    japaneseBracket (i - j) = japaneseBracket (j - i) := by rw [← japaneseBracket_neg, neg_sub]

@[simp] theorem one_le_japaneseBracket {d : ℕ} (k : Fin d → ℤ) : (1 : ℝ) ≤ japaneseBracket k :=
  le_max_left 1 ‖k‖

@[simp] theorem japaneseBracket_pos {d : ℕ} (k : Fin d → ℤ) : 0 < japaneseBracket k :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket k)

theorem japaneseBracket_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ japaneseBracket k :=
  (japaneseBracket_pos k).le

@[simp] theorem norm_le_japaneseBracket {d : ℕ} (k : Fin d → ℤ) : ‖k‖ ≤ japaneseBracket k :=
  le_max_right 1 ‖k‖

@[simp, grind =] theorem japaneseBracket_eq_norm_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    japaneseBracket k = ‖k‖ := max_eq_right (one_le_norm_of_ne_zero hk)

/-- Every closed `ℓ^∞` ball in `Fin d → ℤ` is finite. -/
theorem finite_norm_le {d : ℕ} (R : ℝ) : {k : Fin d → ℤ | ‖k‖ ≤ R}.Finite := by
  by_cases hR : R < 0
  · exact Set.Finite.subset Set.finite_empty fun k hk ↦
      absurd (le_trans (norm_nonneg k) hk) (not_le_of_gt hR)
  · push Not at hR
    let M : ℕ := ⌊R⌋₊ + 1
    refine (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)).finite_toSet.subset
      fun k hk ↦ ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro v
    have hv : ‖k v‖ ≤ (M : ℝ) := (norm_le_pi_norm k v).trans
      (le_trans hk (by exact_mod_cast (Nat.lt_floor_add_one R).le))
    rw [Int.norm_eq_abs] at hv
    exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hv))

/-- Negative powers `⟨k⟩ ^ (-p)` of the Japanese bracket are summable over `Fin d → ℤ` whenever
`d < p`. -/
theorem summable_japaneseBracket_rpow_neg {d : ℕ} {p : ℝ} (hp : (d : ℝ) < p) :
    Summable fun k : Fin d → ℤ ↦ japaneseBracket k ^ (-p) := by
  have hp0 : 0 ≤ p := le_trans (Nat.cast_nonneg d) hp.le
  have hfin : ∀ R : ℝ, {k : Fin d → ℤ | japaneseBracket k ≤ R}.Finite := fun R ↦
    (finite_norm_le R).subset fun k hk ↦ (norm_le_japaneseBracket k).trans hk
  have hcount : ∀ᶠ R : ℝ in Filter.atTop,
      (∑' _ : {k : Fin d → ℤ | japaneseBracket k ≤ R}, (1 : ℝ)) ≤ (3 : ℝ) ^ d * R ^ (d : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    classical
    let N : ℕ := ⌊R⌋₊
    have hN_pos : 1 ≤ N := Nat.floor_pos.mpr hR
    have hNR : (N : ℝ) ≤ R := Nat.floor_le (by positivity)
    let box : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
    let emb : {k : Fin d → ℤ | japaneseBracket k ≤ R} → box := fun x ↦
      ⟨x.1, Fintype.mem_piFinset.mpr fun v ↦ by
        have hvR : ‖x.1 v‖ ≤ R :=
          (norm_le_pi_norm x.1 v).trans ((norm_le_japaneseBracket x.1).trans x.2)
        rw [Int.norm_eq_abs] at hvR
        have hnat : ((x.1 v).natAbs : ℝ) ≤ R := by
          have hc : ((x.1 v).natAbs : ℝ) = |(x.1 v : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          linarith
        have habsN : |x.1 v| ≤ (N : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_floor hnat
        exact Finset.mem_Icc.mpr (abs_le.mp habsN)⟩
    have hinj : Function.Injective emb := fun _ _ hxy ↦
      Subtype.ext (congrArg (fun t : box ↦ (t : Fin d → ℤ)) hxy)
    let _ : Fintype {k : Fin d → ℤ | japaneseBracket k ≤ R} := (hfin R).fintype
    have hle_box : (∑' _ : {k : Fin d → ℤ | japaneseBracket k ≤ R}, (1 : ℝ)) ≤ (box.card : ℝ) :=
      (Summable.tsum_le_tsum_of_inj emb hinj (fun _ _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        Summable.of_finite Summable.of_finite).trans (by simp)
    have hbox_card : box.card ≤ (3 * N) ^ d := by
      rw [Fintype.card_piFinset_const]; exact Nat.pow_le_pow_left (by rw [Int.card_Icc]; omega) d
    calc
      (∑' _ : {k : Fin d → ℤ | japaneseBracket k ≤ R}, (1 : ℝ)) ≤ (box.card : ℝ) := hle_box
      _ ≤ (((3 * N) ^ d : ℕ) : ℝ) := by exact_mod_cast hbox_card
      _ = (3 : ℝ) ^ d * (N : ℝ) ^ d := by push_cast; ring
      _ ≤ (3 : ℝ) ^ d * R ^ d := by gcongr
      _ = (3 : ℝ) ^ d * R ^ (d : ℝ) := by rw [Real.rpow_natCast]
  simpa only [one_mul] using TauCeti.summable_mul_rpow_of_count_growth japaneseBracket
    (fun _ ↦ (1 : ℝ)) one_le_japaneseBracket (fun _ ↦ zero_le_one) hfin hp0 hp hcount

/-- For `d / 2 < α₀`, the weights `⟨k⟩ ^ (-(2 * α₀))` are summable over `Fin d → ℤ`. -/
theorem summable_japaneseBracket_rpow_neg_two_mul {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) :
    Summable fun k : Fin d → ℤ ↦ japaneseBracket k ^ (-(2 * α₀)) :=
  summable_japaneseBracket_rpow_neg (by linarith)

/-- For `d / 2 < α₀`, the reciprocal weights `(⟨k⟩ ^ (2 * α₀))⁻¹` are summable over `Fin d → ℤ`. -/
theorem summable_inv_japaneseBracket_rpow_two_mul {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) :
    Summable fun k : Fin d → ℤ ↦ (japaneseBracket k ^ (2 * α₀))⁻¹ :=
  (summable_japaneseBracket_rpow_neg_two_mul hα₀).congr fun k ↦
    Real.rpow_neg (japaneseBracket_nonneg k) (2 * α₀)

end Lattice

/-! ### 2. Translation-invariant sequence Banach algebras -/

/-- A commutative unital complex Banach algebra `B` embedded faithfully into `(Fin d → ℤ) → ℂ`
with an isometric translation action `(σ_j a)_i = a_{i - j}`. -/
class TransInvSeqBanachAlgebra (d : outParam ℕ) (B : Type*) [NormedCommRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B] where
  /-- Pointwise sequence evaluation as a unital `ℂ`-algebra homomorphism. -/
  toSeq : B →ₐ[ℂ] (Fin d → ℤ) → ℂ
  /-- Sequence evaluation separates elements of `B`. -/
  toSeq_inj : ∀ {a₁ a₂ : B}, (∀ i, toSeq a₁ i = toSeq a₂ i) → a₁ = a₂
  /-- Translation endomorphism `σ_j` on `B` for each shift `j : Fin d → ℤ`. -/
  shift : (Fin d → ℤ) → B →ₐ[ℂ] B
  /-- Coordinate formula `(σ_j a)_i = a_{i - j}` for translations. -/
  toSeq_shift : ∀ (j : Fin d → ℤ) (a : B) (i : Fin d → ℤ),
    toSeq (shift j a) i = toSeq a (i - j)
  /-- Isometric translation invariance `‖σ_j a‖ = ‖a‖`. -/
  norm_shift : ∀ (j : Fin d → ℤ) (a : B), ‖shift j a‖ = ‖a‖

section TransInvAlgebra

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
  [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]

@[simp, grind =] theorem toSeq_shift_apply (j : Fin d → ℤ) (a : B) (i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (TransInvSeqBanachAlgebra.shift j a) i =
      TransInvSeqBanachAlgebra.toSeq a (i - j) := TransInvSeqBanachAlgebra.toSeq_shift j a i

@[simp, grind =] theorem norm_shift_eq (j : Fin d → ℤ) (a : B) :
    ‖TransInvSeqBanachAlgebra.shift j a‖ = ‖a‖ := TransInvSeqBanachAlgebra.norm_shift j a

@[simp, grind =] theorem shift_zero (a : B) :
    TransInvSeqBanachAlgebra.shift (0 : Fin d → ℤ) a = a :=
  TransInvSeqBanachAlgebra.toSeq_inj fun i ↦ by
    rw [TransInvSeqBanachAlgebra.toSeq_shift, sub_zero]

@[simp, grind =] theorem shift_add (j₁ j₂ : Fin d → ℤ) (a : B) :
    TransInvSeqBanachAlgebra.shift (j₁ + j₂) a =
      TransInvSeqBanachAlgebra.shift j₁ (TransInvSeqBanachAlgebra.shift j₂ a) :=
  TransInvSeqBanachAlgebra.toSeq_inj fun i ↦ by
    rw [TransInvSeqBanachAlgebra.toSeq_shift, TransInvSeqBanachAlgebra.toSeq_shift,
      TransInvSeqBanachAlgebra.toSeq_shift, sub_sub]

@[simp, grind =] theorem shift_neg_shift (j : Fin d → ℤ) (a : B) :
    TransInvSeqBanachAlgebra.shift (-j) (TransInvSeqBanachAlgebra.shift j a) = a :=
  TransInvSeqBanachAlgebra.toSeq_inj fun i ↦ by
    rw [TransInvSeqBanachAlgebra.toSeq_shift, TransInvSeqBanachAlgebra.toSeq_shift,
      sub_neg_eq_add, add_sub_cancel_right]

@[simp, grind =] theorem shift_shift_neg (j : Fin d → ℤ) (a : B) :
    TransInvSeqBanachAlgebra.shift j (TransInvSeqBanachAlgebra.shift (-j) a) = a :=
  TransInvSeqBanachAlgebra.toSeq_inj fun i ↦ by
    rw [TransInvSeqBanachAlgebra.toSeq_shift, TransInvSeqBanachAlgebra.toSeq_shift,
      sub_neg_eq_add, sub_add_cancel]

/-- Pöschel's uniform coordinate bound: every coordinate `|(toSeq a)_i|` is bounded by `‖a‖`. -/
theorem norm_toSeq_le (a : B) (i : Fin d → ℤ) :
    ‖TransInvSeqBanachAlgebra.toSeq a i‖ ≤ ‖a‖ := by
  by_contra! hlt
  set z : ℂ := TransInvSeqBanachAlgebra.toSeq a i
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg a) hlt
  have hnorm_lt : ‖z⁻¹ • a‖ < 1 := calc
    ‖z⁻¹ • a‖ ≤ ‖z⁻¹‖ * ‖a‖ := norm_smul_le z⁻¹ a
    _ = ‖z‖⁻¹ * ‖a‖ := by rw [norm_inv]
    _ < ‖z‖⁻¹ * ‖z‖ := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hz_pos)
    _ = 1 := inv_mul_cancel₀ hz_pos.ne'
  let ev : B →+* ℂ := (Pi.evalRingHom (fun _ : Fin d → ℤ ↦ ℂ) i).comp
    (TransInvSeqBanachAlgebra.toSeq (B := B)).toRingHom
  have hev_unit : IsUnit (ev (1 - z⁻¹ • a)) := (isUnit_one_sub_of_norm_lt_one hnorm_lt).map ev
  have hev_zero : ev (1 - z⁻¹ • a) = 0 := by
    change TransInvSeqBanachAlgebra.toSeq (1 - z⁻¹ • a) i = 0
    rw [map_sub, map_one, map_smul, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    change 1 - z⁻¹ * z = 0; rw [inv_mul_cancel₀ (norm_pos_iff.mp hz_pos), sub_self]
  rw [hev_zero] at hev_unit; exact not_isUnit_zero hev_unit

/-- The norms of the coordinates of any `a : B` are bounded above in `ℝ`. -/
theorem bddAbove_range_norm_toSeq (a : B) :
    BddAbove (Set.range fun i : Fin d → ℤ ↦ ‖TransInvSeqBanachAlgebra.toSeq a i‖) :=
  ⟨‖a‖, by rintro _ ⟨i, rfl⟩; exact norm_toSeq_le a i⟩

/-- Uniform `ℓ^∞` bound `⨆ i, ‖(toSeq a)_i‖ ≤ ‖a‖` on `B`. -/
theorem ciSup_norm_toSeq_le (a : B) :
    (⨆ i : Fin d → ℤ, ‖TransInvSeqBanachAlgebra.toSeq a i‖) ≤ ‖a‖ :=
  ciSup_le fun i ↦ norm_toSeq_le a i

end TransInvAlgebra

section BoundedContinuousSeq

/-- The Banach algebra `(Fin d → ℤ) →ᵇ ℂ` (`ℓ^∞(ℤ^d, ℂ)`) is a translation-invariant sequence
Banach algebra. -/
noncomputable instance instTransInvSeqBanachAlgebraBoundedContinuousFunction (d : ℕ) :
    TransInvSeqBanachAlgebra d ((Fin d → ℤ) →ᵇ ℂ) where
  toSeq :=
    { toFun := fun f ↦ f, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun c ↦ by
        ext i; simp [BoundedContinuousFunction.algebraMap_apply, Pi.algebraMap_apply] }
  toSeq_inj h := BoundedContinuousFunction.ext h
  shift j :=
    { toFun := fun f ↦ f.compContinuous ⟨fun i ↦ i - j, continuous_id.sub continuous_const⟩
      map_one' := by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl
      map_zero' := by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl
      commutes' := fun c ↦ by ext; simp [BoundedContinuousFunction.algebraMap_apply] }
  toSeq_shift _ _ _ := rfl
  norm_shift j f := le_antisymm
    ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun i ↦ f.norm_coe_le_norm (i - j))
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun i ↦ by
      have heq : f i = (f.compContinuous ⟨fun x ↦ x - j, continuous_id.sub continuous_const⟩)
          (i + j) := by simp
      rw [heq]; exact BoundedContinuousFunction.norm_coe_le_norm _ (i + j))

@[simp, grind =] theorem toSeq_boundedContinuousFunction_apply {d : ℕ}
    (f : (Fin d → ℤ) →ᵇ ℂ) (i : Fin d → ℤ) : TransInvSeqBanachAlgebra.toSeq f i = f i := rfl

/-- The bounded sequence algebra `(Fin d → ℤ) →ᵇ ℂ` is nontrivial for every dimension `d`. -/
scoped instance instNontrivialBoundedContinuousSeq (d : ℕ) : Nontrivial ((Fin d → ℤ) →ᵇ ℂ) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one' ℂ (by simpa using DFunLike.congr_fun h 0)⟩⟩

/-- Positive non-vacuity witness on `(Fin 1 → ℤ) →ᵇ ℂ` for isometric translation invariance. -/
theorem exists_transInvSeqBanachAlgebra_shift_isometry_witness :
    Nontrivial ((Fin 1 → ℤ) →ᵇ ℂ) ∧ ∃ a : (Fin 1 → ℤ) →ᵇ ℂ, a ≠ 0 ∧
      ∀ j : Fin 1 → ℤ, ‖TransInvSeqBanachAlgebra.shift j a‖ = ‖a‖ :=
  ⟨inferInstance, 1, one_ne_zero, fun j ↦ norm_shift_eq j 1⟩

/-- Negative witness on `(Fin 1 → ℤ) →ᵇ ℂ`: a weighted shift violates `‖T a‖ = ‖a‖`. -/
theorem exists_non_isometric_weighted_shift_fin1 :
    ∃ T : ((Fin 1 → ℤ) →ᵇ ℂ) →L[ℂ] ((Fin 1 → ℤ) →ᵇ ℂ),
      (∃ w : (Fin 1 → ℤ) →ᵇ ℂ, ∃ j : Fin 1 → ℤ, ∀ a i, T a i = w i * a (i - j)) ∧
        ¬ ∀ a : (Fin 1 → ℤ) →ᵇ ℂ, ‖T a‖ = ‖a‖ := by
  let w : (Fin 1 → ℤ) →ᵇ ℂ := BoundedContinuousFunction.const (Fin 1 → ℤ) (2 : ℂ)
  let j : Fin 1 → ℤ := fun _ ↦ 1
  let T : ((Fin 1 → ℤ) →ᵇ ℂ) →L[ℂ] ((Fin 1 → ℤ) →ᵇ ℂ) := LinearMap.mkContinuous
    { toFun := fun a ↦ w * TransInvSeqBanachAlgebra.shift j a
      map_add' := fun _ _ ↦ by rw [map_add, mul_add]
      map_smul' := fun _ _ ↦ by ext; simp }
    ‖w‖ fun a ↦ (norm_mul_le _ _).trans (by rw [norm_shift_eq])
  refine ⟨T, ⟨w, j, fun _ _ ↦ rfl⟩, fun h_iso ↦ ?_⟩
  have h1 : ‖T 1‖ = ‖(1 : (Fin 1 → ℤ) →ᵇ ℂ)‖ := h_iso 1
  have hw1 : T 1 = w := by ext; change (2 : ℂ) * 1 = 2; ring
  have hnorm_w : ‖w‖ = 2 := by rw [BoundedContinuousFunction.norm_const_eq (2 : ℂ)]; norm_num
  rw [hw1, hnorm_w, norm_one] at h1; norm_num at h1

end BoundedContinuousSeq

/-! ### 3. `(τ, γ)`-distal sequences -/

section DistalSeq

variable {d : ℕ}

/-- A sequence `p : (Fin d → ℤ) → ℂ` is `(τ, γ)`-distal for `B` (`p ∈ DC_𝔅(τ, γ)`) if `0 < τ`,
`0 < γ`, and for every `k ≠ 0`, `p - σ_k p` is nowhere zero with reciprocal in `B` bounded by
`γ⁻¹ * ‖k‖ ^ τ`. -/
def IsDistalSeq (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B] (τ γ : ℝ) (p : (Fin d → ℤ) → ℂ) : Prop :=
  0 < τ ∧ 0 < γ ∧ ∀ k : Fin d → ℤ, k ≠ 0 →
    (∀ i : Fin d → ℤ, p i - p (i - k) ≠ 0) ∧
      ∃ b : B, (∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = (p i - p (i - k))⁻¹) ∧
        ‖b‖ ≤ γ⁻¹ * ‖k‖ ^ τ

section DistalAPI

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B] {τ γ : ℝ} {p : (Fin d → ℤ) → ℂ}

theorem isDistalSeq_def (τ γ : ℝ) (p : (Fin d → ℤ) → ℂ) :
    IsDistalSeq B τ γ p = (0 < τ ∧ 0 < γ ∧ ∀ k : Fin d → ℤ, k ≠ 0 →
      (∀ i : Fin d → ℤ, p i - p (i - k) ≠ 0) ∧
        ∃ b : B, (∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = (p i - p (i - k))⁻¹) ∧
          ‖b‖ ≤ γ⁻¹ * ‖k‖ ^ τ) := rfl

@[simp, grind =] theorem isDistalSeq_iff :
    IsDistalSeq B τ γ p ↔ 0 < τ ∧ 0 < γ ∧ ∀ k : Fin d → ℤ, k ≠ 0 →
      (∀ i : Fin d → ℤ, p i - p (i - k) ≠ 0) ∧
        ∃ b : B, (∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = (p i - p (i - k))⁻¹) ∧
          ‖b‖ ≤ γ⁻¹ * ‖k‖ ^ τ := Iff.rfl

theorem IsDistalSeq.tau_pos (hp : IsDistalSeq B τ γ p) : 0 < τ := hp.1
theorem IsDistalSeq.gamma_pos (hp : IsDistalSeq B τ γ p) : 0 < γ := hp.2.1

theorem IsDistalSeq.diff_ne_zero (hp : IsDistalSeq B τ γ p) {k : Fin d → ℤ} (hk : k ≠ 0)
    (i : Fin d → ℤ) : p i - p (i - k) ≠ 0 := (hp.2.2 k hk).1 i

/-- Distinct lattice indices have distinct values under any `(τ, γ)`-distal sequence. -/
theorem IsDistalSeq.sub_ne_zero (hp : IsDistalSeq B τ γ p) {i j : Fin d → ℤ} (hij : i ≠ j) :
    p i - p j ≠ 0 := by
  simpa only [sub_sub_cancel] using hp.diff_ne_zero (_root_.sub_ne_zero.mpr hij) i

/-- Every `(τ, γ)`-distal sequence is injective on `Fin d → ℤ`. -/
theorem IsDistalSeq.injective (hp : IsDistalSeq B τ γ p) : Function.Injective p := by
  intro i j hij; by_contra hne; exact hp.sub_ne_zero hne (sub_eq_zero.mpr hij)

/-- The element `(p - σ_k p)⁻¹ ∈ B` associated to a nonzero shift `k ≠ 0` of a distal sequence. -/
noncomputable def IsDistalSeq.invElem (hp : IsDistalSeq B τ γ p) {k : Fin d → ℤ} (hk : k ≠ 0) :
    B := (hp.2.2 k hk).2.choose

@[simp, grind =] theorem IsDistalSeq.toSeq_invElem_apply (hp : IsDistalSeq B τ γ p)
    {k : Fin d → ℤ} (hk : k ≠ 0) (i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (hp.invElem hk) i = (p i - p (i - k))⁻¹ :=
  (hp.2.2 k hk).2.choose_spec.1 i

theorem IsDistalSeq.mul_toSeq_invElem (hp : IsDistalSeq B τ γ p) {k : Fin d → ℤ} (hk : k ≠ 0)
    (i : Fin d → ℤ) :
    (p i - p (i - k)) * TransInvSeqBanachAlgebra.toSeq (hp.invElem hk) i = 1 := by
  rw [hp.toSeq_invElem_apply hk i]; exact mul_inv_cancel₀ (hp.diff_ne_zero hk i)

theorem IsDistalSeq.toSeq_invElem_mul (hp : IsDistalSeq B τ γ p) {k : Fin d → ℤ} (hk : k ≠ 0)
    (i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (hp.invElem hk) i * (p i - p (i - k)) = 1 := by
  rw [mul_comm]; exact hp.mul_toSeq_invElem hk i

theorem IsDistalSeq.norm_invElem_le (hp : IsDistalSeq B τ γ p) {k : Fin d → ℤ} (hk : k ≠ 0) :
    ‖hp.invElem hk‖ ≤ γ⁻¹ * ‖k‖ ^ τ := (hp.2.2 k hk).2.choose_spec.2

/-- Japanese-bracket form of the distal resolvent bound: `‖(p - σ_k p)⁻¹‖_B ≤ γ⁻¹ * ⟨k⟩ ^ τ`. -/
theorem IsDistalSeq.norm_invElem_le_japaneseBracket (hp : IsDistalSeq B τ γ p) {k : Fin d → ℤ}
    (hk : k ≠ 0) : ‖hp.invElem hk‖ ≤ γ⁻¹ * japaneseBracket k ^ τ := by
  rw [japaneseBracket_eq_norm_of_ne_zero hk]; exact hp.norm_invElem_le hk

end DistalAPI

/-- Positive `[Nontrivial]` witness: `p i = (i 0 : ℂ)` on `Fin 1 → ℤ` is `(1, 1)`-distal. -/
theorem isDistalSeq_linear_fin1 :
    IsDistalSeq ((Fin 1 → ℤ) →ᵇ ℂ) 1 1 (fun i : Fin 1 → ℤ ↦ (i 0 : ℂ)) := by
  refine ⟨zero_lt_one, zero_lt_one, fun k hk ↦ ?_⟩
  have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (by ext v; fin_cases v; exact h0)
  have hdiff : ∀ i : Fin 1 → ℤ, (i 0 : ℂ) - ((i - k) 0 : ℂ) = (k 0 : ℂ) := fun i ↦ by
    simp [Pi.sub_apply]
  refine ⟨fun i ↦ ?_, BoundedContinuousFunction.const (Fin 1 → ℤ) ((k 0 : ℂ)⁻¹), fun _ ↦ ?_, ?_⟩
  · rw [hdiff i]; exact Int.cast_ne_zero.mpr hk0
  · simp
  · rw [BoundedContinuousFunction.norm_const_eq, norm_inv, inv_one, one_mul, Real.rpow_one]
    have h1 : (1 : ℝ) ≤ ‖(k 0 : ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hk0
    exact (inv_le_one_of_one_le₀ h1).trans (one_le_norm_of_ne_zero hk)

/-- Negative `[Nontrivial]` witness: `0` on `Fin 1 → ℤ` is not `(τ, γ)`-distal. -/
theorem not_isDistalSeq_zero_fin1 (τ γ : ℝ) :
    ¬ IsDistalSeq ((Fin 1 → ℤ) →ᵇ ℂ) τ γ (0 : (Fin 1 → ℤ) → ℂ) := fun hp ↦ by
  have hk : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0; norm_num at h1
  simpa using hp.diff_ne_zero hk 0

end DistalSeq

/-! ### 4. Infinite matrices, Sobolev Toeplitz spaces, and series completeness -/

section SobolevSpace

variable {d : ℕ}

/-- The `k`-th diagonal sequence `(A_k)_i = A_{i, i - k}` of an infinite matrix `A` on `ℤ^d`. -/
def diagSeq (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (k i : Fin d → ℤ) : ℂ := A i (i - k)

theorem diagSeq_def (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    diagSeq A = fun k i ↦ A i (i - k) := rfl

@[simp, grind =] theorem diagSeq_apply (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (k i : Fin d → ℤ) :
    diagSeq A k i = A i (i - k) := rfl

/-- Every matrix entry `A i j` equals the `(i - j)`-th diagonal evaluated at `i`. -/
theorem entry_eq_diagSeq (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (i j : Fin d → ℤ) :
    A i j = diagSeq A (i - j) i := by simp

/-- Membership in `ℳ`: every `k`-th diagonal sequence `diagSeq A k` lifts to `B`. -/
def MemToeplitz (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop :=
  ∀ k : Fin d → ℤ, ∃ b : B, ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = diagSeq A k i

/-- The `k`-th diagonal element `A_k ∈ B` when `diagSeq A k` lifts to `B`, and `0` otherwise. -/
noncomputable def diagElem (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) : B := by
  classical
  exact if h : ∃ b : B, ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = diagSeq A k i
    then h.choose else 0

/-- Membership in the Sobolev Toeplitz space `ℳ^s` (`0 ≤ s`, `A ∈ ℳ`, summable Sobolev series). -/
def MemSobolev (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (s : ℝ) (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop :=
  0 ≤ s ∧ MemToeplitz B A ∧
    Summable fun k : Fin d → ℤ ↦ ‖diagElem B A k‖ ^ 2 * japaneseBracket k ^ (2 * s)

/-- The `s`-Sobolev Toeplitz norm `‖A‖_s = (∑' k, ‖A_k‖_B^2 ⟨k⟩^{2s})^{1/2}`. -/
noncomputable def sobolevNorm (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (s : ℝ) (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ, ‖diagElem B A k‖ ^ 2 * japaneseBracket k ^ (2 * s))

/-- Smooth Sobolev Toeplitz space `ℳ^∞ = ⋂_{s ≥ 0} ℳ^s`. -/
def MemSobolevInf (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop := ∀ s : ℝ, 0 ≤ s → MemSobolev B s A

section SobolevAPI

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]
  {s s' : ℝ} {A A' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}

private lemma sq_weight_nonneg (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (r : ℝ) (k : Fin d → ℤ) :
    0 ≤ ‖diagElem B C k‖ ^ 2 * japaneseBracket k ^ (2 * r) :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg k) _)

theorem memToeplitz_def (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    MemToeplitz B C = ∀ k, ∃ b : B, ∀ i, TransInvSeqBanachAlgebra.toSeq b i = diagSeq C k i := rfl

theorem memSobolev_def (r : ℝ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    MemSobolev B r C = (0 ≤ r ∧ MemToeplitz B C ∧
      Summable fun k : Fin d → ℤ ↦ ‖diagElem B C k‖ ^ 2 * japaneseBracket k ^ (2 * r)) := rfl

theorem sobolevNorm_def (r : ℝ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    sobolevNorm B r C =
      Real.sqrt (∑' k : Fin d → ℤ, ‖diagElem B C k‖ ^ 2 * japaneseBracket k ^ (2 * r)) := rfl

theorem memSobolevInf_def (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    MemSobolevInf B C = ∀ r : ℝ, 0 ≤ r → MemSobolev B r C := rfl

/-- Uniqueness characterization of `diagElem B A k` from its sequence evaluation. -/
theorem diagElem_eq_of_toSeq {k : Fin d → ℤ} {b : B}
    (hb : ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = diagSeq A k i) :
    diagElem B A k = b := by
  classical
  have hex : ∃ b' : B, ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b' i = diagSeq A k i :=
    ⟨b, hb⟩
  rw [diagElem]; simp only [hex, ↓reduceDIte]
  exact TransInvSeqBanachAlgebra.toSeq_inj fun i ↦ (hex.choose_spec i).trans (hb i).symm

private lemma diagElem_eq_of_diagSeq_eq {k k' : Fin d → ℤ} (h : diagSeq A k = diagSeq A' k') :
    diagElem B A k = diagElem B A' k' := by
  classical
  by_cases hex : ∃ b : B, ∀ i, TransInvSeqBanachAlgebra.toSeq b i = diagSeq A k i
  · obtain ⟨b, hb⟩ := hex; rw [diagElem_eq_of_toSeq hb]
    exact (diagElem_eq_of_toSeq fun i ↦ (hb i).trans (congrFun h i)).symm
  · have hex' : ¬ ∃ b : B, ∀ i, TransInvSeqBanachAlgebra.toSeq b i = diagSeq A' k' i := by
      rintro ⟨b, hb⟩; exact hex ⟨b, fun i ↦ (hb i).trans (congrFun h i).symm⟩
    rw [diagElem, diagElem]; simp only [hex, hex', ↓reduceDIte]

theorem toSeq_diagElem_apply (hA : MemToeplitz B A) (k i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (diagElem B A k) i = diagSeq A k i := by
  obtain ⟨b, hb⟩ := hA k; rw [diagElem_eq_of_toSeq hb]; exact hb i

@[simp] theorem MemToeplitz.zero : MemToeplitz B (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :=
  fun _ ↦ ⟨0, fun _ ↦ by simp⟩

theorem MemToeplitz.neg (hA : MemToeplitz B A) : MemToeplitz B (-A) :=
  fun k ↦ ⟨-diagElem B A k, fun i ↦ by simp [toSeq_diagElem_apply hA]⟩

theorem MemToeplitz.add (hA : MemToeplitz B A) (hA' : MemToeplitz B A') :
    MemToeplitz B (A + A') :=
  fun k ↦ ⟨diagElem B A k + diagElem B A' k,
    fun i ↦ by simp [toSeq_diagElem_apply hA, toSeq_diagElem_apply hA']⟩

theorem MemToeplitz.sub (hA : MemToeplitz B A) (hA' : MemToeplitz B A') :
    MemToeplitz B (A - A') :=
  fun k ↦ ⟨diagElem B A k - diagElem B A' k,
    fun i ↦ by simp [toSeq_diagElem_apply hA, toSeq_diagElem_apply hA']⟩

theorem MemToeplitz.smul (c : ℂ) (hA : MemToeplitz B A) : MemToeplitz B (c • A) :=
  fun k ↦ ⟨c • diagElem B A k, fun i ↦ by simp [toSeq_diagElem_apply hA]⟩

@[simp, grind =] theorem diagElem_zero (k : Fin d → ℤ) :
    diagElem B (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) k = 0 :=
  diagElem_eq_of_toSeq fun _ ↦ by simp

@[simp, grind =] theorem diagElem_neg (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    diagElem B (-C) k = -diagElem B C k := by
  classical
  by_cases h : ∃ b : B, ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = diagSeq C k i
  · obtain ⟨b, hb⟩ := h; rw [diagElem_eq_of_toSeq hb]
    exact diagElem_eq_of_toSeq fun i ↦ by simp [hb i]
  · have hneg : ¬ ∃ b : B, ∀ i : Fin d → ℤ,
        TransInvSeqBanachAlgebra.toSeq b i = diagSeq (-C) k i := by
      rintro ⟨b, hb⟩; exact h ⟨-b, fun i ↦ by simpa using congrArg Neg.neg (hb i)⟩
    rw [diagElem, diagElem]; simp only [hneg, h, ↓reduceDIte, neg_zero]

theorem diagElem_add (hA : MemToeplitz B A) (hA' : MemToeplitz B A') (k : Fin d → ℤ) :
    diagElem B (A + A') k = diagElem B A k + diagElem B A' k :=
  diagElem_eq_of_toSeq fun i ↦ by simp [toSeq_diagElem_apply hA, toSeq_diagElem_apply hA']

theorem diagElem_sub (hA : MemToeplitz B A) (hA' : MemToeplitz B A') (k : Fin d → ℤ) :
    diagElem B (A - A') k = diagElem B A k - diagElem B A' k :=
  diagElem_eq_of_toSeq fun i ↦ by simp [toSeq_diagElem_apply hA, toSeq_diagElem_apply hA']

@[simp, grind =] theorem diagElem_smul (c : ℂ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) : diagElem B (c • C) k = c • diagElem B C k := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases h : ∃ b : B, ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = diagSeq C k i
    · obtain ⟨b, hb⟩ := h; rw [diagElem_eq_of_toSeq hb]
      exact diagElem_eq_of_toSeq fun i ↦ by simp [hb i]
    · have hsmul : ¬ ∃ b : B, ∀ i : Fin d → ℤ,
          TransInvSeqBanachAlgebra.toSeq b i = diagSeq (c • C) k i := by
        rintro ⟨b, hb⟩; exact h ⟨c⁻¹ • b, fun i ↦ by simp [hb i, inv_mul_cancel_left₀ hc]⟩
      rw [diagElem, diagElem]; simp only [hsmul, h, ↓reduceDIte, smul_zero]

theorem MemSobolev.nonneg (hA : MemSobolev B s A) : 0 ≤ s := hA.1
theorem MemSobolev.memToeplitz (hA : MemSobolev B s A) : MemToeplitz B A := hA.2.1
theorem MemSobolev.summable (hA : MemSobolev B s A) :
    Summable fun k : Fin d → ℤ ↦ ‖diagElem B A k‖ ^ 2 * japaneseBracket k ^ (2 * s) := hA.2.2

theorem sobolevNorm_nonneg (r : ℝ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    0 ≤ sobolevNorm B r C := Real.sqrt_nonneg _

theorem sobolevNorm_sq (r : ℝ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    sobolevNorm B r C ^ 2 =
      ∑' k : Fin d → ℤ, ‖diagElem B C k‖ ^ 2 * japaneseBracket k ^ (2 * r) :=
  Real.sq_sqrt (tsum_nonneg (sq_weight_nonneg C r))

@[simp, grind =] theorem sobolevNorm_zero (r : ℝ) :
    sobolevNorm B r (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) = 0 := by simp [sobolevNorm]

@[simp, grind =] theorem sobolevNorm_neg (r : ℝ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    sobolevNorm B r (-C) = sobolevNorm B r C := by simp [sobolevNorm]

@[simp, grind =] theorem sobolevNorm_smul (c : ℂ) (r : ℝ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    sobolevNorm B r (c • C) = ‖c‖ * sobolevNorm B r C := by
  have hfun : (fun k : Fin d → ℤ ↦ ‖diagElem B (c • C) k‖ ^ 2 * japaneseBracket k ^ (2 * r)) =
      fun k ↦ ‖c‖ ^ 2 * (‖diagElem B C k‖ ^ 2 * japaneseBracket k ^ (2 * r)) := by
    ext k; rw [diagElem_smul, norm_smul]; ring
  rw [sobolevNorm, hfun, tsum_mul_left, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c), ← sobolevNorm]

/-- On `ℳ^s`, the `s`-Sobolev norm vanishes if and only if the matrix is `0`. -/
theorem sobolevNorm_eq_zero_iff (hA : MemSobolev B s A) : sobolevNorm B s A = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sobolevNorm_zero s⟩
  have hsq : ∑' k : Fin d → ℤ, ‖diagElem B A k‖ ^ 2 * japaneseBracket k ^ (2 * s) = 0 := by
    rw [← sobolevNorm_sq (B := B), h0, sq, zero_mul]
  ext i j; rw [entry_eq_diagSeq A i j, ← toSeq_diagElem_apply hA.memToeplitz]
  have hk : ‖diagElem B A (i - j)‖ ^ 2 * japaneseBracket (i - j) ^ (2 * s) = 0 :=
    le_antisymm ((Summable.le_tsum hA.summable (i - j) fun m _ ↦ sq_weight_nonneg A s m).trans
      hsq.le) (sq_weight_nonneg A s (i - j))
  have hnorm0 : ‖diagElem B A (i - j)‖ = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hk).resolve_right (Real.rpow_pos_of_pos (japaneseBracket_pos _) _).ne')
  rw [norm_eq_zero.mp hnorm0, map_zero, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]

theorem MemSobolev.zero (hs : 0 ≤ s) :
    MemSobolev B s (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) := ⟨hs, MemToeplitz.zero, by simp⟩

theorem MemSobolev.neg (hA : MemSobolev B s A) : MemSobolev B s (-A) :=
  ⟨hA.nonneg, hA.memToeplitz.neg, by simpa using hA.summable⟩

theorem MemSobolev.add (hA : MemSobolev B s A) (hA' : MemSobolev B s A') :
    MemSobolev B s (A + A') := by
  refine ⟨hA.nonneg, hA.memToeplitz.add hA'.memToeplitz,
    Summable.of_nonneg_of_le (sq_weight_nonneg _ s) (fun k ↦ ?_)
      ((hA.summable.mul_left 2).add (hA'.summable.mul_left 2))⟩
  rw [diagElem_add hA.memToeplitz hA'.memToeplitz]
  have hsq : ‖diagElem B A k + diagElem B A' k‖ ^ 2 ≤
      2 * ‖diagElem B A k‖ ^ 2 + 2 * ‖diagElem B A' k‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (diagElem B A k) (diagElem B A' k)) 2
    nlinarith [sq_nonneg (‖diagElem B A k‖ - ‖diagElem B A' k‖)]
  linarith [mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (japaneseBracket_nonneg k) (2 * s))]

theorem MemSobolev.sub (hA : MemSobolev B s A) (hA' : MemSobolev B s A') :
    MemSobolev B s (A - A') := by rw [sub_eq_add_neg]; exact hA.add hA'.neg

theorem MemSobolev.smul (c : ℂ) (hA : MemSobolev B s A) : MemSobolev B s (c • A) := by
  refine ⟨hA.nonneg, hA.memToeplitz.smul c, (hA.summable.mul_left (‖c‖ ^ 2)).congr fun k ↦ ?_⟩
  rw [diagElem_smul, norm_smul]; ring

private lemma eq_zero_of_sqrt_tsum_sq {ι : Type*} {w : ι → ℝ} (hw : Summable fun k ↦ w k ^ 2)
    (h0 : Real.sqrt (∑' k, w k ^ 2) = 0) (k : ι) : w k = 0 := by
  have hsum0 : (∑' m, w m ^ 2) = 0 := by
    rw [← Real.sq_sqrt (tsum_nonneg fun m ↦ sq_nonneg (w m)), h0, sq, zero_mul]
  exact sq_eq_zero_iff.mp (le_antisymm
    ((Summable.le_tsum hw k fun m _ ↦ sq_nonneg (w m)).trans hsum0.le) (sq_nonneg _))

private lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {u v : ι → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hv0 : ∀ k, 0 ≤ v k) (hu : Summable fun k ↦ u k ^ 2) (hv : Summable fun k ↦ v k ^ 2) :
    Summable (fun k ↦ u k * v k) ∧
      (∑' k, u k * v k) ≤ Real.sqrt (∑' k, u k ^ 2) * Real.sqrt (∑' k, v k ^ 2) := by
  have huv : Summable fun k ↦ u k * v k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hu0 k) (hv0 k))
      (fun k ↦ by nlinarith [sq_nonneg (u k - v k)]) ((hu.add hv).mul_right (1 / 2))
  refine ⟨huv, ?_⟩
  let U := Real.sqrt (∑' k, u k ^ 2); let V := Real.sqrt (∑' k, v k ^ 2)
  by_cases hU : U = 0
  · change (∑' k, u k * v k) ≤ U * V; simp [eq_zero_of_sqrt_tsum_sq hu hU, hU]
  · by_cases hV : V = 0
    · change (∑' k, u k * v k) ≤ U * V; simp [eq_zero_of_sqrt_tsum_sq hv hV, hV]
    · have hU_pos : 0 < U := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hU)
      have hV_pos : 0 < V := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hV)
      have hU_sq : U ^ 2 = ∑' k, u k ^ 2 := Real.sq_sqrt (tsum_nonneg fun k ↦ sq_nonneg (u k))
      have hV_sq : V ^ 2 = ∑' k, v k ^ 2 := Real.sq_sqrt (tsum_nonneg fun k ↦ sq_nonneg (v k))
      have hle := Summable.tsum_le_tsum
        (fun k ↦ show 2 * (U⁻¹ * V⁻¹) * (u k * v k) ≤ U⁻¹ ^ 2 * u k ^ 2 + V⁻¹ ^ 2 * v k ^ 2 by
          nlinarith [sq_nonneg (U⁻¹ * u k - V⁻¹ * v k)])
        (huv.mul_left _) ((hu.mul_left _).add (hv.mul_left _))
      rw [tsum_mul_left, (hu.mul_left _).tsum_add (hv.mul_left _), tsum_mul_left, tsum_mul_left,
        ← hU_sq, ← hV_sq, inv_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hU),
        inv_mul_cancel₀ (pow_ne_zero 2 hV)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hU_pos hV_pos).le
      have hlhs : U * V * (2 * (U⁻¹ * V⁻¹) * ∑' k, u k * v k) = 2 * ∑' k, u k * v k := by
        field_simp
      change (∑' k, u k * v k) ≤ U * V; linarith

/-- Triangle inequality for the `s`-Sobolev Toeplitz norm on `ℳ^s`. -/
theorem sobolevNorm_add_le (hA : MemSobolev B s A) (hA' : MemSobolev B s A') :
    sobolevNorm B s (A + A') ≤ sobolevNorm B s A + sobolevNorm B s A' := by
  let u : (Fin d → ℤ) → ℝ := fun k ↦ ‖diagElem B A k‖ * japaneseBracket k ^ s
  let v : (Fin d → ℤ) → ℝ := fun k ↦ ‖diagElem B A' k‖ * japaneseBracket k ^ s
  have hsq_eq : ∀ (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (k : Fin d → ℤ),
      (‖diagElem B C k‖ * japaneseBracket k ^ s) ^ 2 =
        ‖diagElem B C k‖ ^ 2 * japaneseBracket k ^ (2 * s) := fun C k ↦ by
    rw [mul_pow, ← Real.rpow_natCast (japaneseBracket k ^ s) 2,
      ← Real.rpow_mul (japaneseBracket_nonneg k)]; ring_nf
  have hu_sum : Summable fun k ↦ u k ^ 2 := hA.summable.congr fun k ↦ (hsq_eq A k).symm
  have hv_sum : Summable fun k ↦ v k ^ 2 := hA'.summable.congr fun k ↦ (hsq_eq A' k).symm
  obtain ⟨huv_sum, hcs⟩ := tsum_mul_le_sqrt_mul_sqrt
    (fun k ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg k) _))
    (fun k ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg k) _))
    hu_sum hv_sum
  have hpt : ∀ k, ‖diagElem B (A + A') k‖ ^ 2 * japaneseBracket k ^ (2 * s) ≤
      u k ^ 2 + 2 * (u k * v k) + v k ^ 2 := fun k ↦ by
    rw [← hsq_eq (A + A') k, diagElem_add hA.memToeplitz hA'.memToeplitz]
    have htri : ‖diagElem B A k + diagElem B A' k‖ * japaneseBracket k ^ s ≤ u k + v k := by
      simpa only [u, v, add_mul] using mul_le_mul_of_nonneg_right (norm_add_le _ _)
        (Real.rpow_nonneg (japaneseBracket_nonneg k) _)
    linarith [pow_le_pow_left₀ (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_nonneg k) _)) htri 2]
  have hsum_le := Summable.tsum_le_tsum hpt (hA.add hA').summable
    ((hu_sum.add (huv_sum.mul_left 2)).add hv_sum)
  rw [((hu_sum.add (huv_sum.mul_left 2)).tsum_add hv_sum), hu_sum.tsum_add (huv_sum.mul_left 2),
    tsum_mul_left] at hsum_le
  have hu_tsum : (∑' k, u k ^ 2) = sobolevNorm B s A ^ 2 :=
    (tsum_congr (hsq_eq A)).trans (sobolevNorm_sq s A).symm
  have hv_tsum : (∑' k, v k ^ 2) = sobolevNorm B s A' ^ 2 :=
    (tsum_congr (hsq_eq A')).trans (sobolevNorm_sq s A').symm
  have hcs' : (∑' k, u k * v k) ≤ sobolevNorm B s A * sobolevNorm B s A' := by
    simpa only [sobolevNorm, u, v, hsq_eq] using hcs
  refine le_of_sq_le_sq ?_ (add_nonneg (sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _))
  rw [sobolevNorm_sq]; linarith

/-- Subtraction triangle inequality for the `s`-Sobolev Toeplitz norm. -/
theorem sobolevNorm_sub_le (hA : MemSobolev B s A) (hA' : MemSobolev B s A') :
    sobolevNorm B s (A - A') ≤ sobolevNorm B s A + sobolevNorm B s A' := by
  rw [sub_eq_add_neg, ← sobolevNorm_neg s A']; exact sobolevNorm_add_le hA hA'.neg

private lemma sobolevNorm_le_of_pointwise_sq {c : ℝ} {Y X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hc : 0 ≤ c) (hX : MemSobolev B s' X)
    (hpt : ∀ k, ‖diagElem B Y k‖ ^ 2 * japaneseBracket k ^ (2 * s) ≤
      c ^ 2 * (‖diagElem B X k‖ ^ 2 * japaneseBracket k ^ (2 * s'))) :
    sobolevNorm B s Y ≤ c * sobolevNorm B s' X := by
  have hsum_lhs := Summable.of_nonneg_of_le (sq_weight_nonneg Y s) hpt (hX.summable.mul_left _)
  have htsum := Summable.tsum_le_tsum hpt hsum_lhs (hX.summable.mul_left _)
  rw [tsum_mul_left, ← sobolevNorm_sq (B := B), ← sobolevNorm_sq (B := B), ← mul_pow] at htsum
  exact le_of_sq_le_sq htsum (mul_nonneg hc (sobolevNorm_nonneg _ _))

/-- Inclusion `ℳ^s ⊆ ℳ^{s'}` for `0 ≤ s' ≤ s`. -/
theorem MemSobolev.mono (hs' : 0 ≤ s') (hss : s' ≤ s) (hA : MemSobolev B s A) :
    MemSobolev B s' A :=
  ⟨hs', hA.memToeplitz, Summable.of_nonneg_of_le (sq_weight_nonneg A s')
    (fun k ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket k) (by linarith)) (sq_nonneg _))
    hA.summable⟩

/-- Monotonicity `‖A‖_{s'} ≤ ‖A‖_s` of the Sobolev Toeplitz norm for `s' ≤ s`. -/
theorem sobolevNorm_mono (hss : s' ≤ s) (hA : MemSobolev B s A) :
    sobolevNorm B s' A ≤ sobolevNorm B s A := by
  simpa only [one_mul] using sobolevNorm_le_of_pointwise_sq zero_le_one hA fun k ↦ by
    rw [one_pow, one_mul]; exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket k) (by linarith)) (sq_nonneg _)

/-- Off-diagonal decay of diagonal elements: `‖A_k‖_B ≤ ‖A‖_s * ⟨k⟩ ^ (-s)`. -/
theorem norm_diagElem_le_sobolevNorm (hA : MemSobolev B s A) (k : Fin d → ℤ) :
    ‖diagElem B A k‖ ≤ sobolevNorm B s A * japaneseBracket k ^ (-s) := by
  have hsq : (‖diagElem B A k‖ * japaneseBracket k ^ s) ^ 2 ≤ sobolevNorm B s A ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (japaneseBracket k ^ s) 2,
      ← Real.rpow_mul (japaneseBracket_nonneg k), show s * (2 : ℕ) = 2 * s by push_cast; ring,
      sobolevNorm_sq]
    exact Summable.le_tsum hA.summable k fun m _ ↦ sq_weight_nonneg A s m
  have hmul := mul_le_mul_of_nonneg_right (le_of_sq_le_sq hsq (sobolevNorm_nonneg s A))
    (Real.rpow_nonneg (japaneseBracket_nonneg k) (-s))
  rwa [mul_assoc, ← Real.rpow_add (japaneseBracket_pos k), add_neg_cancel, Real.rpow_zero,
    mul_one] at hmul

/-- Pointwise matrix entry decay: `‖A i j‖ ≤ ‖A‖_s * ⟨i - j⟩ ^ (-s)`. -/
theorem norm_entry_le_sobolevNorm (hA : MemSobolev B s A) (i j : Fin d → ℤ) :
    ‖A i j‖ ≤ sobolevNorm B s A * japaneseBracket (i - j) ^ (-s) := by
  rw [entry_eq_diagSeq A i j, ← toSeq_diagElem_apply hA.memToeplitz]
  exact (norm_toSeq_le (diagElem B A (i - j)) i).trans (norm_diagElem_le_sobolevNorm hA (i - j))

/-! #### Series completeness in `MemSobolev B s` -/

/-- Entrywise infinite series `(∑' n, F n i j)` of a sequence of infinite matrices. -/
noncomputable def matrixSeries (F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun i j ↦ ∑' n : ℕ, F n i j

theorem matrixSeries_def (F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    matrixSeries F = fun i j ↦ ∑' n : ℕ, F n i j := rfl

@[simp, grind =] theorem matrixSeries_apply (F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (i j : Fin d → ℤ) : matrixSeries F i j = ∑' n : ℕ, F n i j := rfl

/-- Summable `s`-Sobolev norms imply absolute summability of every entry `n ↦ F n i j`. -/
theorem summable_entry_of_summable_sobolevNorm {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n))
    (i j : Fin d → ℤ) : Summable fun n : ℕ ↦ F n i j :=
  Summable.of_norm_bounded (hsum.mul_right (japaneseBracket (i - j) ^ (-s)))
    fun n ↦ norm_entry_le_sobolevNorm (hF n) i j

/-- Summable `s`-Sobolev norms imply summability of every diagonal sequence `n ↦ (F n)_k` in `B`. -/
theorem summable_diagElem_of_summable_sobolevNorm {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n))
    (k : Fin d → ℤ) : Summable fun n : ℕ ↦ diagElem B (F n) k :=
  Summable.of_norm_bounded (hsum.mul_right (japaneseBracket k ^ (-s)))
    fun n ↦ norm_diagElem_le_sobolevNorm (hF n) k

private noncomputable def evalToSeqCLM (i : Fin d → ℤ) : B →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ TransInvSeqBanachAlgebra.toSeq b i
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    1 fun b ↦ by
      change ‖TransInvSeqBanachAlgebra.toSeq b i‖ ≤ 1 * ‖b‖
      simpa only [one_mul] using norm_toSeq_le b i

private lemma toSeq_tsum_diagElem {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n))
    (k i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (∑' n : ℕ, diagElem B (F n) k) i =
      diagSeq (matrixSeries F) k i := by
  have hhas := (summable_diagElem_of_summable_sobolevNorm hF hsum k).hasSum.map
    (evalToSeqCLM (B := B) i) (evalToSeqCLM i).continuous
  have heq : (evalToSeqCLM i ∘ fun n : ℕ ↦ diagElem B (F n) k) = fun n ↦ F n i (i - k) :=
    funext fun n ↦ toSeq_diagElem_apply (hF n).memToeplitz k i
  rw [heq] at hhas; exact hhas.tsum_eq.symm

/-- If `∑ n, ‖F n‖_s` converges, `matrixSeries F` belongs to `ℳ`. -/
theorem memToeplitz_matrixSeries {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n)) :
    MemToeplitz B (matrixSeries F) :=
  fun k ↦ ⟨∑' n : ℕ, diagElem B (F n) k, toSeq_tsum_diagElem hF hsum k⟩

/-- Each `k`-diagonal of `matrixSeries F` equals `∑' n, diagElem B (F n) k` in `B`. -/
theorem diagElem_matrixSeries {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n))
    (k : Fin d → ℤ) : diagElem B (matrixSeries F) k = ∑' n : ℕ, diagElem B (F n) k :=
  diagElem_eq_of_toSeq (toSeq_tsum_diagElem hF hsum k)

private lemma finset_sum_memSobolev_and_norm {ι : Type*} (I : Finset ι) (hs : 0 ≤ s)
    (G : ι → (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (hG : ∀ i ∈ I, MemSobolev B s (G i)) :
    MemSobolev B s (∑ i ∈ I, G i) ∧
      (∀ k, diagElem B (∑ i ∈ I, G i) k = ∑ i ∈ I, diagElem B (G i) k) ∧
      sobolevNorm B s (∑ i ∈ I, G i) ≤ ∑ i ∈ I, sobolevNorm B s (G i) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨MemSobolev.zero hs, fun _ ↦ by simp, by simp⟩
  | @insert a I ha ih =>
    obtain ⟨hmemI, hdiagI, hnormI⟩ := ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    have ha_mem := hG a (Finset.mem_insert_self a I)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨ha_mem.add hmemI, fun k ↦ ?_, (sobolevNorm_add_le ha_mem hmemI).trans (by gcongr)⟩
    rw [Finset.sum_insert ha, diagElem_add ha_mem.memToeplitz hmemI.memToeplitz, hdiagI k]

private lemma tendsto_sum_finset_real {α : Type*} (K : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (hf : ∀ k ∈ K, Filter.Tendsto (f k) Filter.atTop (nhds (g k))) :
    Filter.Tendsto (fun N ↦ ∑ k ∈ K, f k N) Filter.atTop (nhds (∑ k ∈ K, g k)) := by
  classical
  induction K using Finset.induction with
  | empty => simp
  | @insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a K)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma finset_sum_sq_matrixSeries_le {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n))
    (K : Finset (Fin d → ℤ)) :
    ∑ k ∈ K, ‖diagElem B (matrixSeries F) k‖ ^ 2 * japaneseBracket k ^ (2 * s) ≤
      (∑' n : ℕ, sobolevNorm B s (F n)) ^ 2 := by
  have hlim := tendsto_sum_finset_real K
    (f := fun k N ↦ ‖∑ n ∈ Finset.range N, diagElem B (F n) k‖ ^ 2 * japaneseBracket k ^ (2 * s))
    (g := fun k ↦ ‖diagElem B (matrixSeries F) k‖ ^ 2 * japaneseBracket k ^ (2 * s))
    fun k _ ↦ by
      rw [diagElem_matrixSeries hF hsum k]
      exact (((continuous_norm.tendsto _).comp
        (summable_diagElem_of_summable_sobolevNorm hF hsum k).hasSum.tendsto_sum_nat).pow 2
        |>.mul_const (japaneseBracket k ^ (2 * s)))
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun N ↦ ?_)
  obtain ⟨hSN_mem, hSN_diag, hSN_norm⟩ := finset_sum_memSobolev_and_norm (B := B)
    (Finset.range N) (hF 0).nonneg F fun n _ ↦ hF n
  have hSN_le := hSN_norm.trans
    (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sobolevNorm_nonneg _ _) hsum)
  calc
    ∑ k ∈ K, ‖∑ n ∈ Finset.range N, diagElem B (F n) k‖ ^ 2 * japaneseBracket k ^ (2 * s)
        = ∑ k ∈ K, ‖diagElem B (∑ n ∈ Finset.range N, F n) k‖ ^ 2 * japaneseBracket k ^ (2 * s) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hSN_diag k]
    _ ≤ sobolevNorm B s (∑ n ∈ Finset.range N, F n) ^ 2 := by
      rw [sobolevNorm_sq]
      exact Summable.sum_le_tsum K (fun k _ ↦ sq_weight_nonneg _ s k) hSN_mem.summable
    _ ≤ (∑' n : ℕ, sobolevNorm B s (F n)) ^ 2 :=
      pow_le_pow_left₀ (sobolevNorm_nonneg _ _) hSN_le 2

/-- Completeness of `ℳ^s` under absolutely summable infinite series. -/
theorem memSobolev_matrixSeries {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n)) :
    MemSobolev B s (matrixSeries F) :=
  ⟨(hF 0).nonneg, memToeplitz_matrixSeries hF hsum,
    summable_of_sum_le (sq_weight_nonneg _ s) (finset_sum_sq_matrixSeries_le hF hsum)⟩

/-- Infinite triangle inequality `‖∑' n, F n‖_s ≤ ∑' n, ‖F n‖_s` on `ℳ^s`. -/
theorem sobolevNorm_matrixSeries_le {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n)) :
    sobolevNorm B s (matrixSeries F) ≤ ∑' n : ℕ, sobolevNorm B s (F n) := by
  refine le_of_sq_le_sq ?_ (tsum_nonneg fun _ ↦ sobolevNorm_nonneg _ _)
  rw [sobolevNorm_sq]
  exact Real.tsum_le_of_sum_le (sq_weight_nonneg _ s) (finset_sum_sq_matrixSeries_le hF hsum)

/-- Quantitative tail bound `‖matrixSeries F - ∑_{n < N} F n‖_s ≤ ∑' n, ‖F (N + n)‖_s`. -/
theorem sobolevNorm_matrixSeries_sub_sum_range_le {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n))
    (N : ℕ) : sobolevNorm B s (matrixSeries F - ∑ n ∈ Finset.range N, F n) ≤
      ∑' n : ℕ, sobolevNorm B s (F (N + n)) := by
  have htail_sum : Summable fun n : ℕ ↦ sobolevNorm B s (F (N + n)) :=
    ((summable_nat_add_iff N).mpr hsum).congr fun n ↦ by rw [add_comm]
  have htail_eq : matrixSeries F - ∑ n ∈ Finset.range N, F n =
      matrixSeries fun n ↦ F (N + n) := by
    ext i j
    have hsplit := (summable_entry_of_summable_sobolevNorm hF hsum i j).sum_add_tsum_nat_add N
    have hsum_apply : (∑ n ∈ Finset.range N, F n) i j = ∑ n ∈ Finset.range N, F n i j := by
      rw [Finset.sum_apply, Finset.sum_apply]
    have hshift : (∑' n : ℕ, F (n + N) i j) = ∑' n : ℕ, F (N + n) i j :=
      tsum_congr fun n ↦ by rw [add_comm]
    simp only [Pi.sub_apply, matrixSeries_apply, hsum_apply, ← hsplit, ← hshift]; ring
  rw [htail_eq]; exact sobolevNorm_matrixSeries_le (fun n ↦ hF (N + n)) htail_sum

/-- Partial sums of an absolutely `s`-Sobolev summable series converge in `sobolevNorm B s`. -/
theorem tendsto_sobolevNorm_matrixSeries_sub_sum_range {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hF : ∀ n, MemSobolev B s (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B s (F n)) :
    Filter.Tendsto (fun N : ℕ ↦ sobolevNorm B s (matrixSeries F - ∑ n ∈ Finset.range N, F n))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ sobolevNorm_nonneg _ _)
    (sobolevNorm_matrixSeries_sub_sum_range_le hF hsum) ?_
  have heq : (fun N : ℕ ↦ ∑' n : ℕ, sobolevNorm B s (F (N + n))) =
      fun N ↦ (∑' n : ℕ, sobolevNorm B s (F n)) - ∑ n ∈ Finset.range N, sobolevNorm B s (F n) := by
    ext N
    have hsplit := hsum.sum_add_tsum_nat_add N
    have hshift : (∑' n : ℕ, sobolevNorm B s (F (n + N))) =
        ∑' n : ℕ, sobolevNorm B s (F (N + n)) := tsum_congr fun n ↦ by rw [add_comm]
    linarith
  rw [heq, ← sub_self (∑' n : ℕ, sobolevNorm B s (F n))]
  exact tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat

theorem MemSobolevInf.memSobolev (hA : MemSobolevInf B A) (hs : 0 ≤ s) : MemSobolev B s A :=
  hA s hs

theorem MemSobolevInf.memToeplitz (hA : MemSobolevInf B A) : MemToeplitz B A :=
  (hA 0 le_rfl).memToeplitz

theorem MemSobolevInf.zero : MemSobolevInf B (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :=
  fun _ hs ↦ MemSobolev.zero hs

theorem MemSobolevInf.neg (hA : MemSobolevInf B A) : MemSobolevInf B (-A) :=
  fun r hr ↦ (hA r hr).neg

theorem MemSobolevInf.add (hA : MemSobolevInf B A) (hA' : MemSobolevInf B A') :
    MemSobolevInf B (A + A') := fun r hr ↦ (hA r hr).add (hA' r hr)

theorem MemSobolevInf.sub (hA : MemSobolevInf B A) (hA' : MemSobolevInf B A') :
    MemSobolevInf B (A - A') := fun r hr ↦ (hA r hr).sub (hA' r hr)

theorem MemSobolevInf.smul (c : ℂ) (hA : MemSobolevInf B A) : MemSobolevInf B (c • A) :=
  fun r hr ↦ (hA r hr).smul c

end SobolevAPI

/-! ### 5. Matrix constructors, diagonals, transpose, multiplication, and symmetry -/

/-- The infinite identity matrix `I_{i, j} = δ_{i, j}` on `Fin d → ℤ`. -/
def idMatrix (d : ℕ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun i j ↦ if i = j then 1 else 0

theorem idMatrix_def (d : ℕ) : idMatrix d = fun i j ↦ if i = j then (1 : ℂ) else 0 := rfl

@[simp, grind =] theorem idMatrix_apply (d : ℕ) (i j : Fin d → ℤ) :
    idMatrix d i j = if i = j then 1 else 0 := rfl

/-- The diagonal infinite matrix `diag_{i ∈ ℤ^d}(p_i)` associated to a sequence `p`. -/
def diagMatrix (p : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  fun i j ↦ if i = j then p i else 0

theorem diagMatrix_def (p : (Fin d → ℤ) → ℂ) :
    diagMatrix p = fun i j ↦ if i = j then p i else 0 := rfl

@[simp, grind =] theorem diagMatrix_apply (p : (Fin d → ℤ) → ℂ) (i j : Fin d → ℤ) :
    diagMatrix p i j = if i = j then p i else 0 := rfl

/-- Diagonal matrix `diag(toSeq b)` associated to an element `b ∈ B`. -/
def diagOfElem (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B] (b : B) :
    (Fin d → ℤ) → (Fin d → ℤ) → ℂ := diagMatrix (TransInvSeqBanachAlgebra.toSeq b)

theorem diagOfElem_def (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B] (b : B) :
    diagOfElem B b = diagMatrix (TransInvSeqBanachAlgebra.toSeq b) := rfl

@[simp, grind =] theorem diagOfElem_apply {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B] (b : B) (i j : Fin d → ℤ) :
    diagOfElem B b i j = if i = j then TransInvSeqBanachAlgebra.toSeq b i else 0 := rfl

/-- Main diagonal extraction `Ā = diag_{i ∈ ℤ^d}(A_{i, i})` of an infinite matrix `A`. -/
def mainDiag (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  diagMatrix fun i ↦ A i i

theorem mainDiag_def (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mainDiag A = diagMatrix fun i ↦ A i i := rfl

@[simp, grind =] theorem mainDiag_apply (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (i j : Fin d → ℤ) :
    mainDiag A i j = if i = j then A i i else 0 := rfl

/-- The diagonal smooth Toeplitz subspace `ℳ_0^∞ = {A ∈ ℳ^∞ : mainDiag A = A}`. -/
def MemDiagInf (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop := MemSobolevInf B A ∧ mainDiag A = A

theorem memDiagInf_def (B : Type*) [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [TransInvSeqBanachAlgebra d B] (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    MemDiagInf B A = (MemSobolevInf B A ∧ mainDiag A = A) := rfl

/-- Transpose `(A^t)_{i, j} = A_{j, i}` of an infinite matrix. -/
def transposeMatrix (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  fun i j ↦ A j i

theorem transposeMatrix_def (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    transposeMatrix A = fun i j ↦ A j i := rfl

@[simp, grind =] theorem transposeMatrix_apply (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (i j : Fin d → ℤ) : transposeMatrix A i j = A j i := rfl

@[simp, grind =] theorem transposeMatrix_transposeMatrix (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    transposeMatrix (transposeMatrix A) = A := rfl

/-- Infinite matrix product `(AC)_{i, j} = ∑' m, A_{i, m} C_{m, j}`. -/
noncomputable def mulMatrix (A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun i j ↦ ∑' m : Fin d → ℤ, A i m * C m j

theorem mulMatrix_def (A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix A C = fun i j ↦ ∑' m : Fin d → ℤ, A i m * C m j := rfl

theorem mulMatrix_apply (A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (i j : Fin d → ℤ) :
    mulMatrix A C i j = ∑' m : Fin d → ℤ, A i m * C m j := rfl

/-- Matrix commutator `[A, C] = AC - CA`. -/
noncomputable def commMatrix (A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    (Fin d → ℤ) → (Fin d → ℤ) → ℂ := mulMatrix A C - mulMatrix C A

theorem commMatrix_def (A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    commMatrix A C = mulMatrix A C - mulMatrix C A := rfl

theorem commMatrix_apply (A C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (i j : Fin d → ℤ) :
    commMatrix A C i j = mulMatrix A C i j - mulMatrix C A i j := rfl

/-- Real-valuedness predicate `(A_{i, j}).im = 0` on infinite matrices. -/
def IsRealMatrix (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop :=
  ∀ i j : Fin d → ℤ, (A i j).im = 0

theorem isRealMatrix_def (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    IsRealMatrix A = ∀ i j : Fin d → ℤ, (A i j).im = 0 := rfl

/-- Matrix symmetry predicate `A^t = A`. -/
def IsSymmMatrix (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) : Prop := transposeMatrix A = A

theorem isSymmMatrix_def (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    IsSymmMatrix A = (transposeMatrix A = A) := rfl

section MatrixOpsAPI

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B] {s : ℝ}
  {A A' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}

@[simp] theorem memToeplitz_diagOfElem (b : B) : MemToeplitz B (diagOfElem B b) := fun k ↦ by
  by_cases hk : k = 0
  · subst hk; exact ⟨b, fun i ↦ by simp⟩
  · exact ⟨0, fun i ↦ by
      have hne : i ≠ i - k := fun heq ↦ hk (by simpa using congrArg (i - ·) heq.symm)
      simp [hne]⟩

@[simp, grind =] theorem diagElem_diagOfElem (b : B) (k : Fin d → ℤ) :
    diagElem B (diagOfElem B b) k = if k = 0 then b else 0 := by
  by_cases hk : k = 0
  · subst hk; simpa using diagElem_eq_of_toSeq (B := B) fun i ↦ by simp
  · simpa only [hk, ↓reduceIte] using diagElem_eq_of_toSeq (B := B) (b := 0) fun i ↦ by
      have hne : i ≠ i - k := fun heq ↦ hk (by simpa using congrArg (i - ·) heq.symm)
      simp [hne]

theorem memSobolev_diagOfElem (hs : 0 ≤ s) (b : B) : MemSobolev B s (diagOfElem B b) :=
  ⟨hs, memToeplitz_diagOfElem b, summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
    simp [Finset.notMem_singleton.mp hk]⟩

theorem memSobolevInf_diagOfElem (b : B) : MemSobolevInf B (diagOfElem B b) :=
  fun _ hs ↦ memSobolev_diagOfElem hs b

@[simp, grind =] theorem sobolevNorm_diagOfElem (r : ℝ) (b : B) :
    sobolevNorm B r (diagOfElem B b) = ‖b‖ := by
  rw [sobolevNorm, tsum_eq_single 0]
  · simp [Real.sqrt_sq (norm_nonneg b)]
  · intro k hk; simp [hk]

theorem diagOfElem_one : diagOfElem B (1 : B) = idMatrix d := by ext i j; simp

@[simp] theorem memToeplitz_idMatrix : MemToeplitz B (idMatrix d) := by
  rw [← diagOfElem_one (B := B)]; exact memToeplitz_diagOfElem 1

@[simp, grind =] theorem diagElem_idMatrix (k : Fin d → ℤ) :
    diagElem B (idMatrix d) k = if k = 0 then 1 else 0 := by
  rw [← diagOfElem_one (B := B), diagElem_diagOfElem]

theorem memSobolev_idMatrix (hs : 0 ≤ s) : MemSobolev B s (idMatrix d) := by
  rw [← diagOfElem_one (B := B)]; exact memSobolev_diagOfElem hs 1

theorem memSobolevInf_idMatrix : MemSobolevInf B (idMatrix d) := by
  rw [← diagOfElem_one (B := B)]; exact memSobolevInf_diagOfElem 1

@[simp, grind =] theorem sobolevNorm_idMatrix (r : ℝ) : sobolevNorm B r (idMatrix d) = 1 := by
  rw [← diagOfElem_one (B := B), sobolevNorm_diagOfElem, norm_one]

theorem mainDiag_eq_diagOfElem (hA : MemToeplitz B A) :
    mainDiag A = diagOfElem B (diagElem B A 0) := by
  ext i j; by_cases hij : i = j
  · subst hij; simpa using (toSeq_diagElem_apply hA 0 i).symm
  · simp [hij]

@[simp, grind =] theorem diagElem_mainDiag (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    diagElem B (mainDiag C) k = if k = 0 then diagElem B C 0 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte]; exact diagElem_eq_of_diagSeq_eq (by ext i; simp)
  · simpa only [hk, ↓reduceIte] using diagElem_eq_of_toSeq (B := B) (b := 0) fun i ↦ by
      have hne : i ≠ i - k := fun heq ↦ hk (by simpa using congrArg (i - ·) heq.symm)
      simp [hne]

theorem memToeplitz_mainDiag (hA : MemToeplitz B A) : MemToeplitz B (mainDiag A) := by
  rw [mainDiag_eq_diagOfElem hA]; exact memToeplitz_diagOfElem _

theorem memSobolevInf_mainDiag (hA : MemToeplitz B A) : MemSobolevInf B (mainDiag A) := by
  rw [mainDiag_eq_diagOfElem hA]; exact memSobolevInf_diagOfElem _

theorem memSobolev_mainDiag (hA : MemSobolev B s A) : MemSobolev B s (mainDiag A) :=
  (memSobolevInf_mainDiag hA.memToeplitz) s hA.nonneg

@[simp, grind =] theorem sobolevNorm_mainDiag (r : ℝ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    sobolevNorm B r (mainDiag C) = ‖diagElem B C 0‖ := by
  rw [sobolevNorm, tsum_eq_single 0]
  · simp [Real.sqrt_sq (norm_nonneg _)]
  · intro k hk; simp [hk]

theorem sobolevNorm_mainDiag_le (hA : MemSobolev B s A) :
    sobolevNorm B s (mainDiag A) ≤ sobolevNorm B s A := by
  rw [sobolevNorm_mainDiag]; simpa using norm_diagElem_le_sobolevNorm hA 0

/-- Elements of `ℳ_0^∞` are precisely diagonal matrices `diagOfElem B b` for `b ∈ B`. -/
theorem memDiagInf_iff_exists_diagOfElem : MemDiagInf B A ↔ ∃ b : B, A = diagOfElem B b := by
  refine ⟨fun ⟨hinf, hdiag⟩ ↦ ⟨diagElem B A 0,
    hdiag.symm.trans (mainDiag_eq_diagOfElem hinf.memToeplitz)⟩, ?_⟩
  rintro ⟨b, rfl⟩
  exact ⟨memSobolevInf_diagOfElem b, by ext i j; by_cases hij : i = j <;> simp [hij]⟩

/-- Every matrix in `ℳ_0^∞` has constant `s`-Sobolev norm equal to its `0`-Sobolev norm. -/
theorem sobolevNorm_eq_of_memDiagInf (hA : MemDiagInf B A) (r : ℝ) :
    sobolevNorm B r A = sobolevNorm B 0 A := by
  rw [← hA.2, sobolevNorm_mainDiag, sobolevNorm_mainDiag]

/-- Formula `(A^t)_k = shift k (A_{-k})` for the diagonals of the transpose matrix. -/
@[simp, grind =] theorem diagElem_transposeMatrix (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    diagElem B (transposeMatrix C) k = TransInvSeqBanachAlgebra.shift k (diagElem B C (-k)) := by
  classical
  by_cases h : ∃ b : B, ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq b i = diagSeq C (-k) i
  · obtain ⟨b, hb⟩ := h; rw [diagElem_eq_of_toSeq hb]
    exact diagElem_eq_of_toSeq fun i ↦ by
      rw [toSeq_shift_apply, hb (i - k), diagSeq_apply, sub_neg_eq_add, sub_add_cancel,
        diagSeq_apply, transposeMatrix_apply]
  · have ht : ¬ ∃ b : B, ∀ i : Fin d → ℤ,
        TransInvSeqBanachAlgebra.toSeq b i = diagSeq (transposeMatrix C) k i := by
      rintro ⟨b, hb⟩; refine h ⟨TransInvSeqBanachAlgebra.shift (-k) b, fun i ↦ ?_⟩
      rw [toSeq_shift_apply, hb (i - (-k)), diagSeq_apply, transposeMatrix_apply,
        sub_neg_eq_add, add_sub_cancel_right, diagSeq_apply, sub_neg_eq_add]
    rw [diagElem, diagElem]; simp only [ht, h, ↓reduceDIte, map_zero]

@[simp, grind =] theorem memToeplitz_transposeMatrix_iff :
    MemToeplitz B (transposeMatrix A) ↔ MemToeplitz B A := by
  have hfwd : ∀ C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      MemToeplitz B C → MemToeplitz B (transposeMatrix C) := fun C hC k ↦
    ⟨TransInvSeqBanachAlgebra.shift k (diagElem B C (-k)), fun i ↦ by
      rw [toSeq_shift_apply, toSeq_diagElem_apply hC, diagSeq_apply, sub_neg_eq_add,
        sub_add_cancel, diagSeq_apply, transposeMatrix_apply]⟩
  exact ⟨fun h ↦ by simpa using hfwd (transposeMatrix A) h, hfwd A⟩

@[simp, grind =] theorem memSobolev_transposeMatrix_iff :
    MemSobolev B s (transposeMatrix A) ↔ MemSobolev B s A := by
  have hsum : (Summable fun k : Fin d → ℤ ↦
        ‖diagElem B (transposeMatrix A) k‖ ^ 2 * japaneseBracket k ^ (2 * s)) ↔
      Summable fun k : Fin d → ℤ ↦ ‖diagElem B A k‖ ^ 2 * japaneseBracket k ^ (2 * s) := by
    rw [← (Equiv.neg (Fin d → ℤ)).summable_iff]
    exact summable_congr fun k ↦ by simp [Equiv.neg_apply]
  exact and_congr_right fun _ ↦ and_congr memToeplitz_transposeMatrix_iff hsum

@[simp, grind =] theorem sobolevNorm_transposeMatrix (r : ℝ)
    (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    sobolevNorm B r (transposeMatrix C) = sobolevNorm B r C := by
  simp only [sobolevNorm]; congr 1; rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  exact tsum_congr fun k ↦ by simp [Equiv.neg_apply]

@[simp] theorem isSymmMatrix_diagOfElem (b : B) : IsSymmMatrix (diagOfElem B b) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end MatrixOpsAPI

section PureMatrixOps

variable {A A' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}

@[simp, grind =] theorem mulMatrix_diagMatrix_left (p : (Fin d → ℤ) → ℂ)
    (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix (diagMatrix p) C = fun i j ↦ p i * C i j := by
  ext i j; rw [mulMatrix_apply, tsum_eq_single i]
  · simp
  · intro m hm; simp [hm.symm]

@[simp, grind =] theorem mulMatrix_diagMatrix_right (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (p : (Fin d → ℤ) → ℂ) : mulMatrix C (diagMatrix p) = fun i j ↦ C i j * p j := by
  ext i j; rw [mulMatrix_apply, tsum_eq_single j]
  · simp
  · intro m hm; simp [hm]

@[simp, grind =] theorem mulMatrix_idMatrix_left (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix (idMatrix d) C = C := by
  have hid : idMatrix d = diagMatrix 1 := by ext i j; simp
  rw [hid, mulMatrix_diagMatrix_left]; ext i j; simp

@[simp, grind =] theorem mulMatrix_idMatrix_right (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix C (idMatrix d) = C := by
  have hid : idMatrix d = diagMatrix 1 := by ext i j; simp
  rw [hid, mulMatrix_diagMatrix_right]; ext i j; simp

@[simp, grind =] theorem commMatrix_diagMatrix_left (p : (Fin d → ℤ) → ℂ)
    (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (i j : Fin d → ℤ) :
    commMatrix (diagMatrix p) C i j = (p i - p j) * C i j := by
  rw [commMatrix_apply, mulMatrix_diagMatrix_left, mulMatrix_diagMatrix_right]; ring

@[simp, grind =] theorem commMatrix_diagMatrix_right (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (p : (Fin d → ℤ) → ℂ) (i j : Fin d → ℤ) :
    commMatrix C (diagMatrix p) i j = (p j - p i) * C i j := by
  rw [commMatrix_apply, mulMatrix_diagMatrix_left, mulMatrix_diagMatrix_right]; ring

@[simp] theorem isRealMatrix_zero : IsRealMatrix (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :=
  fun _ _ ↦ Complex.zero_im

@[simp] theorem isRealMatrix_idMatrix : IsRealMatrix (idMatrix d) := by
  intro i j; by_cases hij : i = j <;> simp [hij]

@[simp, grind =] theorem isRealMatrix_neg_iff : IsRealMatrix (-A) ↔ IsRealMatrix A :=
  ⟨fun h i j ↦ neg_eq_zero.mp (h i j), fun h i j ↦ by simp [h i j]⟩

theorem IsRealMatrix.add (hA : IsRealMatrix A) (hA' : IsRealMatrix A') : IsRealMatrix (A + A') :=
  fun i j ↦ by simp [hA i j, hA' i j]

theorem IsRealMatrix.sub (hA : IsRealMatrix A) (hA' : IsRealMatrix A') : IsRealMatrix (A - A') :=
  fun i j ↦ by simp [hA i j, hA' i j]

@[simp, grind =] theorem isRealMatrix_transposeMatrix_iff :
    IsRealMatrix (transposeMatrix A) ↔ IsRealMatrix A :=
  ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

theorem IsRealMatrix.mainDiag (hA : IsRealMatrix A) : IsRealMatrix (mainDiag A) := by
  intro i j; by_cases hij : i = j
  · subst hij; simp [hA i i]
  · simp [hij]

theorem isSymmMatrix_zero : IsSymmMatrix (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) := rfl
@[simp] theorem isSymmMatrix_idMatrix : IsSymmMatrix (idMatrix d) := by ext i j; simp [eq_comm]

@[simp] theorem isSymmMatrix_diagMatrix (p : (Fin d → ℤ) → ℂ) : IsSymmMatrix (diagMatrix p) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

@[simp] theorem isSymmMatrix_mainDiag (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    IsSymmMatrix (mainDiag C) := isSymmMatrix_diagMatrix _

@[simp, grind =] theorem isSymmMatrix_neg_iff : IsSymmMatrix (-A) ↔ IsSymmMatrix A :=
  ⟨fun h ↦ by ext i j; simpa using congrFun (congrFun h i) j,
    fun h ↦ by ext i j; exact congrArg Neg.neg (congrFun (congrFun h i) j)⟩

theorem IsSymmMatrix.add (hA : IsSymmMatrix A) (hA' : IsSymmMatrix A') : IsSymmMatrix (A + A') := by
  ext i j; exact congrArg₂ (· + ·) (congrFun (congrFun hA i) j) (congrFun (congrFun hA' i) j)

theorem IsSymmMatrix.sub (hA : IsSymmMatrix A) (hA' : IsSymmMatrix A') : IsSymmMatrix (A - A') := by
  ext i j; exact congrArg₂ (· - ·) (congrFun (congrFun hA i) j) (congrFun (congrFun hA' i) j)

theorem IsSymmMatrix.smul (c : ℂ) (hA : IsSymmMatrix A) : IsSymmMatrix (c • A) := by
  ext i j; exact congrArg (c • ·) (congrFun (congrFun hA i) j)

@[simp, grind =] theorem isSymmMatrix_transposeMatrix_iff :
    IsSymmMatrix (transposeMatrix A) ↔ IsSymmMatrix A :=
  ⟨fun h ↦ h.symm, fun h ↦ congrArg transposeMatrix h⟩

end PureMatrixOps

/-! ### 6. Smoothing operator `S_θ` and quantitative truncation bounds -/

/-- Band-truncation smoothing operator `(S_θ X)_{i, j} = X_{i, j}` if `‖i - j‖ ≤ θ`, else `0`. -/
noncomputable def smoothOp (θ : ℝ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun i j ↦ if ‖i - j‖ ≤ θ then X i j else 0

theorem smoothOp_def (θ : ℝ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    smoothOp θ X = fun i j ↦ if ‖i - j‖ ≤ θ then X i j else 0 := rfl

@[simp, grind =] theorem smoothOp_apply (θ : ℝ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (i j : Fin d → ℤ) : smoothOp θ X i j = if ‖i - j‖ ≤ θ then X i j else 0 := rfl

theorem IsRealMatrix.smoothOp (θ : ℝ) {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hX : IsRealMatrix X) :
    IsRealMatrix (smoothOp θ X) := by
  intro i j; by_cases hij : ‖i - j‖ ≤ θ <;> simp [hij, hX i j]

theorem IsSymmMatrix.smoothOp (θ : ℝ) {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hX : IsSymmMatrix X) :
    IsSymmMatrix (smoothOp θ X) := by
  ext i j
  have hji : X j i = X i j := congrFun (congrFun hX i) j
  simp [transposeMatrix_apply, smoothOp_apply, norm_sub_rev j i, hji]

section SmoothOpAPI

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B] {θ s s' : ℝ}
  {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}

theorem memToeplitz_smoothOp (θ : ℝ) (hX : MemToeplitz B X) : MemToeplitz B (smoothOp θ X) :=
  fun k ↦ by
    by_cases hk : ‖k‖ ≤ θ
    · exact ⟨diagElem B X k, fun i ↦ by simp [hk, toSeq_diagElem_apply hX]⟩
    · exact ⟨0, fun i ↦ by simp [hk]⟩

@[simp, grind =] theorem diagElem_smoothOp (θ : ℝ) (C : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) : diagElem B (smoothOp θ C) k = if ‖k‖ ≤ θ then diagElem B C k else 0 := by
  by_cases hk : ‖k‖ ≤ θ
  · simp only [hk, ↓reduceIte]; exact diagElem_eq_of_diagSeq_eq (by ext i; simp [hk])
  · simpa only [hk, ↓reduceIte] using diagElem_eq_of_toSeq (B := B) (b := 0) fun i ↦ by simp [hk]

/-- For every cutoff `θ : ℝ`, `smoothOp θ` maps `ℳ` into `ℳ^∞`. -/
theorem memSobolevInf_smoothOp (θ : ℝ) (hX : MemToeplitz B X) : MemSobolevInf B (smoothOp θ X) :=
  fun r hr ↦ ⟨hr, memToeplitz_smoothOp θ hX,
    summable_of_ne_finset_zero (s := (finite_norm_le θ).toFinset) fun k hk ↦ by
      have hk' : ¬ ‖k‖ ≤ θ := fun hle ↦ hk ((finite_norm_le θ).mem_toFinset.mpr hle)
      simp [hk']⟩

theorem memSobolev_sub_smoothOp (θ : ℝ) (hs : 0 ≤ s) (hss : s ≤ s') (hX : MemSobolev B s' X) :
    MemSobolev B s (X - smoothOp θ X) :=
  (hX.mono hs hss).sub ((memSobolevInf_smoothOp θ hX.memToeplitz) s hs)

/-- Sharp all-`θ` smoothing norm estimate: `‖S_θ X‖_s ≤ (max 1 θ) ^ (s - s') * ‖X‖_{s'}`. -/
theorem sobolevNorm_smoothOp_le_max (θ : ℝ) (hss : s' ≤ s) (hX : MemSobolev B s' X) :
    sobolevNorm B s (smoothOp θ X) ≤ (max 1 θ) ^ (s - s') * sobolevNorm B s' X := by
  have hm0 : 0 ≤ max 1 θ := le_trans zero_le_one (le_max_left 1 θ)
  refine sobolevNorm_le_of_pointwise_sq (Real.rpow_nonneg hm0 _) hX fun k ↦ ?_
  by_cases hk : ‖k‖ ≤ θ
  · simp only [diagElem_smoothOp, hk, ↓reduceIte]
    have hexp : japaneseBracket k ^ (2 * s) ≤
        japaneseBracket k ^ (2 * s') * ((max 1 θ) ^ (s - s')) ^ 2 := by
      rw [show 2 * s = 2 * s' + 2 * (s - s') by ring, Real.rpow_add (japaneseBracket_pos k),
        ← Real.rpow_natCast ((max 1 θ) ^ (s - s')) 2, ← Real.rpow_mul hm0,
        show (s - s') * (2 : ℕ) = 2 * (s - s') by push_cast; ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (japaneseBracket_nonneg k) (max_le_max_left 1 hk) (by linarith))
        (Real.rpow_nonneg (japaneseBracket_nonneg k) _)
    linarith [mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖diagElem B X k‖)]
  · simp only [diagElem_smoothOp, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (sq_nonneg _) (sq_weight_nonneg X s' k)

/-- High-regularity smoothing bound (`1 ≤ θ`, `s' ≤ s`): `‖S_θ X‖_s ≤ θ ^ (s - s') * ‖X‖_{s'}`. -/
theorem sobolevNorm_smoothOp_le (hθ : 1 ≤ θ) (hss : s' ≤ s) (hX : MemSobolev B s' X) :
    sobolevNorm B s (smoothOp θ X) ≤ θ ^ (s - s') * sobolevNorm B s' X := by
  simpa only [max_eq_right hθ] using sobolevNorm_smoothOp_le_max θ hss hX

/-- Tail truncation bound (`0 < θ`, `s ≤ s'`): `‖X - S_θ X‖_s ≤ θ ^ (s - s') * ‖X‖_{s'}`. -/
theorem sobolevNorm_sub_smoothOp_le (hθ : 0 < θ) (hss : s ≤ s') (hX : MemSobolev B s' X) :
    sobolevNorm B s (X - smoothOp θ X) ≤ θ ^ (s - s') * sobolevNorm B s' X := by
  refine sobolevNorm_le_of_pointwise_sq (Real.rpow_nonneg hθ.le _) hX fun k ↦ ?_
  rw [diagElem_sub hX.memToeplitz (memToeplitz_smoothOp θ hX.memToeplitz), diagElem_smoothOp]
  by_cases hk : ‖k‖ ≤ θ
  · simp only [hk, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (sq_nonneg _) (sq_weight_nonneg X s' k)
  · simp only [hk, ↓reduceIte, sub_zero]; push Not at hk
    have hexp : japaneseBracket k ^ (2 * s) ≤
        japaneseBracket k ^ (2 * s') * (θ ^ (s - s')) ^ 2 := by
      rw [show 2 * s = 2 * s' + 2 * (s - s') by ring, Real.rpow_add (japaneseBracket_pos k),
        ← Real.rpow_natCast (θ ^ (s - s')) 2, ← Real.rpow_mul hθ.le,
        show (s - s') * (2 : ℕ) = 2 * (s - s') by push_cast; ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hθ (hk.le.trans (norm_le_japaneseBracket k)) (by linarith))
        (Real.rpow_nonneg (japaneseBracket_nonneg k) _)
    linarith [mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖diagElem B X k‖)]

end SmoothOpAPI

/-! ### 7. Source-erratum counterexample and `[Nontrivial]` separation witnesses -/

/-- Counterexample to the unguarded `θ ^ (s - s')` smoothing bound when `0 < θ < 1`: for `d = 1`,
`B = ((Fin 1 → ℤ) →ᵇ ℂ)`, `θ = 1 / 2`, `X = idMatrix 1`, `s' = 0`, and `s = 1`, all hypotheses
hold, yet `‖S_θ X‖_s = 1 > 1 / 2 = θ ^ (s - s') * ‖X‖_{s'}`. -/
theorem not_sobolevNorm_smoothOp_le_half :
    0 < (1 / 2 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ (1 : ℝ) ∧
      MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 0 (idMatrix 1) ∧
      ¬ sobolevNorm ((Fin 1 → ℤ) →ᵇ ℂ) 1 (smoothOp (1 / 2) (idMatrix 1)) ≤
          (1 / 2 : ℝ) ^ ((1 : ℝ) - 0) * sobolevNorm ((Fin 1 → ℤ) →ᵇ ℂ) 0 (idMatrix 1) := by
  refine ⟨by norm_num, le_rfl, zero_le_one, memSobolev_idMatrix le_rfl, ?_⟩
  have hsmooth : smoothOp (1 / 2) (idMatrix 1) = idMatrix 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsmooth, sobolevNorm_idMatrix, sobolevNorm_idMatrix]; norm_num

/-- `[Nontrivial]` separation witnesses on `Fin 1 → ℤ`: `idMatrix 1` lies in `ℳ^0` and is real
symmetric, `diagMatrix (i ↦ i 0)` fails `MemToeplitz`, the all-ones matrix lies in `MemToeplitz`
but fails `MemSobolev`, `I • idMatrix 1` is not real, and an off-diagonal entry is real but not
symmetric. -/
theorem exists_matrix_predicate_witnesses_fin1 :
    (∃ A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
      MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 0 A ∧ IsRealMatrix A ∧ IsSymmMatrix A) ∧
    (∃ A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ, ¬ MemToeplitz ((Fin 1 → ℤ) →ᵇ ℂ) A) ∧
    (∃ A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ,
      MemToeplitz ((Fin 1 → ℤ) →ᵇ ℂ) A ∧ ¬ MemSobolev ((Fin 1 → ℤ) →ᵇ ℂ) 0 A) ∧
    (∃ A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ, ¬ IsRealMatrix A) ∧
    (∃ A : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ, IsRealMatrix A ∧ ¬ IsSymmMatrix A) := by
  refine ⟨⟨idMatrix 1, memSobolev_idMatrix le_rfl, isRealMatrix_idMatrix,
    isSymmMatrix_idMatrix⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨diagMatrix fun i : Fin 1 → ℤ ↦ (i 0 : ℂ), fun hT ↦ ?_⟩
    obtain ⟨b, hb⟩ := hT 0
    let idx : Fin 1 → ℤ := fun _ ↦ (⌊‖b‖⌋₊ + 1 : ℤ)
    have hval : b idx = ((⌊‖b‖⌋₊ + 1 : ℤ) : ℂ) := by simpa [idx] using hb idx
    have hle : ‖b idx‖ ≤ ‖b‖ := b.norm_coe_le_norm idx
    rw [hval, Complex.norm_intCast] at hle
    have hcast : ((⌊‖b‖⌋₊ : ℝ) + 1) ≤ ‖b‖ := by exact_mod_cast hle
    linarith [Nat.lt_floor_add_one ‖b‖]
  · let ones : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℂ := fun _ _ ↦ 1
    refine ⟨ones, fun _ ↦ ⟨1, fun _ ↦ rfl⟩, fun hS ↦ ?_⟩
    have hdiag : ∀ k, diagElem ((Fin 1 → ℤ) →ᵇ ℂ) ones k = 1 :=
      fun _ ↦ diagElem_eq_of_toSeq fun _ ↦ rfl
    have hsum := hS.summable
    simp only [hdiag, norm_one, one_pow, mul_zero, Real.rpow_zero, mul_one] at hsum
    have _ : Infinite (Fin 1 → ℤ) :=
      Infinite.of_injective (fun n : ℤ ↦ fun _ : Fin 1 ↦ n) fun _ _ hmn ↦ congrFun hmn 0
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hsum.tendsto_cofinite_zero tendsto_const_nhds
    norm_num at h01
  · exact ⟨Complex.I • idMatrix 1, fun hR ↦ by simpa using hR 0 0⟩
  · refine ⟨fun i j : Fin 1 → ℤ ↦ if i 0 = 0 ∧ j 0 = 1 then 1 else 0,
      fun i j ↦ by by_cases h : i 0 = 0 ∧ j 0 = 1 <;> simp [h], fun hS ↦ ?_⟩
    simpa using congrFun (congrFun hS 0) (fun _ ↦ 1)

end SobolevSpace

end Papers.arxiv_2201_07405
end

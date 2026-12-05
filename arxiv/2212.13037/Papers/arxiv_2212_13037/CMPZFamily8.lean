module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037v1,
   https://arxiv.org/abs/2212.13037v1, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.CMPZFamily8Equiv

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2212_13037.CMMZPrelims

/-!
# Section 4 ($m = 4$): Automorphism Group of the Degree-8 CMPZ Linear Set (Repaired Theorem 4.10)

Formalization of the repaired automorphism group theorem (Theorem 4.10, `main.tex` lines 1134--1214)
for the $m = 4$ CMPZ map $f(x) = x^q + \theta x^{q^5}$ (`cmpzMap F 1 4 _ θ`, $\theta \neq 0$)
over a degree-8 finite field extension `E / F`. Re-exports `cmpz8_pglEquiv_iff` and
`cmpz8_galPglEquiv_iff` (Theorem 4.9) from `CMPZFamily8Equiv`.

## Main declarations

* `Papers.arxiv_2212_13037.cmpz8DiagAutSet`,
  `Papers.arxiv_2212_13037.cmpz8AntiDiagAutSet`,
  `Papers.arxiv_2212_13037.cmpz8NormOneOffDiagAutSet`.
* `Papers.arxiv_2212_13037.cmpz8_autGroup_eq_union_of_norm_ne_one`
  (Theorem 4.10, $N_{q^8/q^4}(\theta) \neq 1$).
* `Papers.arxiv_2212_13037.cmpz8_autGroup_eq_union_of_norm_eq_one`
  (repaired Theorem 4.10, $N_{q^8/q^4}(\theta) = 1$).
* `Papers.arxiv_2212_13037.cmpz8NormOneOffDiagAutSet_nonempty`,
  `Papers.arxiv_2212_13037.disjoint_cmpz8DiagAutSet_cmpz8NormOneOffDiagAutSet`,
  `Papers.arxiv_2212_13037.disjoint_cmpz8DiagAutSet_cmpz8AntiDiagAutSet`, and
  `Papers.arxiv_2212_13037.cmpz8AntiDiagAutSet_eq_empty_of_norm_eq_one`.

## Source correspondence

* `main.tex` lines 1134--1214: Theorem 4.10.

## Formalization notes

* `main.tex` lines 1138--1141 (Theorem 4.10): asserts $\mathrm{Aut}(L_f) = \mathcal{D}$ when
  $N_{q^8/q^4}(\theta) = 1$, omitting the nonempty off-diagonal family $\mathcal{C}'$
  (`cmpz8NormOneOffDiagAutSet F θ`) of matrices $\left(\begin{smallmatrix} a & 1 \\ 0 & d
  \end{smallmatrix}\right)\tau$ with $a^{q^5 - q} = -(\tau \theta)^{1 + q^5}$ and
  $d^{q^3 + q^2 + q + 1} = a^{q^3 + q^2 + q + 1} (\theta / \tau \theta)^{q^3}$.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators LinearAlgebra.Projectivization

/-! ### 1. Automorphism Subsets $\mathcal{D}, \mathcal{C}, \mathcal{C}'$ for `th:Aut_8` -/

section AutSetDefs

section NormAutSets

variable (F : Type*) {E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]

/-- Diagonal automorphism subset $\mathcal{D}$ of $\mathrm{P\Gamma L}(2, E)$ for the
degree-8 CMPZ map $x \mapsto x^q + \theta x^{q^5}$ (`main.tex` line 1143). -/
@[expose]
def cmpz8DiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (d : E) (τ : RingAut E) (hd : d ≠ 0),
    restrictFrobeniusPowRingAut (F := F) 4 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) =
      Algebra.norm (IntermediateField.frobeniusPow F E 4) θ ∧
    d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) = (θ / τ θ) ^ (Nat.card F ^ 3) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd), τ⟩}

/-- Membership characterization of `cmpz8DiagAutSet`. -/
@[simp]
theorem mem_cmpz8DiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz8DiagAutSet F θ ↔
      ∃ (d : E) (τ : RingAut E) (hd : d ≠ 0),
        restrictFrobeniusPowRingAut (F := F) 4 τ
            (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) =
          Algebra.norm (IntermediateField.frobeniusPow F E 4) θ ∧
        d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) = (θ / τ θ) ^ (Nat.card F ^ 3) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by simpa using hd), τ⟩ :=
  Iff.rfl

/-- Anti-diagonal automorphism subset $\mathcal{C}$ of $\mathrm{P\Gamma L}(2, E)$ for the
degree-8 CMPZ map when $N_{q^8/q^4}(\theta) \neq 1$ (`main.tex` line 1149). -/
@[expose]
def cmpz8AntiDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (c : E) (τ : RingAut E) (hc : c ≠ 0),
    restrictFrobeniusPowRingAut (F := F) 4 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) =
      Algebra.norm (IntermediateField.frobeniusPow F E 4) θ ∧
    (c / (1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7))) ^
        (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      θ ^ (Nat.card F ^ 3) / (-((τ θ) ^ (Nat.card F ^ 7))) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc), τ⟩}

/-- Membership characterization of `cmpz8AntiDiagAutSet`. -/
@[simp]
theorem mem_cmpz8AntiDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz8AntiDiagAutSet F θ ↔
      ∃ (c : E) (τ : RingAut E) (hc : c ≠ 0),
        restrictFrobeniusPowRingAut (F := F) 4 τ
            (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) =
          Algebra.norm (IntermediateField.frobeniusPow F E 4) θ ∧
        (c / (1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7))) ^
            (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
          θ ^ (Nat.card F ^ 3) / (-((τ θ) ^ (Nat.card F ^ 7))) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc), τ⟩ :=
  Iff.rfl

end NormAutSets

section NormOneAutSet

variable (F : Type*) {E : Type*} [Field E]

/-- Off-diagonal automorphism family $\mathcal{C}'$ of $\mathrm{P\Gamma L}(2, E)$ when
$N_{q^8/q^4}(\theta) = 1$ (repairing `th:Aut_8` at norm $1$): matrices
$\left(\begin{smallmatrix} a & 1 \\ 0 & d \end{smallmatrix}\right)\tau$ satisfying
$a^{q^5 - q} = -(\tau \theta)^{1 + q^5}$ and
$d^{q^3 + q^2 + q + 1} = a^{q^3 + q^2 + q + 1} (\theta / \tau \theta)^{q^3}$. -/
@[expose]
def cmpz8NormOneOffDiagAutSet (θ : E) : Set (Matrix.ProjectiveGammaLinearGroup 2 E) :=
  {g | ∃ (a d : E) (τ : RingAut E) (ha : a ≠ 0) (hd : d ≠ 0),
    a ^ (Nat.card F ^ 5 - Nat.card F) = -((τ θ) ^ (1 + Nat.card F ^ 5)) ∧
    d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      a ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) * (θ / τ θ) ^ (Nat.card F ^ 3) ∧
    g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of a 1 0 d (by simp [ha, hd]), τ⟩}

/-- Membership characterization of `cmpz8NormOneOffDiagAutSet`. -/
@[simp]
theorem mem_cmpz8NormOneOffDiagAutSet_iff (θ : E) (g : Matrix.ProjectiveGammaLinearGroup 2 E) :
    g ∈ cmpz8NormOneOffDiagAutSet F θ ↔
      ∃ (a d : E) (τ : RingAut E) (ha : a ≠ 0) (hd : d ≠ 0),
        a ^ (Nat.card F ^ 5 - Nat.card F) = -((τ θ) ^ (1 + Nat.card F ^ 5)) ∧
        d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
          a ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) *
            (θ / τ θ) ^ (Nat.card F ^ 3) ∧
        g = Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of a 1 0 d (by simp [ha, hd]), τ⟩ :=
  Iff.rfl

end NormOneAutSet

section DisjointProps

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]

/-- Disjointness of `cmpz8DiagAutSet F θ` and `cmpz8NormOneOffDiagAutSet F θ`. -/
theorem disjoint_cmpz8DiagAutSet_cmpz8NormOneOffDiagAutSet (θ : E) :
    Disjoint (cmpz8DiagAutSet F θ) (cmpz8NormOneOffDiagAutSet F θ) := by
  rw [Set.disjoint_left]
  rintro g ⟨d₁, τ₁, hd₁, _, _, rfl⟩ ⟨a, d₂, τ₂, ha, hd₂, _, _, hg⟩
  obtain ⟨_, u, hu⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hg
  have h01 := congrArg (fun M : GL (Fin 2) E ↦ M.val 0 1) hu
  simp only [gl2Of_val_zero_one, smul_gl2_val, mul_one] at h01
  exact u.ne_zero h01.symm

/-- Disjointness of `cmpz8DiagAutSet F θ` and `cmpz8AntiDiagAutSet F θ`. -/
theorem disjoint_cmpz8DiagAutSet_cmpz8AntiDiagAutSet (θ : E) :
    Disjoint (cmpz8DiagAutSet F θ) (cmpz8AntiDiagAutSet F θ) := by
  rw [Set.disjoint_left]
  rintro g ⟨d₁, τ₁, hd₁, _, _, rfl⟩ ⟨c, τ₂, hc, _, _, hg⟩
  obtain ⟨_, u, hu⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp hg
  have h01 := congrArg (fun M : GL (Fin 2) E ↦ M.val 0 1) hu
  simp only [gl2Of_val_zero_one, smul_gl2_val, mul_one] at h01
  exact u.ne_zero h01.symm

end DisjointProps

section NormSetProps

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [Finite E]

/-- When $\theta \neq 0$ and $N_{q^8/q^4}(\theta) = 1$, `cmpz8AntiDiagAutSet F θ` is empty. -/
theorem cmpz8AntiDiagAutSet_eq_empty_of_norm_eq_one (hn : Module.finrank F E = 8)
    {θ : E} (hθ : θ ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ = 1) :
    cmpz8AntiDiagAutSet F θ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro g ⟨c, τ, _, _, hc_pow, rfl⟩
  have hτθ : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hNτθ : (τ θ) ^ (Nat.card F ^ 4 + 1) = 1 :=
    (cmpz8_norm_tau_eq_one_iff hn τ θ).mpr hNθ
  have hw0 : 1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7) = 0 :=
    cmpz8_norm_frobenius_one_sub_pow_ne_zero.mpr hNτθ
  rw [hw0, div_zero, zero_pow (by positivity)] at hc_pow
  exact div_ne_zero (pow_ne_zero _ hθ) (neg_ne_zero.mpr (pow_ne_zero _ hτθ)) hc_pow.symm

/-- When $\theta \neq 0$ and $N_{q^8/q^4}(\theta) = 1$, `cmpz8NormOneOffDiagAutSet F θ` is
nonempty. -/
theorem cmpz8NormOneOffDiagAutSet_nonempty (hn : Module.finrank F E = 8)
    {θ : E} (hθ : θ ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ = 1) :
    (cmpz8NormOneOffDiagAutSet F θ).Nonempty := by
  set q := Nat.card F
  have hq1 : 1 ≤ q := Finite.card_pos
  have hθ_pow : θ ^ (q ^ 4 + 1) = 1 := by
    rw [← algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn, hNθ, map_one]
  have hrhs_pow : (-(θ ^ (1 + q ^ 5))) ^ (q ^ 4 + 1) = 1 := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_natCard_pow_add_one (F := F) 4, one_mul,
      ← pow_mul, mul_comm (1 + q ^ 5), pow_mul, hθ_pow, one_pow]
  obtain ⟨u, hu⟩ := (pow_add_one_eq_one_iff_exists_units_pow_sub_one (F := F)
    (m := 4) (by omega) hn (-(θ ^ (1 + q ^ 5)))).mp hrhs_pow
  let a : E := (u : E) ^ (q ^ 7)
  have ha0 : a ≠ 0 := pow_ne_zero _ u.ne_zero
  have ha_pow : a ^ (q ^ 5 - q) = -(θ ^ (1 + q ^ 5)) := by
    have hexp : q ^ 5 - q = q * (q ^ 4 - 1) := by
      zify [hq1, Nat.one_le_pow 4 q hq1, show q ≤ q ^ 5 from Nat.le_self_pow (by omega) q]; ring
    have haq : a ^ q = (u : E) := by
      dsimp [a]
      rw [← pow_mul, ← pow_succ, show 7 + 1 = 8 by norm_num, ← hn, pow_natCard_pow_finrank]
    rw [hexp, pow_mul, haq, hu]
  refine ⟨_, a, a, 1, ha0, ha0, ?_, ?_, rfl⟩
  · simpa using ha_pow
  · simp [div_self hθ]

end NormSetProps

end AutSetDefs

/-! ### 2. Complete Characterization of $\mathrm{Aut}(L_f)$ (`th:Aut_8`) -/

section FrobLocalHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma qFrob_pow_add {t : ℕ} (x y : E) :
    (x + y) ^ (Nat.card F ^ t) = x ^ (Nat.card F ^ t) + y ^ (Nat.card F ^ t) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_add,
    Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]

private lemma qFrob_pow_sub {t : ℕ} (x y : E) :
    (x - y) ^ (Nat.card F ^ t) = x ^ (Nat.card F ^ t) - y ^ (Nat.card F ^ t) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_sub,
    Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]

private lemma qFrob_add (x y : E) :
    (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
  rw [← Projectivization.qFrob_apply F E (x + y), map_add,
    Projectivization.qFrob_apply, Projectivization.qFrob_apply]

private lemma qFrob_sub (x y : E) :
    (x - y) ^ Nat.card F = x ^ Nat.card F - y ^ Nat.card F := by
  rw [← Projectivization.qFrob_apply F E (x - y), map_sub,
    Projectivization.qFrob_apply, Projectivization.qFrob_apply]

private lemma neg_qFrob (x : E) : (-x) ^ Nat.card F = -(x ^ Nat.card F) := by
  rw [← Projectivization.qFrob_apply F E (-x), map_neg, Projectivization.qFrob_apply]

private lemma neg_qFrob_pow' {t : ℕ} (x : E) :
    (-x) ^ (Nat.card F ^ t) = -(x ^ (Nat.card F ^ t)) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_neg, Projectivization.qFrob_pow_apply]

end FrobLocalHelpers

section MainAut8

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [Finite E]

private lemma cmpz8_case1_necessity (hn : Module.finrank F E = 8)
    {θ : E} (hθ : θ ≠ 0) {M : GL (Fin 2) E} (ha : M.val 0 0 = 1) (hb : M.val 0 1 = 0)
    (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) θ)) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈ cmpz8DiagAutSet F θ := by
  set c := M.val 1 0
  set d := M.val 1 1
  have hd0 : d ≠ 0 := by
    have hdet := gl2_det_ne_zero M
    simpa [ha, hb] using hdet
  have hL : qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (c • (LinearMap.id : E →ₗ[F] E) + d • cmpzMap F 1 4 (by omega) (τ θ)) := by
    rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap4] at hact
    rw [qLinearSet_eq_iff_slopeSet_eq, ← hact.2]
    ext z
    simp only [Set.mem_ofPred_eq, mem_slopeSet_iff, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, ha, hb, one_mul, zero_mul, add_zero]
    rfl
  have hc0 : c = 0 := by
    have h0 := coeff_zero_eq_of_qLinearSet_eq hL
    rw [qCoeffs_cmpzMap, qCoeffs_add_smul_id, qCoeffs_cmpzMap] at h0
    simpa using h0.symm
  rw [hc0, zero_smul, zero_add] at hL
  obtain ⟨hd1, _, hnormE⟩ := cmpz8_coeff_d_eq_of_qLinearSet_eq_smul hn hd0 hL
  have hτθ : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hnormK : restrictFrobeniusPowRingAut (F := F) 4 τ
      (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) =
      Algebra.norm (IntermediateField.frobeniusPow F E 4) θ := by
    rw [← ringAut_algebraNorm_frobeniusPow4 hn τ θ]
    apply (IntermediateField.frobeniusPow F E 4).subtype.injective
    change algebraMap (IntermediateField.frobeniusPow F E 4) E (Algebra.norm _ (τ θ)) =
      algebraMap (IntermediateField.frobeniusPow F E 4) E (Algebra.norm _ θ)
    rw [algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn]
    exact hnormE.symm
  have hd_pow : d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      (θ / τ θ) ^ (Nat.card F ^ 3) := by
    rw [div_pow, eq_div_iff (pow_ne_zero _ hτθ)]
    exact hd1
  refine ⟨d, τ, hd0, hnormK, hd_pow, ?_⟩
  congr 1
  refine SemidirectProduct.ext (Units.ext ?_) rfl
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa [c] using hc0
  · simp [d]

private lemma cmpz8_case1_sufficiency (hn : Module.finrank F E = 8) {θ d : E} (hθ : θ ≠ 0)
    (hd0 : d ≠ 0) (τ : RingAut E)
    (hnorm : restrictFrobeniusPowRingAut (F := F) 4 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) =
      Algebra.norm (IntermediateField.frobeniusPow F E 4) θ)
    (hd_pow : d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      (θ / τ θ) ^ (Nat.card F ^ 3)) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of 1 0 0 d (by simpa using hd0), τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) θ) := by
  have hτθ : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hnormE : θ ^ (Nat.card F ^ 4 + 1) = (τ θ) ^ (Nat.card F ^ 4 + 1) := by
    rw [← algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      ← algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      ringAut_algebraNorm_frobeniusPow4 hn τ θ, hnorm]
  exact cmpz8_diag_pglAct_eq hn hd0 τ
    (cmpz8_qLinearSet_eq_smul_of_pow hn hd0 hτθ hnormE hd_pow)

private lemma cmpz8_case2_norm_ne_one_necessity (hn : Module.finrank F E = 8)
    {θ : E} (hθ : θ ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ ≠ 1)
    {M : GL (Fin 2) E} (hb : M.val 0 1 = 1) (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) θ)) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈ cmpz8AntiDiagAutSet F θ := by
  have hzero := cmpz_pgl_offdiag_zero_of_norm_ne_one (m := 4) (by omega) hn
    (by omega) (by omega) (Nat.coprime_one_left 4) (by omega) (by omega)
    (Nat.coprime_one_left 4) M τ hNθ hb hact
  set c := M.val 1 0
  have hc0 : c ≠ 0 := by
    have hdet := gl2_det_ne_zero M
    simpa [hzero.1, hzero.2, hb] using hdet
  have hM : M = gl2Of 0 1 c 0 (by simpa using hc0) :=
    Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [hzero.1, hzero.2, hb, c])
  have hNτθ : (τ θ) ^ (Nat.card F ^ 4 + 1) ≠ 1 :=
    mt (cmpz8_norm_tau_eq_one_iff hn τ θ).mp hNθ
  have hw : 1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7) ≠ 0 :=
    mt cmpz8_norm_frobenius_one_sub_pow_ne_zero.mp hNτθ
  rw [hM, cmpz8_antidiag_pglAct_eq hn hc0 τ hw] at hact
  set c_hat := c / (1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7))
  have hc_hat0 : c_hat ≠ 0 := div_ne_zero hc0 hw
  obtain ⟨hc1, _, hnormE⟩ := cmpz8_coeff_d_eq_of_qLinearSet_eq_smul hn hc_hat0 hact.symm
  obtain ⟨hθ''_pow, hθ''_norm⟩ := cmpz8_theta_adj_props hn (τ θ)
  have hτθ : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hnormK : restrictFrobeniusPowRingAut (F := F) 4 τ
      (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) =
      Algebra.norm (IntermediateField.frobeniusPow F E 4) θ := by
    rw [← ringAut_algebraNorm_frobeniusPow4 hn τ θ]
    apply (IntermediateField.frobeniusPow F E 4).subtype.injective
    change algebraMap (IntermediateField.frobeniusPow F E 4) E (Algebra.norm _ (τ θ)) =
      algebraMap (IntermediateField.frobeniusPow F E 4) E (Algebra.norm _ θ)
    rw [algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn, ← hθ''_norm]
    exact hnormE.symm
  have hc_pow : c_hat ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      θ ^ (Nat.card F ^ 3) / (-((τ θ) ^ (Nat.card F ^ 7))) := by
    rw [hθ''_pow] at hc1
    rw [eq_div_iff (neg_ne_zero.mpr (pow_ne_zero _ hτθ))]
    exact hc1
  exact ⟨c, τ, hc0, hnormK, hc_pow, hM ▸ rfl⟩

private lemma cmpz8_case2_norm_ne_one_sufficiency (hn : Module.finrank F E = 8)
    {θ c : E} (hθ : θ ≠ 0) (hc0 : c ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ ≠ 1) (τ : RingAut E)
    (hnorm : restrictFrobeniusPowRingAut (F := F) 4 τ
        (Algebra.norm (IntermediateField.frobeniusPow F E 4) θ) =
      Algebra.norm (IntermediateField.frobeniusPow F E 4) θ)
    (hc_pow : (c / (1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7))) ^
        (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      θ ^ (Nat.card F ^ 3) / (-((τ θ) ^ (Nat.card F ^ 7)))) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of 0 1 c 0 (by simpa using hc0), τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) θ) := by
  have hNτθ : (τ θ) ^ (Nat.card F ^ 4 + 1) ≠ 1 :=
    mt (cmpz8_norm_tau_eq_one_iff hn τ θ).mp hNθ
  have hw : 1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7) ≠ 0 :=
    mt cmpz8_norm_frobenius_one_sub_pow_ne_zero.mp hNτθ
  rw [cmpz8_antidiag_pglAct_eq hn hc0 τ hw]
  set c_hat := c / (1 - (τ θ) ^ (Nat.card F ^ 3 + Nat.card F ^ 7))
  set θ'' := (-((τ θ) ^ (Nat.card F ^ 7))) ^ (Nat.card F ^ 5)
  have hc_hat0 : c_hat ≠ 0 := div_ne_zero hc0 hw
  have hτθ : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hθ''0 : θ'' ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hτθ))
  obtain ⟨hθ''_pow, hθ''_norm⟩ := cmpz8_theta_adj_props hn (τ θ)
  have hnormE : θ ^ (Nat.card F ^ 4 + 1) = θ'' ^ (Nat.card F ^ 4 + 1) := by
    rw [hθ''_norm, ← algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      ← algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn,
      ringAut_algebraNorm_frobeniusPow4 hn τ θ, hnorm]
  have hc_pow' : c_hat ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      (θ / θ'') ^ (Nat.card F ^ 3) := by
    rw [hc_pow, div_pow, hθ''_pow]
  exact (cmpz8_qLinearSet_eq_smul_of_pow hn hc_hat0 hθ''0 hnormE hc_pow').symm

private lemma cmpz8_normOne_offdiag_a_ne_zero (hn : Module.finrank F E = 8)
    {θ : E} (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ = 1)
    {M : GL (Fin 2) E} (hb : M.val 0 1 = 1) (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) θ)) :
    M.val 0 0 ≠ 0 := by
  intro ha0
  rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap4] at hact
  have hNτθ : (τ θ) ^ (Nat.card F ^ 4 + 1) = 1 :=
    (cmpz8_norm_tau_eq_one_iff hn τ θ).mpr hNθ
  obtain ⟨y, hy0, hy_ker⟩ := cmpz8_exists_ker_ne_zero_of_norm_eq_one hn hNτθ
  have hden := hact.1 y hy0
  rw [ha0, hb, zero_mul, one_mul, zero_add, hy_ker] at hden
  exact hden rfl

private lemma cmpz8_case2_norm_eq_one_necessity (hn : Module.finrank F E = 8)
    {θ : E} (hθ : θ ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ = 1)
    {M : GL (Fin 2) E} (hb : M.val 0 1 = 1) (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) θ)) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈ cmpz8NormOneOffDiagAutSet F θ := by
  set q := Nat.card F
  set a := M.val 0 0
  set c := M.val 1 0
  set d := M.val 1 1
  have ha0 : a ≠ 0 := cmpz8_normOne_offdiag_a_ne_zero hn hNθ hb τ hact
  have hd0 : d ≠ 0 := by
    have hdet : a * d - c ≠ 0 := by
      have h := gl2_det_ne_zero M; change a * d - M.val 0 1 * c ≠ 0 at h; rwa [hb, one_mul] at h
    have hdet' : -(τ.symm d) * -(τ.symm a) - 1 * τ.symm c ≠ 0 := by
      rw [show -(τ.symm d) * -(τ.symm a) - 1 * τ.symm c = τ.symm (a * d - c) by
        rw [map_sub, map_mul]; ring]
      exact (map_ne_zero τ.symm).mpr hdet
    let M' : GL (Fin 2) E := gl2Of (-(τ.symm d)) 1 (τ.symm c) (-(τ.symm a)) hdet'
    have hinv_pgl : Matrix.mkProjectiveGammaLinear 2 E ⟨M', τ.symm⟩ =
        (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← map_mul]; refine (QuotientGroup.eq_one_iff _).mpr ⟨Units.mk0 (c - a * d) fun h0 ↦
        hdet (by rw [show a * d - c = -(c - a * d) by ring, h0, neg_zero]), ?_⟩
      symm; apply SemidirectProduct.ext
      · apply Units.ext; ext i j
        change (M.val * (Matrix.gammaLinearMulAut 2 E τ M').val) i j =
          Matrix.diagonal (fun _ : Fin 2 ↦ c - a * d) i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, M', hb, a, c, d] <;> ring
      · ext x; simp
    have hact_inv : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M', τ.symm⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) := by
      rw [hinv_pgl]
      conv_lhs => rw [← hact]
      rw [← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one]
      simp
    have ha'_ne := cmpz8_normOne_offdiag_a_ne_zero hn hNθ (by simp [M']) τ.symm hact_inv
    simp only [M', gl2Of_val_zero_zero] at ha'_ne
    exact fun hd_z ↦ ha'_ne (by rw [hd_z, map_zero, neg_zero])
  obtain ⟨r, hr0, hr4, hprod, hrec, hL_clean⟩ := cmpz_pgl_inv_coeffs (m := 4) (s₁ := 1) (s₂ := 1)
    (by omega) hn (by omega) (by omega) (Nat.coprime_one_left 4) (by omega) M τ hb hact
  have hτθ : τ θ ≠ 0 := (map_ne_zero τ).mpr hθ
  have hrec' : ∀ i : Fin 8,
      a * r i + r (i - 1) ^ q + τ θ * r (i - 1 + 4) ^ (q ^ 5) =
        if i.1 = 0 then c - a * d else 0 := fun i ↦ by
    simpa [a, c, d, q, show (⟨1, by omega⟩ : Fin (2 * 4)) = (1 : Fin 8) from rfl,
      show (⟨4, by omega⟩ : Fin (2 * 4)) = (4 : Fin 8) from rfl,
      show 1 + 4 = 5 by norm_num] using hrec i
  have hprod' : ∀ i : Fin 8, i.1 ≠ 0 → r i * r (-i) ^ (q ^ i.1) = 0 := fun i hi ↦ hprod i hi
  have hr0' : r (0 : Fin 8) = -d := hr0
  have hr4' : r (4 : Fin 8) = 0 := hr4
  have hr1 : r (1 : Fin 8) = d ^ q / a := by
    have h1 := hrec' 1
    rw [show (1 : Fin 8) - 1 = 0 from rfl, show (0 : Fin 8) + 4 = 4 from rfl, hr0', hr4',
      zero_pow (pow_ne_zero _ Finite.card_pos.ne'), mul_zero, add_zero, neg_qFrob] at h1
    have h1ne : (1 : Fin 8).1 ≠ 0 := by decide
    simp only [h1ne, ite_false] at h1
    rw [eq_div_iff ha0, mul_comm]; linear_combination h1
  have hr5 : r (5 : Fin 8) = τ θ * d ^ (q ^ 5) / a := by
    have h5 := hrec' 5
    rw [show (5 : Fin 8) - 1 = 4 from rfl, show (4 : Fin 8) + 4 = 0 from rfl, hr4', hr0',
      zero_pow Finite.card_pos.ne', add_zero, neg_qFrob_pow'] at h5
    have h5ne : (5 : Fin 8).1 ≠ 0 := by decide
    simp only [h5ne, ite_false] at h5
    rw [eq_div_iff ha0, mul_comm]; linear_combination h5
  have hr7 : r (7 : Fin 8) = 0 := by
    have hr1_ne : r (1 : Fin 8) ≠ 0 := hr1 ▸ div_ne_zero (pow_ne_zero _ hd0) ha0
    have h1 := hprod' 1 (by decide)
    rw [show -(1 : Fin 8) = 7 from rfl] at h1
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left hr1_ne)
  have hr3 : r (3 : Fin 8) = 0 := by
    have hr5_ne : r (5 : Fin 8) ≠ 0 :=
      hr5 ▸ div_ne_zero (mul_ne_zero hτθ (pow_ne_zero _ hd0)) ha0
    have h3 := hprod' 3 (by decide)
    rw [show -(3 : Fin 8) = 5 from rfl] at h3
    exact (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ hr5_ne)
  have hrec0 : c = 0 := by
    have h0 := hrec' 0
    rw [show (0 : Fin 8) - 1 = 7 from rfl, show (7 : Fin 8) + 4 = 3 from rfl, hr0', hr7, hr3,
      zero_pow Finite.card_pos.ne', zero_pow (pow_ne_zero _ Finite.card_pos.ne'),
      mul_zero, add_zero, add_zero] at h0
    simp only [Fin.val_zero, ite_true] at h0
    linear_combination -h0
  have hr26 : r (2 : Fin 8) = 0 ∧ r (6 : Fin 8) = 0 := by
    have h2 := hprod' 2 (by decide)
    rw [show -(2 : Fin 8) = 6 from rfl] at h2
    have hE3 := hrec' 3
    rw [show (3 : Fin 8) - 1 = 2 from rfl, show (2 : Fin 8) + 4 = 6 from rfl,
      hr3, mul_zero, zero_add] at hE3
    have h3ne : (3 : Fin 8).1 ≠ 0 := by decide
    simp only [h3ne, ite_false] at hE3
    rcases mul_eq_zero.mp h2 with hr2z | hr6z
    · rw [hr2z, zero_pow Finite.card_pos.ne', zero_add] at hE3
      exact ⟨hr2z, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hE3).resolve_left hτθ)⟩
    · have hr6 : r (6 : Fin 8) = 0 := eq_zero_of_pow_eq_zero hr6z
      rw [hr6, zero_pow (pow_ne_zero _ Finite.card_pos.ne'), mul_zero, add_zero] at hE3
      exact ⟨eq_zero_of_pow_eq_zero hE3, hr6⟩
  have ha_pow : a ^ (q ^ 5 - q) = -((τ θ) ^ (1 + q ^ 5)) := by
    have h2 := hrec' 2
    rw [show (2 : Fin 8) - 1 = 1 from rfl, show (1 : Fin 8) + 4 = 5 from rfl,
      hr26.1, mul_zero, zero_add] at h2
    have h2ne : (2 : Fin 8).1 ≠ 0 := by decide
    simp only [h2ne, ite_false] at h2
    rw [hr1, hr5, div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_two, ← pow_add,
      show 5 + 5 = 10 by norm_num,
      pow_natCard_pow_of_mod_eq (F := F) (k := 10) (k' := 2) (by rw [hn]) d] at h2
    have hq_le5 : q ≤ q ^ 5 := Nat.le_self_pow (by omega) q
    have ha_mul : a ^ (q ^ 5) = a ^ (q ^ 5 - q) * a ^ q := by
      rw [← pow_add, Nat.sub_add_cancel hq_le5]
    have hd_nz : d ^ (q ^ 2) ≠ 0 := pow_ne_zero _ hd0
    have hmul_a : d ^ (q ^ 2) * (a ^ (q ^ 5 - q) + (τ θ) ^ (1 + q ^ 5)) = 0 := by
      change d ^ (q ^ 2) / a ^ q + τ θ * ((τ θ) ^ (q ^ 5) * d ^ (q ^ 2) / a ^ (q ^ 5)) = 0 at h2
      have h2' := congrArg (· * a ^ (q ^ 5)) h2
      have hterm1 : d ^ (q ^ 2) / a ^ q * a ^ (q ^ 5) = d ^ (q ^ 2) * a ^ (q ^ 5 - q) := by
        rw [ha_mul, div_mul_eq_mul_div, ← mul_assoc,
          mul_div_cancel_right₀ _ (pow_ne_zero _ ha0)]
      have hterm2 : τ θ * ((τ θ) ^ (q ^ 5) * d ^ (q ^ 2) / a ^ (q ^ 5)) * a ^ (q ^ 5) =
          d ^ (q ^ 2) * (τ θ) ^ (1 + q ^ 5) := by
        rw [mul_assoc (τ θ), div_mul_cancel₀ _ (pow_ne_zero _ ha0), pow_add, pow_one]; ring
      rw [zero_mul, add_mul, hterm1, hterm2] at h2'
      rw [← h2']; ring
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul_a).resolve_left hd_nz)
  have hd_pow : d ^ (q ^ 3 + q ^ 2 + q + 1) =
      a ^ (q ^ 3 + q ^ 2 + q + 1) * (θ / τ θ) ^ (q ^ 3) := by
    have hclean_eq :
        qPolyEval F (fun j ↦ if j.1 = 0 then 0 else r (Fin.cast hn j)) =
          qPolyEval F (fun j ↦ if j.1 = 1 then r (1 : Fin 8)
            else if j.1 = 5 then r (5 : Fin 8) else 0) := by
      congr 1; ext j
      have hj : j.1 < 8 := hn ▸ j.2
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 ∨
          j.1 = 6 ∨ j.1 = 7) with h | h | h | h | h | h | h | h
      · simp [h]
      · simp [h, show Fin.cast hn j = 1 from Fin.ext h]
      · simp [h, show Fin.cast hn j = 2 from Fin.ext h, hr26.1]
      · simp [h, show Fin.cast hn j = 3 from Fin.ext h, hr3]
      · simp [h, show Fin.cast hn j = 4 from Fin.ext h, hr4']
      · simp [h, show Fin.cast hn j = 5 from Fin.ext h]
      · simp [h, show Fin.cast hn j = 6 from Fin.ext h, hr26.2]
      · simp [h, show Fin.cast hn j = 7 from Fin.ext h, hr7]
    have hcmpz_eq : cmpzMap F 1 4 (by omega) θ =
        qPolyEval F (fun j ↦ if j.1 = 1 then 1 else if j.1 = 5 then θ else 0) := by
      rw [← qPolyEval_qCoeffs F (cmpzMap F 1 4 (by omega) θ), qCoeffs_cmpzMap]
    rw [hclean_eq, hcmpz_eq] at hL_clean
    have hD1 := (cmpz_eight_coeff_eq_of_qLinearSet_eq hn _ _ 1 θ hL_clean).1
    rw [one_pow, one_mul, hr1, hr5, div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add,
      show 5 + 3 = 8 by norm_num, ← hn, pow_natCard_pow_finrank] at hD1
    have hD1' : (d ^ (q * (q ^ 2 + q + 1)) * d) * (τ θ) ^ (q ^ 3) =
        θ ^ (q ^ 3) * (a ^ (q ^ 2 + q + 1) * a ^ (q ^ 3)) := by
      have h0 := congrArg (· * (a ^ (q ^ 2 + q + 1) * a ^ (q ^ 3))) hD1
      calc (d ^ (q * (q ^ 2 + q + 1)) * d) * (τ θ) ^ (q ^ 3)
          = (d ^ (q * (q ^ 2 + q + 1)) / a ^ (q ^ 2 + q + 1)) *
              ((τ θ) ^ (q ^ 3) * d / a ^ (q ^ 3)) *
              (a ^ (q ^ 2 + q + 1) * a ^ (q ^ 3)) := by
              field_simp [ha0]
        _ = θ ^ (q ^ 3) * (a ^ (q ^ 2 + q + 1) * a ^ (q ^ 3)) := h0
    have hd_exp : d ^ (q ^ 3 + q ^ 2 + q + 1) = d ^ (q * (q ^ 2 + q + 1)) * d := by
      rw [show q ^ 3 + q ^ 2 + q + 1 = q * (q ^ 2 + q + 1) + 1 by ring, pow_add, pow_one]
    have ha_exp : a ^ (q ^ 3 + q ^ 2 + q + 1) = a ^ (q ^ 2 + q + 1) * a ^ (q ^ 3) := by
      rw [show q ^ 3 + q ^ 2 + q + 1 = (q ^ 2 + q + 1) + q ^ 3 by ring, pow_add]
    rw [hd_exp, ha_exp, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hτθ), hD1', mul_comm]
  have hM : M = gl2Of a 1 0 d (by simp [ha0, hd0]) := by
    refine Units.ext (by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [a]
      · simpa using hb
      · simpa [c] using hrec0
      · simp [d])
  exact ⟨a, d, τ, ha0, hd0, ha_pow, hd_pow, hM ▸ rfl⟩

private lemma cmpz8_case2_norm_eq_one_sufficiency (hn : Module.finrank F E = 8)
    {θ a d : E} (hθ : θ ≠ 0) (ha0 : a ≠ 0) (hd0 : d ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ = 1) (τ : RingAut E)
    (ha_pow : a ^ (Nat.card F ^ 5 - Nat.card F) = -((τ θ) ^ (1 + Nat.card F ^ 5)))
    (hd_pow : d ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) =
      a ^ (Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1) *
        (θ / τ θ) ^ (Nat.card F ^ 3)) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E
        ⟨gl2Of a 1 0 d (by simp [ha0, hd0]), τ⟩) ''
        qLinearSet E (cmpzMap F 1 4 (by omega) θ) =
      qLinearSet E (cmpzMap F 1 4 (by omega) θ) := by
  set q := Nat.card F
  set θ' := τ θ
  have hτθ : θ' ≠ 0 := (map_ne_zero τ).mpr hθ
  have hθ_norm : θ ^ (q ^ 4 + 1) = 1 := by
    rw [← algebraMap_norm_frobeniusPow_half (m := 4) (by omega) hn, hNθ, map_one]
  have hθ'_norm : θ' ^ (q ^ 4 + 1) = 1 := by
    dsimp [θ']; rw [← map_pow, hθ_norm, map_one]
  have hθ'_q5q : θ' ^ (q ^ 5 + q) = 1 := by
    rw [show q ^ 5 + q = (q ^ 4 + 1) * q by ring, pow_mul, hθ'_norm, one_pow]
  let gbar : E →ₗ[F] E := cmpzMap F 1 4 (by omega) θ'
  let w : E →ₗ[F] E := LinearMap.id + a⁻¹ • gbar
  let k : E →ₗ[F] E := LinearMap.id - a⁻¹ • gbar
  have hq_le5 : q ≤ q ^ 5 := Nat.le_self_pow (by omega) q
  have ha_inv_q : (a⁻¹) ^ q = -((θ' ^ (1 + q ^ 5)) * (a⁻¹) ^ (q ^ 5)) := by
    have hmul : a ^ (q ^ 5) = a ^ (q ^ 5 - q) * a ^ q := by
      rw [← pow_add, Nat.sub_add_cancel hq_le5]
    rw [inv_pow, inv_pow, hmul, ha_pow]
    field_simp [ha0, hτθ]
  have hgbar_k : ∀ y : E, gbar (k y) = gbar y := fun y ↦ by
    have hk_y : k y = y - a⁻¹ * (y ^ q + θ' * y ^ (q ^ 5)) := by
      dsimp only [k, gbar]
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul,
        cmpzMap_apply (by omega) (by omega), pow_one]
    have h1 : (y - a⁻¹ * (y ^ q + θ' * y ^ (q ^ 5))) ^ q =
        y ^ q - (a⁻¹) ^ q * y ^ (q ^ 2) - (a⁻¹) ^ q * θ' ^ q * y ^ (q ^ 6) := by
      have hq_eq : Nat.card F = q := rfl
      rw [qFrob_sub, mul_pow, qFrob_add, mul_pow, ← pow_mul, ← pow_mul, hq_eq,
        ← pow_two, ← pow_succ]
      ring
    have h2 : (y - a⁻¹ * (y ^ q + θ' * y ^ (q ^ 5))) ^ (q ^ 5) =
        y ^ (q ^ 5) - (a⁻¹) ^ (q ^ 5) * y ^ (q ^ 6) -
          (a⁻¹) ^ (q ^ 5) * θ' ^ (q ^ 5) * y ^ (q ^ 2) := by
      rw [qFrob_pow_sub, mul_pow, qFrob_pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ',
        ← pow_add, show 1 + 5 = 6 by norm_num, show 5 + 5 = 10 by norm_num,
        pow_natCard_pow_of_mod_eq (F := F) (k := 10) (k' := 2) (by rw [hn]) y]
      ring
    have hc_q2 : -(a⁻¹) ^ q - θ' * ((a⁻¹) ^ (q ^ 5) * θ' ^ (q ^ 5)) = 0 := by
      rw [ha_inv_q, pow_add, pow_one]; ring
    have hc_q6 : -(a⁻¹) ^ q * θ' ^ q - θ' * (a⁻¹) ^ (q ^ 5) = 0 := by
      rw [ha_inv_q]
      calc -(-(θ' ^ (1 + q ^ 5) * (a⁻¹) ^ (q ^ 5))) * θ' ^ q - θ' * (a⁻¹) ^ (q ^ 5)
          = (θ' ^ (q ^ 5 + q) - 1) * (θ' * (a⁻¹) ^ (q ^ 5)) := by
              rw [pow_add, pow_one]; ring
        _ = 0 := by rw [hθ'_q5q, sub_self, zero_mul]
    dsimp only [gbar]
    rw [cmpzMap_apply (by omega) (by omega), cmpzMap_apply (by omega) (by omega), pow_one,
      hk_y, h1, h2]
    calc y ^ q - (a⁻¹) ^ q * y ^ (q ^ 2) - (a⁻¹) ^ q * θ' ^ q * y ^ (q ^ 6) +
          θ' * (y ^ (q ^ 5) - (a⁻¹) ^ (q ^ 5) * y ^ (q ^ 6) -
            (a⁻¹) ^ (q ^ 5) * θ' ^ (q ^ 5) * y ^ (q ^ 2))
        = (y ^ q + θ' * y ^ (q ^ 5)) +
            (-(a⁻¹) ^ q - θ' * ((a⁻¹) ^ (q ^ 5) * θ' ^ (q ^ 5))) * y ^ (q ^ 2) +
            (-(a⁻¹) ^ q * θ' ^ q - θ' * (a⁻¹) ^ (q ^ 5)) * y ^ (q ^ 6) := by ring
      _ = y ^ q + θ' * y ^ (q ^ 5) := by rw [hc_q2, hc_q6, zero_mul, zero_mul, add_zero, add_zero]
  have hwk : ∀ y : E, w (k y) = y := fun y ↦ by
    simp only [w, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul,
      hgbar_k]
    simp [k]
  have hw_bij : Function.Bijective w :=
    (Finite.surjective_iff_bijective).mp fun y ↦ ⟨k y, hwk y⟩
  have hw_ne : ∀ x : E, x ≠ 0 → w x ≠ 0 := fun x hx0 hx ↦
    hx0 (hw_bij.1 (hx.trans (map_zero w).symm))
  have hkw : ∀ x : E, k (w x) = x := fun x ↦ hw_bij.1 (by rw [hwk (w x)])
  have hL : qLinearSet E (cmpzMap F 1 4 (by omega) θ) = qLinearSet E ((d * a⁻¹) • gbar) := by
    have hd_pow' : (d * a⁻¹) ^ (q ^ 3 + q ^ 2 + q + 1) = (θ / θ') ^ (q ^ 3) := by
      rw [mul_pow, inv_pow, hd_pow, mul_comm (a ^ _),
        mul_inv_cancel_right₀ (pow_ne_zero _ ha0)]
    exact cmpz8_qLinearSet_eq_smul_of_pow hn (mul_ne_zero hd0 (inv_ne_zero ha0)) hτθ
      (hθ_norm.trans hθ'_norm.symm) hd_pow'
  rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap4]
  refine ⟨fun x hx0 ↦ ?_, ?_⟩
  · have hax : a * x + gbar x = a * w x := by
      simp [w, mul_add, ← mul_assoc, mul_inv_cancel₀ ha0]
    rw [gl2Of_val_zero_zero, gl2Of_val_zero_one, one_mul, hax]
    exact mul_ne_zero ha0 (hw_ne x hx0)
  · rw [qLinearSet_eq_iff_slopeSet_eq] at hL
    rw [hL]
    ext z
    simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
      gl2Of_val_one_one, zero_mul, one_mul, zero_add, mem_slopeSet_iff, LinearMap.smul_apply,
      smul_eq_mul]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      refine ⟨w x, hw_ne x hx0, ?_⟩
      have hgx : gbar x = gbar (w x) := by
        conv_lhs => rw [← hkw x, hgbar_k (w x)]
      have hax : a * x + gbar x = a * w x := by
        simp [w, mul_add, ← mul_assoc, mul_inv_cancel₀ ha0]
      rw [hax, hgx]
      field_simp [ha0, hw_ne x hx0]
    · rintro ⟨y, hy0, rfl⟩
      have hkx0 : k y ≠ 0 := fun h0 ↦ hy0 (by rw [← hwk y, h0, map_zero])
      refine ⟨k y, hkx0, ?_⟩
      have hax : a * k y + gbar (k y) = a * y := by
        have : a * k y + gbar (k y) = a * w (k y) := by
          simp [w, mul_add, ← mul_assoc, mul_inv_cancel₀ ha0]
        rw [this, hwk y]
      rw [hax, hgbar_k y]
      field_simp [ha0, hy0]

/-- Theorem `th:Aut_8` (`main.tex` lines 1134--1214), norm $\neq 1$ case:
when $\theta \neq 0$ and $N_{q^8/q^4}(\theta) \neq 1$,
`(linearSetAutGroup E (cmpzMap F 1 4 _ θ) : Set _) =`
`cmpz8DiagAutSet F θ ∪ cmpz8AntiDiagAutSet F θ`.
-/
theorem cmpz8_autGroup_eq_union_of_norm_ne_one (hn : Module.finrank F E = 8)
    {θ : E} (hθ : θ ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ ≠ 1) :
    (linearSetAutGroup E (cmpzMap F 1 4 (by omega) θ) :
        Set (Matrix.ProjectiveGammaLinearGroup 2 E)) =
      cmpz8DiagAutSet F θ ∪ cmpz8AntiDiagAutSet F θ := by
  ext g
  simp only [SetLike.mem_coe, mem_linearSetAutGroup_iff, Set.mem_union]
  constructor
  · intro hg
    obtain ⟨M, τ, rfl, ⟨ha, hb⟩ | hb⟩ := exists_normalized_pgl_rep g
    · exact Or.inl (cmpz8_case1_necessity hn hθ ha hb τ hg)
    · exact Or.inr (cmpz8_case2_norm_ne_one_necessity hn hθ hNθ hb τ hg)
  · rintro (⟨d, τ, hd0, hnorm, hd_pow, rfl⟩ | ⟨c, τ, hc0, hnorm, hc_pow, rfl⟩)
    · exact cmpz8_case1_sufficiency hn hθ hd0 τ hnorm hd_pow
    · exact cmpz8_case2_norm_ne_one_sufficiency hn hθ hc0 hNθ τ hnorm hc_pow

/-- Repaired Theorem `th:Aut_8` (`main.tex` lines 1134--1214), norm $= 1$ case:
when $\theta \neq 0$ and $N_{q^8/q^4}(\theta) = 1$,
`(linearSetAutGroup E (cmpzMap F 1 4 _ θ) : Set _) =`
`cmpz8DiagAutSet F θ ∪ cmpz8NormOneOffDiagAutSet F θ`
(where `cmpz8NormOneOffDiagAutSet F θ` is nonempty and disjoint from `cmpz8DiagAutSet F θ`,
correcting the source's omission of $\mathcal{C}'$). -/
theorem cmpz8_autGroup_eq_union_of_norm_eq_one (hn : Module.finrank F E = 8)
    {θ : E} (hθ : θ ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ = 1) :
    (linearSetAutGroup E (cmpzMap F 1 4 (by omega) θ) :
        Set (Matrix.ProjectiveGammaLinearGroup 2 E)) =
      cmpz8DiagAutSet F θ ∪ cmpz8NormOneOffDiagAutSet F θ := by
  ext g
  simp only [SetLike.mem_coe, mem_linearSetAutGroup_iff, Set.mem_union]
  constructor
  · intro hg
    obtain ⟨M, τ, rfl, ⟨ha, hb⟩ | hb⟩ := exists_normalized_pgl_rep g
    · exact Or.inl (cmpz8_case1_necessity hn hθ ha hb τ hg)
    · exact Or.inr (cmpz8_case2_norm_eq_one_necessity hn hθ hNθ hb τ hg)
  · rintro (⟨d, τ, hd0, hnorm, hd_pow, rfl⟩ | ⟨a, d, τ, ha0, hd0, ha_pow, hd_pow, rfl⟩)
    · exact cmpz8_case1_sufficiency hn hθ hd0 τ hnorm hd_pow
    · exact cmpz8_case2_norm_eq_one_sufficiency hn hθ ha0 hd0 hNθ τ ha_pow hd_pow

/-- Counterexample refutation of the source's claim $\mathrm{Aut}(L_f) = \mathcal{D}$ at
$N_{q^8/q^4}(\theta) = 1$: `(linearSetAutGroup E (cmpzMap F 1 4 _ θ) : Set _) ≠ cmpz8DiagAutSet F θ`
for every $\theta \neq 0$ with $N_{q^8/q^4}(\theta) = 1$. -/
theorem cmpz8_autGroup_ne_diag_of_norm_eq_one (hn : Module.finrank F E = 8)
    {θ : E} (hθ : θ ≠ 0)
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E 4) θ = 1) :
    (linearSetAutGroup E (cmpzMap F 1 4 (by omega) θ) :
        Set (Matrix.ProjectiveGammaLinearGroup 2 E)) ≠ cmpz8DiagAutSet F θ := by
  intro heq
  obtain ⟨g, hg⟩ := cmpz8NormOneOffDiagAutSet_nonempty hn hθ hNθ
  have hmem : g ∈ cmpz8DiagAutSet F θ := by
    rw [← heq, cmpz8_autGroup_eq_union_of_norm_eq_one hn hθ hNθ]
    exact Or.inr hg
  exact (Set.disjoint_left.mp (disjoint_cmpz8DiagAutSet_cmpz8NormOneOffDiagAutSet θ)) hmem hg

end MainAut8

end Papers.arxiv_2212_13037

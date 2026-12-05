module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.AG2WeylGroup
public import Papers.arxiv_2204_03677.MacdonaldRuijsenaars
import all Papers.arxiv_2204_03677.RationalShiftOp
import Mathlib.Tactic.FinCases

/-!
# Split $A_1$ Configuration, Operators, Swap Symmetry, and Ring Preservation

This module defines, under standard Lean axioms, the rank-two $A_1$ root configuration in
$\mathbb{C}^2$, its quasi-invariant analytic ring $\mathcal{R}^a_{A_1}$, and the literal
operators $\widehat{D}_0, D_1, D_2, D^{\mathrm{msl}}, D^{\mathrm{qm}}$ of Proposition 7.3 of
Feigin and Vrabec, and establishes swap asymmetry and unconditional ring preservation for
$\widehat{D}_0, D_1, D_2, D^{\mathrm{msl}}$.

## Main declarations

* `a1Root`, `a1Config`, `a1QuasiInvariantSubring`, `a1QuasiInvariantSubring_eq`: rank-two $A_1$
  configuration in $\mathbb{C}^2$ and its quasi-invariant analytic ring $\mathcal{R}^a_{A_1}$.
* `a1S1'`, `a1S2'`, `a1S'`, `a1HatD0`, `a1SplitD1`, `a1SplitD2`, `a1HatD0_eq_add`, `a1MslD`,
  `a1QmD`: literal operators $\widehat{D}_0, D_1, D_2, D^{\mathrm{msl}}, D^{\mathrm{qm}}$.
* `swap2Equiv`, `mapShiftOp`, `a1SplitD1_ne_a1SplitD2`,
  `applyEntire_a1SplitD1_mem_a1QuasiInvariantSubring`,
  `applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring`,
  `applyEntire_a1HatD0_mem_a1QuasiInvariantSubring`,
  `applyEntire_a1MslD_mem_a1QuasiInvariantSubring`: swap asymmetry and unconditional ring
  preservation.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`),
Section 7 (, lines 1303–1339):

* Proposition 7.3 (lines 1307–1335): `a1QuasiInvariantSubring`, `a1S1'`, `a1S2'`, `a1HatD0`,
  `a1SplitD1`, `a1SplitD2`, `a1HatD0_eq_add`, `a1MslD`, `a1QmD`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Rank-Two Realization of $A_1$ in $\mathbb{C}^2$ and Quasi-Invariant Ring -/

section A1ConfigAndRing

private lemma bilinPair_fin2 (u v : Fin 2 → ℂ) : bilinPair u v = u 0 * v 0 + u 1 * v 1 := by
  rw [bilinPair_def, Fin.sum_univ_two]

/-- Positive root $e_1 - e_2 = (1, -1)$ for the rank-two realization of $A_1$ in $\mathbb{C}^2$. -/
def a1Root : Fin 2 → ℂ := ![1, -1]

theorem a1Root_def : a1Root = ![1, -1] := by rfl

theorem a1Root_ne_zero : a1Root ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0
  norm_num [a1Root] at h0

@[simp]
theorem bilinPair_a1Root_self : bilinPair a1Root a1Root = 2 := by
  rw [bilinPair_fin2]; norm_num [a1Root]

/-- Rank-two $A_1$ root configuration $(\{\pm(e_1 - e_2)\}, \{e_1 - e_2\}, 1)$ in
`Fin 2 → ℂ`. -/
noncomputable def a1Config : RootConfig 2 where
  roots := by classical exact {![1, -1], ![-1, 1]}
  posRoots := by classical exact {![1, -1]}
  mult := by classical exact fun v ↦ if v = ![1, -1] ∨ v = ![-1, 1] then 1 else 0
  nonisotropic α hα := by
    classical
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl <;> · rw [bilinPair_fin2]; norm_num
  roots_eq_union := by
    classical
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨![1, -1], rfl, by ext i; fin_cases i <;> simp⟩
    · rintro (rfl | ⟨w, rfl, hw⟩)
      · exact Or.inl rfl
      · exact Or.inr (by rw [← hw]; ext i; fin_cases i <;> simp)
  disjoint_pos_neg := by
    classical
    rw [Finset.disjoint_left]
    intro v hv himg
    rw [Finset.mem_singleton] at hv
    rw [Finset.mem_image] at himg
    obtain ⟨w, hw, hwv⟩ := himg
    rw [Finset.mem_singleton] at hw
    subst hv hw
    have h0 := congrFun hwv 0
    norm_num at h0
  collinear_pos α hα β hβ hne _ := by
    classical
    rw [Finset.mem_singleton] at hα hβ
    exact (hne (hα.trans hβ.symm)).elim
  mult_eq_zero_of_notMem v hv := by
    classical
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [hv.1, hv.2]
  one_le_mult_reduced α hα _ := by
    classical
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    simp [hα]

@[simp]
theorem a1Config_roots :
    a1Config.roots = by classical exact ({![1, -1], ![-1, 1]} : Finset (Fin 2 → ℂ)) := by rfl

@[simp]
theorem a1Config_posRoots :
    a1Config.posRoots = by classical exact ({![1, -1]} : Finset (Fin 2 → ℂ)) := by rfl

theorem a1Config_mult_of_mem {v : Fin 2 → ℂ} (hv : v = ![1, -1] ∨ v = ![-1, 1]) :
    a1Config.mult v = 1 := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

theorem a1Config_mult_of_notMem {v : Fin 2 → ℂ} (hv : v ∉ a1Config.roots) :
    a1Config.mult v = 0 :=
  a1Config.mult_eq_zero_of_notMem v hv

/-- The reduced positive root set of `a1Config` is `{a1Root}`. -/
theorem a1Config_reducedPosRoots :
    a1Config.reducedPosRoots = by classical exact ({a1Root} : Finset (Fin 2 → ℂ)) := by
  classical
  ext v
  rw [RootConfig.mem_reducedPosRoots, a1Config_posRoots, a1Config_roots]
  simp only [Finset.mem_singleton, a1Root_def]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  subst h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor <;> intro heq <;> · have h0 := congrFun heq 0; norm_num at h0

/-- The quasi-invariance shift set for `a1Root` in `a1Config` is `{1}`. -/
theorem a1Config_axiomShifts : a1Config.axiomShifts a1Root = {1} := by
  have hm1 : a1Config.mult a1Root = 1 := a1Config_mult_of_mem (Or.inl rfl)
  have hm2 : a1Config.mult ((2 : ℂ) • a1Root) = 0 := by
    apply a1Config_mult_of_notMem
    classical
    rw [a1Config_roots, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro heq <;> · have h0 := congrFun heq 0; norm_num [a1Root] at h0
  ext s
  rw [RootConfig.mem_axiomShifts, hm1, hm2, Finset.mem_singleton]
  exact ⟨by rintro (⟨_, _⟩ | ⟨t, _, _, _⟩) <;> omega, fun h ↦ Or.inl ⟨by omega, by omega⟩⟩

/-- The quasi-invariant analytic ring $\mathcal{R}^a_{A_1}$ of entire functions
$p : \mathbb{C}^2 \to \mathbb{C}$ satisfying $p(z + e_1 - e_2) = p(z - e_1 + e_2)$ whenever
$z_1 = z_2$. -/
def a1QuasiInvariantSubring : Subring ((Fin 2 → ℂ) → ℂ) where
  carrier := {p | AnalyticOnNhd ℂ p Set.univ ∧ ∀ z : Fin 2 → ℂ, z 0 = z 1 →
    p (z + ![1, -1]) = p (z - ![1, -1])}
  mul_mem' hp hq := ⟨hp.1.mul hq.1, fun z hz ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, hp.2 z hz, hq.2 z hz]⟩
  one_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ rfl⟩
  add_mem' hp hq := ⟨hp.1.add hq.1, fun z hz ↦ by
    rw [Pi.add_apply, Pi.add_apply, hp.2 z hz, hq.2 z hz]⟩
  zero_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ rfl⟩
  neg_mem' hp := ⟨hp.1.neg, fun z hz ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, hp.2 z hz]⟩

@[simp]
theorem mem_a1QuasiInvariantSubring {p : (Fin 2 → ℂ) → ℂ} :
    p ∈ a1QuasiInvariantSubring ↔ AnalyticOnNhd ℂ p Set.univ ∧
      ∀ z : Fin 2 → ℂ, z 0 = z 1 → p (z + ![1, -1]) = p (z - ![1, -1]) := by rfl

/-- `a1QuasiInvariantSubring` coincides with `quasiInvariantAnalyticSubring` of `a1Config`. -/
theorem a1QuasiInvariantSubring_eq :
    a1QuasiInvariantSubring =
      quasiInvariantAnalyticSubring a1Config.reducedPosRoots a1Config.axiomShifts := by
  classical
  ext p
  rw [mem_a1QuasiInvariantSubring, mem_quasiInvariantAnalyticSubring, isQuasiInvariant_iff,
    a1Config_reducedPosRoots]
  refine and_congr_right fun _ ↦ ⟨fun h α hα s hs z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [Finset.mem_singleton] at hα
    subst hα
    rw [a1Config_axiomShifts, Finset.mem_singleton] at hs
    subst hs
    have hz' : z 0 = z 1 := by
      rw [bilinPair_fin2, a1Root_def] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
      linear_combination hz
    simpa [a1Root] using h z hz'
  · have hz' : bilinPair a1Root z = 0 := by
      rw [bilinPair_fin2]; simp [a1Root, hz]
    simpa [a1Root] using h a1Root (Finset.mem_singleton_self a1Root) 1
      (by rw [a1Config_axiomShifts]; exact Finset.mem_singleton_self 1) z hz'

end A1ConfigAndRing

/-! ### 2. Literal Operators $\widehat{D}_0, D_1, D_2, D^{\mathrm{msl}}, D^{\mathrm{qm}}$ -/

section Operators

/-- First shift set $S_1' = \{3e_1, 3e_2\}$ of the split $A_1$ operator. -/
noncomputable def a1S1' : Finset (Fin 2 → ℂ) := by classical exact {![3, 0], ![0, 3]}

/-- Second shift set $S_2' = \{2e_1 + e_2, e_1 + 2e_2\}$ of the split $A_1$ operator. -/
noncomputable def a1S2' : Finset (Fin 2 → ℂ) := by classical exact {![2, 1], ![1, 2]}

/-- Combined shift set $S' = S_1' \cup S_2'$ of $\widehat{D}_0$. -/
noncomputable def a1S' : Finset (Fin 2 → ℂ) := by classical exact a1S1' ∪ a1S2'

theorem a1S1'_def :
    a1S1' = by classical exact ({![3, 0], ![0, 3]} : Finset (Fin 2 → ℂ)) := by rfl

theorem a1S2'_def :
    a1S2' = by classical exact ({![2, 1], ![1, 2]} : Finset (Fin 2 → ℂ)) := by rfl

theorem a1S'_def : a1S' = by classical exact a1S1' ∪ a1S2' := by rfl

/-- Rank-two $A_1$ difference operator $\widehat{D}_0 \in \mathrm{RationalShiftOp}\, 2$ defined
literally by replacing $S_1, S_2$ with $S_1', S_2'$ in the $A_2$ formula. -/
noncomputable def a1HatD0 : RationalShiftOp 2 := by
  classical
  let pairs : Finset (Fin 2 × Fin 2) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let e : Fin 2 → Fin 2 → ℂ := fun i ↦ Pi.single i 1
  exact
    (algebraMap ℂ (RationalShiftOp 2) 3 *
      ∑ τ ∈ a1S2',
        singleShift τ
          ((∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (e p.1 - e p.2) = 1),
              ratLinFactor (e p.1 - e p.2) 1 1) *
            (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (e p.1 - e p.2) = 2),
              ratLinFactor (e p.1 - e p.2) 2 0))) +
    ∑ τ ∈ a1S1',
      singleShift τ
        (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (e p.1 - e p.2) = 3),
          ratLinFactor (e p.1 - e p.2) 3 (-1))

theorem a1HatD0_def : a1HatD0 = by
    classical
    let pairs : Finset (Fin 2 × Fin 2) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    let e : Fin 2 → Fin 2 → ℂ := fun i ↦ Pi.single i 1
    exact
      (algebraMap ℂ (RationalShiftOp 2) 3 *
        ∑ τ ∈ a1S2',
          singleShift τ
            ((∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (e p.1 - e p.2) = 1),
                ratLinFactor (e p.1 - e p.2) 1 1) *
              (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (e p.1 - e p.2) = 2),
                ratLinFactor (e p.1 - e p.2) 2 0))) +
      ∑ τ ∈ a1S1',
        singleShift τ
          (∏ p ∈ pairs.filter (fun p ↦ bilinPair τ (e p.1 - e p.2) = 3),
            ratLinFactor (e p.1 - e p.2) 3 (-1)) := by rfl

/-- First split operator $D_1 = 3(1 - \frac{1}{z_2 - z_1 - 1}) T_{e_1 + 2e_2} +
(1 - \frac{3}{z_1 - z_2 + 1}) T_{3e_1}$. -/
noncomputable def a1SplitD1 : RationalShiftOp 2 :=
  singleShift ![1, 2] (algebraMap ℂ (RatFuncn 2) 3 * ratLinFactor ![-1, 1] 1 1) +
    singleShift ![3, 0] (ratLinFactor ![1, -1] 3 (-1))

theorem a1SplitD1_def :
    a1SplitD1 =
      singleShift ![1, 2] (algebraMap ℂ (RatFuncn 2) 3 * ratLinFactor ![-1, 1] 1 1) +
        singleShift ![3, 0] (ratLinFactor ![1, -1] 3 (-1)) := by rfl

/-- Second split operator $D_2 = 3(1 - \frac{1}{z_1 - z_2 - 1}) T_{2e_1 + e_2} +
(1 - \frac{3}{z_2 - z_1 + 1}) T_{3e_2}$. -/
noncomputable def a1SplitD2 : RationalShiftOp 2 :=
  singleShift ![2, 1] (algebraMap ℂ (RatFuncn 2) 3 * ratLinFactor ![1, -1] 1 1) +
    singleShift ![0, 3] (ratLinFactor ![-1, 1] 3 (-1))

theorem a1SplitD2_def :
    a1SplitD2 =
      singleShift ![2, 1] (algebraMap ℂ (RatFuncn 2) 3 * ratLinFactor ![1, -1] 1 1) +
        singleShift ![0, 3] (ratLinFactor ![-1, 1] 3 (-1)) := by rfl

private lemma single_zero_sub_single_one :
    (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℂ) = ![1, -1] := by
  ext i; fin_cases i <;> simp

private lemma single_one_sub_single_zero :
    (Pi.single 1 1 - Pi.single 0 1 : Fin 2 → ℂ) = ![-1, 1] := by
  ext i; fin_cases i <;> simp

private lemma offDiagPairs2_eq :
    (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) = {(0, 1), (1, 0)} := by
  decide

private lemma vec2_ne_of_zero {a b c d : ℂ} (h : a ≠ c) :
    (![a, b] : Fin 2 → ℂ) ≠ ![c, d] :=
  fun heq ↦ h (congrFun heq 0)

/-- Splitting identity $\widehat{D}_0 = D_1 + D_2$. -/
theorem a1HatD0_eq_add : a1HatD0 = a1SplitD1 + a1SplitD2 := by
  classical
  have hs2 : (![2, 1] : Fin 2 → ℂ) ≠ ![1, 2] := vec2_ne_of_zero (by norm_num)
  have hs1 : (![3, 0] : Fin 2 → ℂ) ≠ ![0, 3] := vec2_ne_of_zero (by norm_num)
  rw [a1HatD0_def, a1S1'_def, a1S2'_def, offDiagPairs2_eq]
  dsimp only
  rw [Finset.sum_pair hs2, Finset.sum_pair hs1]
  have hfilt : ∀ (a b c : ℂ),
      ({(0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)).filter
          (fun p ↦ bilinPair ![a, b] (Pi.single p.1 1 - Pi.single p.2 1) = c) =
        (if a - b = c then {(0, 1)} else ∅) ∪ (if b - a = c then {(1, 0)} else ∅) := by
    intro a b c
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [bilinPair_fin2, sub_eq_add_neg] <;> split_ifs <;> simp_all [add_comm]
  simp only [hfilt]
  norm_num
  simp only [single_zero_sub_single_one, single_one_sub_single_zero]
  rw [RationalShiftOp.algebraMap_eq, mul_add, singleShift_mul_singleShift,
    singleShift_mul_singleShift, zero_add, zero_add, shiftRatFunc_zero, shiftRatFunc_zero,
    a1SplitD1_def, a1SplitD2_def]
  abel

/-- Minuscule difference operator $D^{\mathrm{msl}} =
(1 - \frac{2}{z_1 - z_2}) T_{2e_1} + (1 - \frac{2}{z_2 - z_1}) T_{2e_2}$ for $2A_1$ with
multiplicity `1`. -/
noncomputable def a1MslD : RationalShiftOp 2 :=
  singleShift ![2, 0] (ratLinFactor ![1, -1] 2 0) +
    singleShift ![0, 2] (ratLinFactor ![-1, 1] 2 0)

theorem a1MslD_def :
    a1MslD =
      singleShift ![2, 0] (ratLinFactor ![1, -1] 2 0) +
        singleShift ![0, 2] (ratLinFactor ![-1, 1] 2 0) := by rfl

/-- Quasiminuscule difference operator $D^{\mathrm{qm}}$ for the weight $4e_1$ of $2A_1$ with
multiplicity `1`. -/
noncomputable def a1QmD : RationalShiftOp 2 :=
  (singleShift ![4, 0] (ratLinFactor ![1, -1] 2 0 * ratLinFactor ![1, -1] 2 (-2)) -
    singleShift 0 (ratLinFactor ![1, -1] 2 0 * ratLinFactor ![1, -1] 2 (-2))) +
  (singleShift ![0, 4] (ratLinFactor ![-1, 1] 2 0 * ratLinFactor ![-1, 1] 2 (-2)) -
    singleShift 0 (ratLinFactor ![-1, 1] 2 0 * ratLinFactor ![-1, 1] 2 (-2)))

theorem a1QmD_def :
    a1QmD =
      (singleShift ![4, 0] (ratLinFactor ![1, -1] 2 0 * ratLinFactor ![1, -1] 2 (-2)) -
        singleShift 0 (ratLinFactor ![1, -1] 2 0 * ratLinFactor ![1, -1] 2 (-2))) +
      (singleShift ![0, 4] (ratLinFactor ![-1, 1] 2 0 * ratLinFactor ![-1, 1] 2 (-2)) -
        singleShift 0 (ratLinFactor ![-1, 1] 2 0 * ratLinFactor ![-1, 1] 2 (-2))) := by rfl

end Operators

/-! ### 3. Swap Symmetry and Unconditional Quasi-Invariant Ring Preservation -/

section RingPreservation

/-- Coordinate swap linear equivalence $(z_1, z_2) \mapsto (z_2, z_1)$ on `Fin 2 → ℂ`. -/
def swap2Equiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun z := ![z 1, z 0]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  invFun z := ![z 1, z 0]
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv z := by ext i; fin_cases i <;> rfl

@[simp]
theorem swap2Equiv_apply (z : Fin 2 → ℂ) : swap2Equiv z = ![z 1, z 0] := by rfl

@[simp]
theorem swap2Equiv_symm : swap2Equiv.symm = swap2Equiv := by rfl

theorem bilinPair_swap2Equiv (u v : Fin 2 → ℂ) :
    bilinPair (swap2Equiv u) (swap2Equiv v) = bilinPair u v := by
  rw [bilinPair_fin2, bilinPair_fin2]; simp; ring

/-- Action of a linear automorphism `w` on `RationalShiftOp 2` by conjugating shifts and
coefficients: $\sum_\tau a_\tau(z) T_\tau \mapsto \sum_\tau (w \cdot a_\tau)(z) T_{w\tau}$. -/
noncomputable def mapShiftOp (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (D : RationalShiftOp 2) :
    RationalShiftOp 2 :=
  ∑ τ ∈ D.support, singleShift (w τ) (ratMapLinearEquiv w (D.coeff τ))

theorem mapShiftOp_def (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (D : RationalShiftOp 2) :
    mapShiftOp w D = ∑ τ ∈ D.support, singleShift (w τ) (ratMapLinearEquiv w (D.coeff τ)) := by
  rfl

private lemma mapShiftOp_eq_sum_of_subset (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))
    (D : RationalShiftOp 2) {U : Finset (Fin 2 → ℂ)} (hU : D.support ⊆ U) :
    mapShiftOp w D = ∑ τ ∈ U, singleShift (w τ) (ratMapLinearEquiv w (D.coeff τ)) := by
  rw [mapShiftOp_def, Finset.sum_subset hU]
  intro τ _ hτ
  rw [D.coeff_eq_zero_of_notMem_support hτ, map_zero, singleShift_zero]

@[simp]
theorem mapShiftOp_zero (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) : mapShiftOp w 0 = 0 := by
  simp [mapShiftOp_def]

@[simp]
theorem mapShiftOp_singleShift (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (τ : Fin 2 → ℂ)
    (c : RatFuncn 2) :
    mapShiftOp w (singleShift τ c) = singleShift (w τ) (ratMapLinearEquiv w c) := by
  rw [mapShiftOp_eq_sum_of_subset _ _ (support_singleShift_subset τ c)]
  simp

theorem mapShiftOp_add (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (D₁ D₂ : RationalShiftOp 2) :
    mapShiftOp w (D₁ + D₂) = mapShiftOp w D₁ + mapShiftOp w D₂ := by
  classical
  rw [mapShiftOp_eq_sum_of_subset w (D₁ + D₂) (RationalShiftOp.support_add_subset D₁ D₂),
    mapShiftOp_eq_sum_of_subset w D₁ Finset.subset_union_left,
    mapShiftOp_eq_sum_of_subset w D₂ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [RationalShiftOp.coeff_add, map_add, singleShift_add]

theorem mapShiftOp_neg (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (D : RationalShiftOp 2) :
    mapShiftOp w (-D) = -mapShiftOp w D := by
  have h := mapShiftOp_add w D (-D)
  rw [add_neg_cancel, mapShiftOp_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem mapShiftOp_sub (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (D₁ D₂ : RationalShiftOp 2) :
    mapShiftOp w (D₁ - D₂) = mapShiftOp w D₁ - mapShiftOp w D₂ := by
  rw [sub_eq_add_neg, mapShiftOp_add, mapShiftOp_neg, sub_eq_add_neg]

private lemma mapShiftOp_finset_sum {ι : Type*} (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))
    (s : Finset ι) (f : ι → RationalShiftOp 2) :
    mapShiftOp w (∑ i ∈ s, f i) = ∑ i ∈ s, mapShiftOp w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, mapShiftOp_add, ih, Finset.sum_insert ha]

theorem mapShiftOp_mul (w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (D₁ D₂ : RationalShiftOp 2) :
    mapShiftOp w (D₁ * D₂) = mapShiftOp w D₁ * mapShiftOp w D₂ := by
  conv_lhs => rw [← D₁.sum_support_singleShift, ← D₂.sum_support_singleShift, Finset.sum_mul]
  rw [mapShiftOp_finset_sum]
  conv_rhs => rw [← D₁.sum_support_singleShift, ← D₂.sum_support_singleShift]
  rw [mapShiftOp_finset_sum, mapShiftOp_finset_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum, mapShiftOp_finset_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [singleShift_mul_singleShift, mapShiftOp_singleShift, mapShiftOp_singleShift,
    mapShiftOp_singleShift, singleShift_mul_singleShift, map_add, map_mul,
    ratMapLinearEquiv_shiftRatFunc]

/-- $D^{\mathrm{msl}}$ is symmetric under swapping $z_1$ and $z_2$. -/
theorem mapShiftOp_a1MslD : mapShiftOp swap2Equiv a1MslD = a1MslD := by
  rw [a1MslD_def, mapShiftOp_add, mapShiftOp_singleShift, mapShiftOp_singleShift,
    ratMapLinearEquiv_ratLinFactor bilinPair_swap2Equiv,
    ratMapLinearEquiv_ratLinFactor bilinPair_swap2Equiv]
  rw [show swap2Equiv ![2, 0] = ![0, 2] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![0, 2] = ![2, 0] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![1, -1] = ![-1, 1] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![-1, 1] = ![1, -1] by ext i; fin_cases i <;> rfl]
  abel

/-- Swapping $z_1$ and $z_2$ maps $D_1$ to $D_2$. -/
theorem mapShiftOp_a1SplitD1 : mapShiftOp swap2Equiv a1SplitD1 = a1SplitD2 := by
  rw [a1SplitD1_def, mapShiftOp_add, mapShiftOp_singleShift, mapShiftOp_singleShift, map_mul,
    AlgEquiv.commutes, ratMapLinearEquiv_ratLinFactor bilinPair_swap2Equiv,
    ratMapLinearEquiv_ratLinFactor bilinPair_swap2Equiv]
  rw [show swap2Equiv ![1, 2] = ![2, 1] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![3, 0] = ![0, 3] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![1, -1] = ![-1, 1] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![-1, 1] = ![1, -1] by ext i; fin_cases i <;> rfl, a1SplitD2_def]

/-- Swapping $z_1$ and $z_2$ maps $D_2$ to $D_1$. -/
theorem mapShiftOp_a1SplitD2 : mapShiftOp swap2Equiv a1SplitD2 = a1SplitD1 := by
  rw [a1SplitD2_def, mapShiftOp_add, mapShiftOp_singleShift, mapShiftOp_singleShift, map_mul,
    AlgEquiv.commutes, ratMapLinearEquiv_ratLinFactor bilinPair_swap2Equiv,
    ratMapLinearEquiv_ratLinFactor bilinPair_swap2Equiv]
  rw [show swap2Equiv ![2, 1] = ![1, 2] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![0, 3] = ![3, 0] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![1, -1] = ![-1, 1] by ext i; fin_cases i <;> rfl,
    show swap2Equiv ![-1, 1] = ![1, -1] by ext i; fin_cases i <;> rfl, a1SplitD1_def]

/-- Asymmetry remark: $D_1$ and $D_2$ are not symmetric under the variable swap ($D_1 \neq D_2$). -/
theorem a1SplitD1_ne_a1SplitD2 : a1SplitD1 ≠ a1SplitD2 := by
  intro h
  have hc := congrArg (fun D : RationalShiftOp 2 ↦ D.coeff ![3, 0]) h
  rw [a1SplitD1_def, a1SplitD2_def, RationalShiftOp.coeff_add, RationalShiftOp.coeff_add,
    coeff_singleShift, coeff_singleShift, coeff_singleShift, coeff_singleShift] at hc
  have h12 : (![1, 2] : Fin 2 → ℂ) ≠ ![3, 0] := by simp
  have h21 : (![2, 1] : Fin 2 → ℂ) ≠ ![3, 0] := by simp
  have h03 : (![0, 3] : Fin 2 → ℂ) ≠ ![3, 0] := by simp
  simp only [h12, h21, h03, ↓reduceIte, zero_add] at hc
  exact ratLinFactor_ne_zero (by simp) 3 (-1) hc

private lemma a1SplitD1_clear :
    let Q := affineLinearForm ![1, -1] (-1)
    let P : (Fin 2 → ℂ) → MvPolynomial (Fin 2) ℂ := fun τ ↦
      if τ = ![1, 2] then MvPolynomial.C 3 * affineLinearForm ![1, -1] (-2)
      else if τ = ![3, 0] then affineLinearForm ![1, -1] 2 else 0
    Q ≠ 0 ∧ ∀ τ ∈ a1SplitD1.support,
      a1SplitD1.coeff τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) Q =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P τ) := by
  classical
  have h10 : (![1, -1] : Fin 2 → ℂ) ≠ 0 := by simp
  have hn10 : (![-1, 1] : Fin 2 → ℂ) ≠ 0 := by simp
  refine ⟨affineLinearForm_ne_zero h10 (-1), fun τ _ ↦ ?_⟩
  rw [a1SplitD1_def, RationalShiftOp.coeff_add, coeff_singleShift, coeff_singleShift]
  have hne : (![1, 2] : Fin 2 → ℂ) ≠ ![3, 0] := by simp
  dsimp only
  by_cases h1 : τ = ![1, 2]
  · subst h1
    simp only [↓reduceIte, hne.symm, add_zero]
    rw [ratLinFactor_eq_div (n := 2) hn10,
      show affineLinearForm (![-1, 1] : Fin 2 → ℂ) (1 + 1) =
          -affineLinearForm (![1, -1] : Fin 2 → ℂ) (-2) by
        rw [← affineLinearForm_neg]
        congr 1
        · ext i; fin_cases i <;> simp
        · ring,
      show affineLinearForm (![-1, 1] : Fin 2 → ℂ) 1 =
          -affineLinearForm (![1, -1] : Fin 2 → ℂ) (-1) by
        rw [← affineLinearForm_neg]
        congr 1
        · ext i; fin_cases i <;> simp
        · ring,
      map_neg, map_neg, neg_div_neg_eq, mul_assoc]
    have hd : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (affineLinearForm ![1, -1] (-1)) ≠
        0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero h10 (-1))
    rw [div_mul_cancel₀ _ hd,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
      MvPolynomial.algebraMap_eq, map_mul]
  · by_cases h2 : τ = ![3, 0]
    · subst h2
      simp only [h1, hne, ↓reduceIte, zero_add]
      rw [ratLinFactor_eq_div (n := 2) h10]
      have hd : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (affineLinearForm ![1, -1] (-1)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero h10 (-1))
      rw [show (-1 + 3 : ℂ) = 2 by norm_num, div_mul_cancel₀ _ hd]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma a1SplitD1_entire_witness {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ a1QuasiInvariantSubring) :
    ∃ q : (Fin 2 → ℂ) → ℂ, IsEntireExtension a1SplitD1 p q ∧ q ∈ a1QuasiInvariantSubring := by
  classical
  have hp_anal : AnalyticOnNhd ℂ p Set.univ := (mem_a1QuasiInvariantSubring.mp hp).1
  have hp_sym : ∀ z : Fin 2 → ℂ, z 0 = z 1 → p (z + ![1, -1]) = p (z - ![1, -1]) :=
    (mem_a1QuasiInvariantSubring.mp hp).2
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp_anal z (mem_univ z)).continuousAt
  let F₁ : (Fin 2 → ℂ) → ℂ := fun z ↦
    3 * (z 0 - z 1 + 2) * p (z + ![1, 2]) + (z 0 - z 1 - 2) * p (z + ![3, 0])
  have hF₁_anal : AnalyticOnNhd ℂ F₁ Set.univ := fun z _ ↦ by
    have hz01 : AnalyticAt ℂ (fun y : Fin 2 → ℂ ↦ y 0 - y 1) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt z |>.sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt z)
    have h1 : AnalyticAt ℂ (fun y : Fin 2 → ℂ ↦ 3 * (y 0 - y 1 + 2) * p (y + ![1, 2])) z :=
      (analyticAt_const.mul (hz01.add analyticAt_const)).mul
        ((hp_anal (z + ![1, 2]) (mem_univ _)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
    have h2 : AnalyticAt ℂ (fun y : Fin 2 → ℂ ↦ (y 0 - y 1 - 2) * p (y + ![3, 0])) z :=
      (hz01.sub analyticAt_const).mul
        ((hp_anal (z + ![3, 0]) (mem_univ _)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
    exact h1.add h2
  have hF₁_van : ∀ z : Fin 2 → ℂ, bilinPair ![1, -1] z = (-1 : ℂ) → F₁ z = 0 := fun z hz ↦ by
    have hz01 : z 0 - z 1 = -1 := by simpa [bilinPair_fin2, sub_eq_add_neg] using hz
    let w : Fin 2 → ℂ := z + ![2, 1]
    have hw01 : w 0 = w 1 := by
      simp only [w, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hz01
    have hwp : w + ![1, -1] = z + ![3, 0] := by
      funext i; revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp only [w, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
    have hwm : w - ![1, -1] = z + ![1, 2] := by
      funext i; revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp only [w, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> ring
    have hpeq : p (z + ![3, 0]) = p (z + ![1, 2]) := by rw [← hwp, ← hwm, hp_sym w hw01]
    dsimp only [F₁]; rw [hz01, hpeq]; ring
  let q := hypDiv ![1, -1] (-1) F₁
  have hq_anal : AnalyticOnNhd ℂ q Set.univ := analyticOnNhd_hypDiv ![1, -1] (-1) hF₁_anal
  have h10 : (![1, -1] : Fin 2 → ℂ) ≠ 0 := by simp
  have hmul : ∀ z : Fin 2 → ℂ, (z 0 - z 1 + 1) * q z = F₁ z := fun z ↦ by
    have h := mul_hypDiv_eq_of_vanish h10 (-1) hF₁_anal hF₁_van z
    rwa [show bilinPair (![1, -1] : Fin 2 → ℂ) z - (-1) = z 0 - z 1 + 1 by
      rw [bilinPair_fin2]; simp; ring] at h
  obtain ⟨hQ_ne, hP_clear⟩ := a1SplitD1_clear
  have hsup : a1SplitD1.support = {![1, 2], ![3, 0]} := by
    ext τ
    rw [RationalShiftOp.mem_support_iff, a1SplitD1_def, RationalShiftOp.coeff_add,
      coeff_singleShift, coeff_singleShift, Finset.mem_insert, Finset.mem_singleton]
    have hne : (![1, 2] : Fin 2 → ℂ) ≠ ![3, 0] := by simp
    have hc1 : algebraMap ℂ (RatFuncn 2) 3 * ratLinFactor ![-1, 1] 1 1 ≠ 0 :=
      mul_ne_zero (by norm_num) (ratLinFactor_ne_zero (by simp) 1 1)
    have hc2 : ratLinFactor ![1, -1] 3 (-1) ≠ 0 :=
      ratLinFactor_ne_zero (by simp) 3 (-1)
    by_cases h1 : τ = ![1, 2]
    · subst h1; simp [hne, hc1]
    · by_cases h2 : τ = ![3, 0]
      · subst h2; simp [Ne.symm h1, hc2]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hExt : IsEntireExtension a1SplitD1 p q := by
    rw [isEntireExtension_iff_exists hp_cont]
    refine ⟨hq_anal, _, _, hQ_ne, hP_clear, fun z ↦ ?_⟩
    have hne : (![1, 2] : Fin 2 → ℂ) ≠ ![3, 0] := by simp
    rw [hsup, Finset.sum_pair hne]
    simp only [↓reduceIte, hne.symm, map_mul, MvPolynomial.eval_C, eval_affineLinearForm,
      bilinPair_fin2, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := hmul z
    dsimp only [F₁] at h1
    linear_combination (norm := ring) h1
  refine ⟨q, hExt, hq_anal, fun z hz ↦ ?_⟩
  have hz_p : (z + (![1, -1] : Fin 2 → ℂ)) 0 - (z + (![1, -1] : Fin 2 → ℂ)) 1 + 1 = 3 := by
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]; ring
  have hz_m : (z - (![1, -1] : Fin 2 → ℂ)) 0 - (z - (![1, -1] : Fin 2 → ℂ)) 1 + 1 = -1 := by
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]; ring
  have hp_step := hmul (z + ![1, -1])
  have hm_step := hmul (z - ![1, -1])
  have hv_p : z + (![1, -1] : Fin 2 → ℂ) + ![1, 2] = z + ![2, 1] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hv_m : z - (![1, -1] : Fin 2 → ℂ) + ![3, 0] = z + ![2, 1] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  dsimp only [F₁] at hp_step hm_step
  have hq_p : q (z + ![1, -1]) = 4 * p (z + ![2, 1]) := by
    apply mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
    calc (3 : ℂ) * q (z + ![1, -1])
        = ((z + (![1, -1] : Fin 2 → ℂ)) 0 - (z + (![1, -1] : Fin 2 → ℂ)) 1 + 1) *
            q (z + ![1, -1]) := by rw [hz_p]
      _ = 3 * ((z + (![1, -1] : Fin 2 → ℂ)) 0 - (z + (![1, -1] : Fin 2 → ℂ)) 1 + 2) *
            p (z + ![1, -1] + ![1, 2]) +
          ((z + (![1, -1] : Fin 2 → ℂ)) 0 - (z + (![1, -1] : Fin 2 → ℂ)) 1 - 2) *
            p (z + ![1, -1] + ![3, 0]) := hp_step
      _ = 3 * (4 * p (z + ![2, 1])) := by
        rw [hv_p]
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]
        ring
  have hq_m : q (z - ![1, -1]) = 4 * p (z + ![2, 1]) := by
    apply mul_left_cancel₀ (by norm_num : (-1 : ℂ) ≠ 0)
    calc (-1 : ℂ) * q (z - ![1, -1])
        = ((z - (![1, -1] : Fin 2 → ℂ)) 0 - (z - (![1, -1] : Fin 2 → ℂ)) 1 + 1) *
            q (z - ![1, -1]) := by rw [hz_m]
      _ = 3 * ((z - (![1, -1] : Fin 2 → ℂ)) 0 - (z - (![1, -1] : Fin 2 → ℂ)) 1 + 2) *
            p (z - ![1, -1] + ![1, 2]) +
          ((z - (![1, -1] : Fin 2 → ℂ)) 0 - (z - (![1, -1] : Fin 2 → ℂ)) 1 - 2) *
            p (z - ![1, -1] + ![3, 0]) := hm_step
      _ = -1 * (4 * p (z + ![2, 1])) := by
        rw [hv_m]
        simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]
        ring
  exact hq_p.trans hq_m.symm

/-- Proposition 7.3: $D_1$ admits an entire application on every $p \in \mathcal{R}^a_{A_1}$. -/
theorem hasEntireApplication_a1SplitD1 {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ a1QuasiInvariantSubring) :
    HasEntireApplication a1SplitD1 p :=
  let ⟨q, hExt, _⟩ := a1SplitD1_entire_witness hp; ⟨q, hExt⟩

/-- Proposition 7.3: $D_1(\mathcal{R}^a_{A_1}) \subseteq \mathcal{R}^a_{A_1}$. -/
theorem applyEntire_a1SplitD1_mem_a1QuasiInvariantSubring {p : (Fin 2 → ℂ) → ℂ}
    (hp : p ∈ a1QuasiInvariantSubring) :
    applyEntire a1SplitD1 p ∈ a1QuasiInvariantSubring := by
  obtain ⟨q, hExt, hq⟩ := a1SplitD1_entire_witness hp
  rwa [hExt.applyEntire_eq]

private lemma isEntireExtension_mapShiftOp {w : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)}
    {D : RationalShiftOp 2} {p q : (Fin 2 → ℂ) → ℂ} (hp_cont : Continuous p)
    (hExt : IsEntireExtension D p q) :
    IsEntireExtension (mapShiftOp w D) (fun z ↦ p (w.symm z)) (fun z ↦ q (w.symm z)) := by
  classical
  let wCLM : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := w.symm.toLinearMap.toContinuousLinearMap
  have hqw_anal : AnalyticOnNhd ℂ (fun z ↦ q (w.symm z)) Set.univ := fun z _ ↦
    (hExt.1 (w.symm z) (mem_univ _)).comp_of_eq (wCLM.analyticAt z) rfl
  have hpw_cont : Continuous fun z ↦ p (w.symm z) := hp_cont.comp wCLM.continuous
  obtain ⟨Q, P, hQ_ne, hP_clear⟩ := exists_commonDenom D
  have hQ'_ne : polyMapLinearEquiv w Q ≠ 0 :=
    (map_ne_zero_iff _ (polyMapLinearEquiv w).injective).mpr hQ_ne
  let P' : (Fin 2 → ℂ) → MvPolynomial (Fin 2) ℂ := fun ν ↦ polyMapLinearEquiv w (P (w.symm ν))
  have hcoeff : ∀ ν : Fin 2 → ℂ,
      (mapShiftOp w D).coeff ν = ratMapLinearEquiv w (D.coeff (w.symm ν)) := fun ν ↦ by
    rw [mapShiftOp_def, RationalShiftOp.coeff_finset_sum]
    by_cases hmem : w.symm ν ∈ D.support
    · rw [Finset.sum_eq_single (w.symm ν)]
      · simp
      · intro τ _ hτ
        rw [coeff_singleShift,
          ite_eq_right_iff.mpr (fun heq ↦ absurd (by rw [← heq, w.symm_apply_apply]) hτ)]
      · intro h; exact (h hmem).elim
    · rw [D.coeff_eq_zero_of_notMem_support hmem, map_zero]
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      rw [coeff_singleShift,
        ite_eq_right_iff.mpr (fun heq ↦ absurd (by rw [← heq, w.symm_apply_apply]; exact hτ)
          hmem)]
  have hclear' : ∀ ν ∈ (mapShiftOp w D).support,
      (mapShiftOp w D).coeff ν *
          algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (polyMapLinearEquiv w Q) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P' ν) := fun ν _ ↦ by
    rw [hcoeff ν, ← ratMapLinearEquiv_algebraMap, ← map_mul, hP_clear (w.symm ν),
      ratMapLinearEquiv_algebraMap]
  have hsup' : (mapShiftOp w D).support = D.support.image w := by
    ext ν
    rw [RationalShiftOp.mem_support_iff, hcoeff ν,
      map_ne_zero_iff _ (ratMapLinearEquiv w).injective,
      ← RationalShiftOp.mem_support_iff, Finset.mem_image]
    exact ⟨fun h ↦ ⟨w.symm ν, h, w.apply_symm_apply ν⟩,
      fun ⟨τ, hτ, h⟩ ↦ by rwa [← h, w.symm_apply_apply]⟩
  rw [isEntireExtension_iff_exists hpw_cont]
  refine ⟨hqw_anal, polyMapLinearEquiv w Q, P', hQ'_ne, hclear', fun z ↦ ?_⟩
  rw [eval_polyMapLinearEquiv, hExt.2 Q P hQ_ne (fun τ _ ↦ hP_clear τ) (w.symm z), hsup',
    Finset.sum_image (fun a _ b _ h ↦ w.injective h)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [P', eval_polyMapLinearEquiv, w.symm_apply_apply, map_add]

private lemma comp_swap2Equiv_mem_a1QuasiInvariantSubring {p : (Fin 2 → ℂ) → ℂ}
    (hp : p ∈ a1QuasiInvariantSubring) :
    (fun z ↦ p (swap2Equiv z)) ∈ a1QuasiInvariantSubring := by
  let wCLM : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := swap2Equiv.toLinearMap.toContinuousLinearMap
  refine ⟨fun z _ ↦ (hp.1 (swap2Equiv z) (mem_univ _)).comp_of_eq (wCLM.analyticAt z) rfl,
    fun z hz ↦ ?_⟩
  have h1 : swap2Equiv (z + ![1, -1]) = swap2Equiv z - ![1, -1] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [swap2Equiv_apply, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring
  have h2 : swap2Equiv (z - ![1, -1]) = swap2Equiv z + ![1, -1] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [swap2Equiv_apply, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring
  have hsw : (swap2Equiv z) 0 = (swap2Equiv z) 1 := by simp [hz]
  dsimp only
  rw [h1, h2, (hp.2 (swap2Equiv z) hsw).symm]

/-- Proposition 7.3: $D_2$ admits an entire application on every $p \in \mathcal{R}^a_{A_1}$. -/
theorem hasEntireApplication_a1SplitD2 {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ a1QuasiInvariantSubring) :
    HasEntireApplication a1SplitD2 p := by
  let p' : (Fin 2 → ℂ) → ℂ := fun z ↦ p (swap2Equiv z)
  have hp' : p' ∈ a1QuasiInvariantSubring := comp_swap2Equiv_mem_a1QuasiInvariantSubring hp
  have hp'_cont : Continuous p' :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp'.1 z (mem_univ z)).continuousAt
  have hExt := isEntireExtension_mapShiftOp (w := swap2Equiv) hp'_cont
    (applyEntire_spec (hasEntireApplication_a1SplitD1 hp'))
  rw [mapShiftOp_a1SplitD1] at hExt
  have hfn : (fun z ↦ p' (swap2Equiv.symm z)) = p := by
    ext z; simp only [p', swap2Equiv_symm, swap2Equiv_apply]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hfn] at hExt
  exact ⟨_, hExt⟩

/-- Proposition 7.3: $D_2(\mathcal{R}^a_{A_1}) \subseteq \mathcal{R}^a_{A_1}$. -/
theorem applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring {p : (Fin 2 → ℂ) → ℂ}
    (hp : p ∈ a1QuasiInvariantSubring) :
    applyEntire a1SplitD2 p ∈ a1QuasiInvariantSubring := by
  let p' : (Fin 2 → ℂ) → ℂ := fun z ↦ p (swap2Equiv z)
  have hp' : p' ∈ a1QuasiInvariantSubring := comp_swap2Equiv_mem_a1QuasiInvariantSubring hp
  have hp'_cont : Continuous p' :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp'.1 z (mem_univ z)).continuousAt
  have hExt := isEntireExtension_mapShiftOp (w := swap2Equiv) hp'_cont
    (applyEntire_spec (hasEntireApplication_a1SplitD1 hp'))
  rw [mapShiftOp_a1SplitD1] at hExt
  have hfn : (fun z ↦ p' (swap2Equiv.symm z)) = p := by
    ext z; simp only [p', swap2Equiv_symm, swap2Equiv_apply]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hfn] at hExt
  rw [hExt.applyEntire_eq]
  simpa using comp_swap2Equiv_mem_a1QuasiInvariantSubring
    (applyEntire_a1SplitD1_mem_a1QuasiInvariantSubring hp')

/-- Proposition 7.3: $\widehat{D}_0$ admits an entire application on every
$p \in \mathcal{R}^a_{A_1}$. -/
theorem hasEntireApplication_a1HatD0 {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ a1QuasiInvariantSubring) :
    HasEntireApplication a1HatD0 p := by
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp.1 z (mem_univ z)).continuousAt
  rw [a1HatD0_eq_add]
  exact (hasEntireApplication_a1SplitD1 hp).add hp_cont (hasEntireApplication_a1SplitD2 hp)

/-- Proposition 7.3: $\widehat{D}_0(\mathcal{R}^a_{A_1}) \subseteq \mathcal{R}^a_{A_1}$. -/
theorem applyEntire_a1HatD0_mem_a1QuasiInvariantSubring {p : (Fin 2 → ℂ) → ℂ}
    (hp : p ∈ a1QuasiInvariantSubring) :
    applyEntire a1HatD0 p ∈ a1QuasiInvariantSubring := by
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp.1 z (mem_univ z)).continuousAt
  rw [a1HatD0_eq_add,
    applyEntire_add hp_cont (hasEntireApplication_a1SplitD1 hp) (hasEntireApplication_a1SplitD2 hp)]
  exact a1QuasiInvariantSubring.add_mem
    (applyEntire_a1SplitD1_mem_a1QuasiInvariantSubring hp)
    (applyEntire_a1SplitD2_mem_a1QuasiInvariantSubring hp)

private lemma a1MslD_clear :
    let Q := affineLinearForm ![1, -1] 0
    let P : (Fin 2 → ℂ) → MvPolynomial (Fin 2) ℂ := fun τ ↦
      if τ = ![2, 0] then affineLinearForm ![1, -1] 2
      else if τ = ![0, 2] then affineLinearForm ![1, -1] (-2) else 0
    Q ≠ 0 ∧ ∀ τ ∈ a1MslD.support,
      a1MslD.coeff τ * algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) Q =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (P τ) := by
  classical
  have h10 : (![1, -1] : Fin 2 → ℂ) ≠ 0 := by simp
  have hn10 : (![-1, 1] : Fin 2 → ℂ) ≠ 0 := by simp
  refine ⟨affineLinearForm_ne_zero h10 0, fun τ _ ↦ ?_⟩
  rw [a1MslD_def, RationalShiftOp.coeff_add, coeff_singleShift, coeff_singleShift]
  have hne : (![2, 0] : Fin 2 → ℂ) ≠ ![0, 2] := by simp
  dsimp only
  by_cases h1 : τ = ![2, 0]
  · subst h1
    simp only [↓reduceIte, hne.symm, add_zero]
    rw [ratLinFactor_eq_div (n := 2) h10]
    have hd : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (affineLinearForm ![1, -1] 0) ≠
        0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero h10 0)
    rw [zero_add, div_mul_cancel₀ _ hd]
  · by_cases h2 : τ = ![0, 2]
    · subst h2
      simp only [h1, hne, ↓reduceIte, zero_add]
      rw [ratLinFactor_eq_div (n := 2) hn10,
        show affineLinearForm (![-1, 1] : Fin 2 → ℂ) (0 + 2) =
            -affineLinearForm (![1, -1] : Fin 2 → ℂ) (-2) by
          rw [← affineLinearForm_neg]
          congr 1
          · ext i; fin_cases i <;> simp
          · ring,
        show affineLinearForm (![-1, 1] : Fin 2 → ℂ) 0 =
            -affineLinearForm (![1, -1] : Fin 2 → ℂ) 0 by
          rw [← affineLinearForm_neg]
          congr 1
          · ext i; fin_cases i <;> simp
          · ring,
        map_neg, map_neg, neg_div_neg_eq]
      have hd : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (affineLinearForm ![1, -1] 0) ≠
          0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (affineLinearForm_ne_zero h10 0)
      rw [div_mul_cancel₀ _ hd]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma a1MslD_entire_witness {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ a1QuasiInvariantSubring) :
    ∃ q : (Fin 2 → ℂ) → ℂ, IsEntireExtension a1MslD p q ∧ q ∈ a1QuasiInvariantSubring := by
  classical
  have hp_anal : AnalyticOnNhd ℂ p Set.univ := (mem_a1QuasiInvariantSubring.mp hp).1
  have hp_sym : ∀ z : Fin 2 → ℂ, z 0 = z 1 → p (z + ![1, -1]) = p (z - ![1, -1]) :=
    (mem_a1QuasiInvariantSubring.mp hp).2
  have hp_cont : Continuous p :=
    continuous_iff_continuousAt.mpr fun z ↦ (hp_anal z (mem_univ z)).continuousAt
  let F := fun z : Fin 2 → ℂ ↦ (z 0 - z 1 - 2) * p (z + ![2, 0]) + (z 0 - z 1 + 2) * p (z + ![0, 2])
  have hF_anal : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ by
    have hz01 : AnalyticAt ℂ (fun y : Fin 2 → ℂ ↦ y 0 - y 1) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt z |>.sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt z)
    have h1 : AnalyticAt ℂ (fun y : Fin 2 → ℂ ↦ (y 0 - y 1 - 2) * p (y + ![2, 0])) z :=
      (hz01.sub analyticAt_const).mul
        ((hp_anal (z + ![2, 0]) (mem_univ _)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
    have h2 : AnalyticAt ℂ (fun y : Fin 2 → ℂ ↦ (y 0 - y 1 + 2) * p (y + ![0, 2])) z :=
      (hz01.add analyticAt_const).mul
        ((hp_anal (z + ![0, 2]) (mem_univ _)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
    exact h1.add h2
  have hF_van : ∀ z : Fin 2 → ℂ, bilinPair ![1, -1] z = 0 → F z = 0 := fun z hz ↦ by
    have hz01 : z 0 = z 1 := by
      rw [bilinPair_fin2] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
      linear_combination hz
    let w : Fin 2 → ℂ := z + ![1, 1]
    have hw01 : w 0 = w 1 := by
      simp only [w, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz01]
    have hwp : w + ![1, -1] = z + ![2, 0] := by
      funext i; revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp only [w, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
    have hwm : w - ![1, -1] = z + ![0, 2] := by
      funext i; revert i
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
        simp only [w, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> ring
    have hpeq : p (z + ![2, 0]) = p (z + ![0, 2]) := by rw [← hwp, ← hwm, hp_sym w hw01]
    dsimp only [F]; rw [hz01, hpeq]; ring
  let q := hypDiv ![1, -1] 0 F
  have hq_anal : AnalyticOnNhd ℂ q Set.univ := analyticOnNhd_hypDiv ![1, -1] 0 hF_anal
  have h10 : (![1, -1] : Fin 2 → ℂ) ≠ 0 := by simp
  have hmul : ∀ z : Fin 2 → ℂ, (z 0 - z 1) * q z = F z := fun z ↦ by
    have h := mul_hypDiv_eq_of_vanish h10 0 hF_anal hF_van z
    rwa [show bilinPair (![1, -1] : Fin 2 → ℂ) z - 0 = z 0 - z 1 by
      rw [bilinPair_fin2]; simp; ring] at h
  obtain ⟨hQ_ne, hP_clear⟩ := a1MslD_clear
  have hsup : a1MslD.support = {![2, 0], ![0, 2]} := by
    ext τ
    rw [RationalShiftOp.mem_support_iff, a1MslD_def, RationalShiftOp.coeff_add,
      coeff_singleShift, coeff_singleShift, Finset.mem_insert, Finset.mem_singleton]
    have hne : (![2, 0] : Fin 2 → ℂ) ≠ ![0, 2] := by simp
    have hc1 : ratLinFactor ![1, -1] 2 0 ≠ 0 := ratLinFactor_ne_zero h10 2 0
    have hc2 : ratLinFactor ![-1, 1] 2 0 ≠ 0 :=
      ratLinFactor_ne_zero (by simp) 2 0
    by_cases h1 : τ = ![2, 0]
    · subst h1; simp [hne, hc1]
    · by_cases h2 : τ = ![0, 2]
      · subst h2; simp [Ne.symm h1, hc2]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hExt : IsEntireExtension a1MslD p q := by
    rw [isEntireExtension_iff_exists hp_cont]
    refine ⟨hq_anal, _, _, hQ_ne, hP_clear, fun z ↦ ?_⟩
    have hne : (![2, 0] : Fin 2 → ℂ) ≠ ![0, 2] := by simp
    rw [hsup, Finset.sum_pair hne]
    simp only [↓reduceIte, hne.symm, eval_affineLinearForm, bilinPair_fin2,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := hmul z
    dsimp only [F] at h1
    linear_combination (norm := ring) h1
  refine ⟨q, hExt, hq_anal, fun z hz ↦ ?_⟩
  have hz_p : (z + (![1, -1] : Fin 2 → ℂ)) 0 - (z + (![1, -1] : Fin 2 → ℂ)) 1 = 2 := by
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]; ring
  have hz_m : (z - (![1, -1] : Fin 2 → ℂ)) 0 - (z - (![1, -1] : Fin 2 → ℂ)) 1 = -2 := by
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]; ring
  have hp_step := hmul (z + ![1, -1])
  have hm_step := hmul (z - ![1, -1])
  have hv_p : z + (![1, -1] : Fin 2 → ℂ) + ![0, 2] = z + ![1, 1] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hv_m : z - (![1, -1] : Fin 2 → ℂ) + ![2, 0] = z + ![1, 1] := by
    funext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  dsimp only [F] at hp_step hm_step
  have hq_p : q (z + ![1, -1]) = 2 * p (z + ![1, 1]) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    calc (2 : ℂ) * q (z + ![1, -1])
        = ((z + (![1, -1] : Fin 2 → ℂ)) 0 - (z + (![1, -1] : Fin 2 → ℂ)) 1) *
            q (z + ![1, -1]) := by rw [hz_p]
      _ = ((z + (![1, -1] : Fin 2 → ℂ)) 0 - (z + (![1, -1] : Fin 2 → ℂ)) 1 - 2) *
            p (z + ![1, -1] + ![2, 0]) +
          ((z + (![1, -1] : Fin 2 → ℂ)) 0 - (z + (![1, -1] : Fin 2 → ℂ)) 1 + 2) *
            p (z + ![1, -1] + ![0, 2]) := hp_step
      _ = 2 * (2 * p (z + ![1, 1])) := by
        rw [hv_p]
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]
        ring
  have hq_m : q (z - ![1, -1]) = 2 * p (z + ![1, 1]) := by
    apply mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0)
    calc (-2 : ℂ) * q (z - ![1, -1])
        = ((z - (![1, -1] : Fin 2 → ℂ)) 0 - (z - (![1, -1] : Fin 2 → ℂ)) 1) *
            q (z - ![1, -1]) := by rw [hz_m]
      _ = ((z - (![1, -1] : Fin 2 → ℂ)) 0 - (z - (![1, -1] : Fin 2 → ℂ)) 1 - 2) *
            p (z - ![1, -1] + ![2, 0]) +
          ((z - (![1, -1] : Fin 2 → ℂ)) 0 - (z - (![1, -1] : Fin 2 → ℂ)) 1 + 2) *
            p (z - ![1, -1] + ![0, 2]) := hm_step
      _ = -2 * (2 * p (z + ![1, 1])) := by
        rw [hv_m]
        simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz]
        ring
  exact hq_p.trans hq_m.symm

/-- $D^{\mathrm{msl}}$ admits an entire application on every $p \in \mathcal{R}^a_{A_1}$. -/
theorem hasEntireApplication_a1MslD {p : (Fin 2 → ℂ) → ℂ} (hp : p ∈ a1QuasiInvariantSubring) :
    HasEntireApplication a1MslD p :=
  let ⟨q, hExt, _⟩ := a1MslD_entire_witness hp; ⟨q, hExt⟩

/-- $D^{\mathrm{msl}}(\mathcal{R}^a_{A_1}) \subseteq \mathcal{R}^a_{A_1}$. -/
theorem applyEntire_a1MslD_mem_a1QuasiInvariantSubring {p : (Fin 2 → ℂ) → ℂ}
    (hp : p ∈ a1QuasiInvariantSubring) :
    applyEntire a1MslD p ∈ a1QuasiInvariantSubring := by
  obtain ⟨q, hExt, hq⟩ := a1MslD_entire_witness hp
  rwa [hExt.applyEntire_eq]

end RingPreservation

end Papers.arxiv_2204_03677

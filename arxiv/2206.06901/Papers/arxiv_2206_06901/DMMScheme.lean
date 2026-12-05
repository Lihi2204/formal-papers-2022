module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey McGregor, Andy T. S. Wan,
   "Improving sampling efficacy on high dimensional distributions with thin high density regions
   using Conservative Hamiltonian Monte Carlo", arXiv:2206.06901,
   https://arxiv.org/abs/2206.06901, DOI: https://doi.org/10.1093/pnasnexus/pgag178. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Leapfrog.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Symmetrized Discrete Multiplier Method Scheme for Conservative HMC

Ordered coordinate splice vectors, `dslope`-guarded symmetrized divided-difference forces,
the implicit Discrete Multiplier Method (DMM) one-step integrator, exact energy conservation,
$R$-reversibility and multi-step composition invariance, Banach fixed-point contraction of the
implicit solver, and global existence-uniqueness for the quartic generalized Gaussian benchmark on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`.

## Main declarations

* **Ordered splice vectors**: `dmmUpperSplice`, `dmmLowerSplice`,
  `dmmLowerSplice_eq_dmmUpperSplice_swap`, `dmmUpperSplice_succ_sub_castSucc`,
  `dmmLowerSplice_castSucc_sub_succ`, `dmmUpperSplice_succ_add_castSucc_add_dmmLowerSplice`.
* **Symmetrized divided-difference force**: `dmmUpperSlice`, `dmmLowerSlice`, `dmmForce`,
  `dmmForce_apply_of_ne`, `sub_mul_dmmForce_apply`, `inner_sub_dmmForce`, `dmmForce_swap`,
  `dmmForce_self`, `dmmForce_self_of_differentiableAt`, `dmmForce_hmcKineticEnergy`,
  `dmmForce_hmcKineticEnergy_apply`.
* **Symmetrized DMM step, energy preservation, and $R$-reversibility**: `IsDMMStep`,
  `isDMMStep_iff_forall_coord`, `separableHamiltonian_eq_of_isDMMStep`,
  `isDMMStep_momentumFlip_iff`, `isDMMStep_neg_step_iff`,
  `momentumFlip_comp_of_forall_isDMMStep_iff`, `bijective_of_forall_isDMMStep_iff`, `dmmMap`,
  `separableHamiltonian_dmmMap`, `separableHamiltonian_iterate_dmmMap`,
  `momentumFlip_comp_dmmMap_comp_momentumFlip_comp_dmmMap`,
  `comp_iterate_comp_eq_id_of_involutive`, `bijective_of_comp_involutive`,
  `momentumFlip_comp_iterate_dmmMap_comp_momentumFlip_comp_iterate`.
* **Fixed-point iteration and quartic generalized Gaussian**: `dmmFixedPointStep`,
  `isFixedPt_dmmFixedPointStep_iff`, `contractingWith_dmmFixedPointStep`,
  `existsUnique_isDMMStep_of_lipschitzWith`, `tendsto_iterate_dmmFixedPointStep`,
  `dist_iterate_dmmFixedPointStep_dmmMap_le`, `quarticPotential`,
  `dmmForce_quarticPotential_apply`, `isDMMStep_one_quarticPotential_iff`,
  `existsUnique_isDMMStep_one_quarticPotential`.

## Source correspondence

* `main.tex`:
  * Section 1.1 (`\label{Background}`, `\eqref{Hamiltonian}`, `\eqref{Hamil}`, `\eqref{Leapfrog}`):
    reuses `ProbabilityTheory.hmcKineticEnergy`, `ProbabilityTheory.separableHamiltonian`,
    `ProbabilityTheory.IsHamiltonianTrajectory`, `ProbabilityTheory.momentumFlip`, and
    `ProbabilityTheory.leapfrogTrajectory` from
    `PaperLib.Probability.MonteCarlo.Leapfrog.Basic`.
  * Section 2.1 (`\eqref{hat}`): `dmmUpperSplice`, `dmmUpperSplice_def`, `dmmUpperSplice_apply`,
    `dmmUpperSplice_zero`, `dmmUpperSplice_last`, `dmmLowerSplice`, `dmmLowerSplice_def`,
    `dmmLowerSplice_apply`, `dmmLowerSplice_zero`, `dmmLowerSplice_last`,
    `dmmLowerSplice_eq_dmmUpperSplice_swap`, `dmmUpperSplice_succ_sub_castSucc`,
    `dmmLowerSplice_castSucc_sub_succ`, `dmmUpperSplice_add_dmmLowerSplice`,
    `dmmUpperSplice_succ_add_castSucc_add_dmmLowerSplice`.
  * Section 2.2 (`\eqref{F}`) & Appendix A.1 (`\label{app:calc DMM Scheme}`,
    `\eqref{GenCHMCScheme}`): `dmmUpperSlice`, `dmmLowerSlice`, `dmmForce`, `dmmForce_def`,
    `dmmForce_apply`, `dmmUpperSlice_apply_left`, `dmmUpperSlice_apply_right`,
    `dmmLowerSlice_apply_left`, `dmmLowerSlice_apply_right`,
    `dmmLowerSlice_eq_dmmUpperSlice_swap`, `dmmForce_apply_of_ne`, `sub_mul_dmmForce_apply`,
    `inner_sub_dmmForce`, `dmmForce_swap`, `dmmForce_self`, `dmmForce_self_of_differentiableAt`,
    `dmmForce_hmcKineticEnergy`, `dmmForce_hmcKineticEnergy_apply`.
  * Section 2.1 (`\eqref{CHMCScheme}`), Lemma 2.1 (`\label{ep proof}`), Appendix A.2
    (`\label{app:ep proof}`): `IsDMMStep`, `isDMMStep_def`, `isDMMStep_iff_forall_coord`,
    `separableHamiltonian_eq_of_isDMMStep`, `separableHamiltonian_dmmMap`,
    `separableHamiltonian_iterate_dmmMap`.
  * Lemma 2.2 (`\label{Rrev}`), Appendix A.3 (`\label{app:Rrev}`, `\eqref{PsiInv}`,
    `\eqref{Rev}`): `isDMMStep_momentumFlip_iff`, `isDMMStep_neg_step_iff`,
    `momentumFlip_comp_of_forall_isDMMStep_iff`,
    `leftInverse_momentumFlip_comp_of_forall_isDMMStep_iff`,
    `rightInverse_momentumFlip_comp_of_forall_isDMMStep_iff`,
    `bijective_of_forall_isDMMStep_iff`, `dmmMap`, `dmmMap_def`, `isDMMStep_dmmMap_of_exists`,
    `dmmMap_eq_iff_isDMMStep`,
    `momentumFlip_comp_dmmMap_comp_momentumFlip_comp_dmmMap`.
  * Corollary 2.3 (`\label{Rrev comp}`), Appendix A.4 (`\label{app:Rrev comp}`):
    `comp_iterate_comp_eq_id_of_involutive`, `bijective_of_comp_involutive`,
    `momentumFlip_comp_iterate_dmmMap_comp_momentumFlip_comp_iterate`.
  * Section 3.1 (`\eqref{FPI}`): `dmmFixedPointStep`, `dmmFixedPointStep_def`,
    `isFixedPt_dmmFixedPointStep_iff`, `lipschitzWith_dmmFixedPointStep`,
    `contractingWith_dmmFixedPointStep`, `existsUnique_isDMMStep_of_contractingWith`,
    `existsUnique_isDMMStep_of_lipschitzWith`,
    `tendsto_iterate_dmmFixedPointStep_of_contractingWith`,
    `tendsto_iterate_dmmFixedPointStep`,
    `dist_iterate_dmmFixedPointStep_dmmMap_le_of_contractingWith`,
    `dist_iterate_dmmFixedPointStep_dmmMap_le`.
  * Section 4.1 (`\label{sec:numerics}`, `\eqref{eq:CHMCQuad}`): `quarticPotential`,
    `quarticPotential_def`, `dmmForce_quarticPotential`, `dmmForce_quarticPotential_apply`,
    `isDMMStep_one_quarticPotential_iff`, `existsUnique_isDMMStep_one_quarticPotential`,
    `isDMMStep_dmmMap_one_quarticPotential`, `dmmMap_one_quarticPotential_eq_iff`,
    `momentumFlip_comp_iterate_dmmMap_one_quarticPotential`.

-/

@[expose] public section

open Filter InnerProductSpace NNReal ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_06901

/-! ### 1. Ordered Splice Vectors -/

section OrderedSplices

/-- Upper coordinate splice $\hat{\boldsymbol{Q}}^k \in \ell^2(\mathrm{Fin}\, d)$ taking $Q_j$ on
the first $k$ coordinates (`j.val < k.val`) and $q_j$ on the remaining coordinates. -/
def dmmUpperSplice {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if j.val < k.val then Q j else q j

/-- Definitional unfolding of `ProbabilityTheory.dmmUpperSplice`. -/
theorem dmmUpperSplice_def {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1)) :
    dmmUpperSplice q Q k = WithLp.toLp 2 fun j ↦ if j.val < k.val then Q j else q j := rfl

/-- Coordinate evaluation of `ProbabilityTheory.dmmUpperSplice`. -/
@[simp, grind =]
theorem dmmUpperSplice_apply {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1))
    (j : Fin d) :
    dmmUpperSplice q Q k j = if j.val < k.val then Q j else q j := rfl

/-- Lower coordinate splice $\hat{\boldsymbol{q}}^k \in \ell^2(\mathrm{Fin}\, d)$ taking $q_j$ on
the first $k$ coordinates (`j.val < k.val`) and $Q_j$ on the remaining coordinates. -/
def dmmLowerSplice {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if j.val < k.val then q j else Q j

/-- Definitional unfolding of `ProbabilityTheory.dmmLowerSplice`. -/
theorem dmmLowerSplice_def {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1)) :
    dmmLowerSplice q Q k = WithLp.toLp 2 fun j ↦ if j.val < k.val then q j else Q j := rfl

/-- Coordinate evaluation of `ProbabilityTheory.dmmLowerSplice`. -/
@[simp, grind =]
theorem dmmLowerSplice_apply {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1))
    (j : Fin d) :
    dmmLowerSplice q Q k j = if j.val < k.val then q j else Q j := rfl

/-- Endpoint identity $\hat{\boldsymbol{Q}}^0 = \boldsymbol{q}$. -/
@[simp, grind =]
theorem dmmUpperSplice_zero {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) :
    dmmUpperSplice q Q 0 = q := by
  ext j
  simp

/-- Endpoint identity $\hat{\boldsymbol{Q}}^d = \boldsymbol{Q}$. -/
@[simp, grind =]
theorem dmmUpperSplice_last {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) :
    dmmUpperSplice q Q (Fin.last d) = Q := by
  ext j
  simp [Fin.val_last, j.isLt]

/-- Endpoint identity $\hat{\boldsymbol{q}}^0 = \boldsymbol{Q}$. -/
@[simp, grind =]
theorem dmmLowerSplice_zero {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) :
    dmmLowerSplice q Q 0 = Q := by
  ext j
  simp

/-- Endpoint identity $\hat{\boldsymbol{q}}^d = \boldsymbol{q}$. -/
@[simp, grind =]
theorem dmmLowerSplice_last {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) :
    dmmLowerSplice q Q (Fin.last d) = q := by
  ext j
  simp [Fin.val_last, j.isLt]

/-- Self-splice identity for `ProbabilityTheory.dmmUpperSplice`. -/
@[simp, grind =]
theorem dmmUpperSplice_self {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1)) :
    dmmUpperSplice q q k = q := by
  ext j
  simp

/-- Self-splice identity for `ProbabilityTheory.dmmLowerSplice`. -/
@[simp, grind =]
theorem dmmLowerSplice_self {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) (k : Fin (d + 1)) :
    dmmLowerSplice q q k = q := by
  ext j
  simp

/-- Swap duality $\hat{\boldsymbol{q}}^k(q, Q) = \hat{\boldsymbol{Q}}^k(Q, q)$ between lower and
upper splice vectors. -/
theorem dmmLowerSplice_eq_dmmUpperSplice_swap {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d))
    (k : Fin (d + 1)) :
    dmmLowerSplice q Q k = dmmUpperSplice Q q k := rfl

/-- Single-coordinate step difference
$\hat{\boldsymbol{Q}}^{i+1} - \hat{\boldsymbol{Q}}^i = (Q_i - q_i)\boldsymbol{e}_i$. -/
theorem dmmUpperSplice_succ_sub_castSucc {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmUpperSplice q Q i.succ - dmmUpperSplice q Q i.castSucc =
      (Q i - q i) • EuclideanSpace.single i 1 := by
  ext j
  simp only [PiLp.sub_apply, dmmUpperSplice_apply, Fin.val_succ, Fin.val_castSucc, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  rcases lt_trichotomy j.val i.val with hlt | heq | hgt
  · have hlt' : j.val < i.val + 1 := Nat.lt_succ_of_lt hlt
    have hne : j ≠ i := fun h ↦ hlt.ne (congrArg Fin.val h)
    simp [hlt, hlt', hne]
  · have hji : j = i := Fin.ext heq
    subst hji
    simp
  · have hnlt : ¬ j.val < i.val := not_lt.mpr hgt.le
    have hnlt' : ¬ j.val < i.val + 1 := not_lt.mpr hgt
    have hne : j ≠ i := fun h ↦ hgt.ne' (congrArg Fin.val h)
    simp [hnlt, hnlt', hne]

/-- Single-coordinate step difference
$\hat{\boldsymbol{q}}^i - \hat{\boldsymbol{q}}^{i+1} = (Q_i - q_i)\boldsymbol{e}_i$. -/
theorem dmmLowerSplice_castSucc_sub_succ {d : ℕ} (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmLowerSplice q Q i.castSucc - dmmLowerSplice q Q i.succ =
      (Q i - q i) • EuclideanSpace.single i 1 := by
  have h := dmmUpperSplice_succ_sub_castSucc Q q i
  rw [← dmmLowerSplice_eq_dmmUpperSplice_swap, ← dmmLowerSplice_eq_dmmUpperSplice_swap] at h
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) h
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
  linarith

/-- Complementary splice sum $\hat{\boldsymbol{P}}^k + \hat{\boldsymbol{p}}^k = \boldsymbol{P} +
\boldsymbol{p}$ at any split index $k$. -/
@[simp, grind =]
theorem dmmUpperSplice_add_dmmLowerSplice {d : ℕ} (p P : EuclideanSpace ℝ (Fin d))
    (k : Fin (d + 1)) :
    dmmUpperSplice p P k + dmmLowerSplice p P k = P + p := by
  ext j
  simp only [PiLp.add_apply, dmmUpperSplice_apply, dmmLowerSplice_apply]
  split_ifs <;> ring

/-- Four-term splice sum identity
$\hat{\boldsymbol{P}}^{i+1} + \hat{\boldsymbol{P}}^i + \hat{\boldsymbol{p}}^i +
\hat{\boldsymbol{p}}^{i+1} = 2(\boldsymbol{P} + \boldsymbol{p})$. -/
theorem dmmUpperSplice_succ_add_castSucc_add_dmmLowerSplice {d : ℕ}
    (p P : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmUpperSplice p P i.succ + dmmUpperSplice p P i.castSucc +
        dmmLowerSplice p P i.castSucc + dmmLowerSplice p P i.succ =
      (2 : ℝ) • (P + p) := by
  calc
    dmmUpperSplice p P i.succ + dmmUpperSplice p P i.castSucc +
        dmmLowerSplice p P i.castSucc + dmmLowerSplice p P i.succ
      = (dmmUpperSplice p P i.succ + dmmLowerSplice p P i.succ) +
          (dmmUpperSplice p P i.castSucc + dmmLowerSplice p P i.castSucc) := by abel
    _ = (P + p) + (P + p) := by rw [dmmUpperSplice_add_dmmLowerSplice,
        dmmUpperSplice_add_dmmLowerSplice]
    _ = (2 : ℝ) • (P + p) := (two_smul ℝ (P + p)).symm

end OrderedSplices

/-! ### 2. Symmetrized Divided-Difference Force and Quadratic Kinetic Simplification -/

section DMMForce

private lemma sum_fin_succ_sub_castSucc {d : ℕ} (f : Fin (d + 1) → ℝ) :
    ∑ i : Fin d, (f i.succ - f i.castSucc) = f (Fin.last d) - f 0 := by
  induction d with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.last_zero, sub_self]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∑ i : Fin d, (f i.castSucc.succ - f i.castSucc.castSucc) =
        f (Fin.last d).castSucc - f 0 := by
      simpa only [Fin.castSucc_succ, Fin.castSucc_zero] using ih (fun k ↦ f k.castSucc)
    rw [hstep, Fin.succ_last]
    ring

private lemma dslope_comm (f : ℝ → ℝ) (a b : ℝ) : dslope f a b = dslope f b a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · rw [dslope_of_ne f hab.symm, dslope_of_ne f hab, slope_comm]

private lemma update_ofLp_eq_add_smul_single {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (t : ℝ) :
    WithLp.toLp 2 (Function.update u.ofLp i t) = u + (t - u i) • EuclideanSpace.single i 1 := by
  ext j
  simp only [Function.update_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- One-dimensional upper coordinate slice
$t \mapsto U(Q_0, \dots, Q_{i-1}, t, q_{i+1}, \dots, q_{d-1})$ along coordinate $i$. -/
def dmmUpperSlice {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) : ℝ :=
  U (WithLp.toLp 2 (Function.update (dmmUpperSplice q Q i.castSucc).ofLp i t))

/-- Definitional unfolding of `ProbabilityTheory.dmmUpperSlice`. -/
theorem dmmUpperSlice_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    dmmUpperSlice U q Q i t =
      U (WithLp.toLp 2 (Function.update (dmmUpperSplice q Q i.castSucc).ofLp i t)) := rfl

/-- One-dimensional lower coordinate slice
$t \mapsto U(q_0, \dots, q_{i-1}, t, Q_{i+1}, \dots, Q_{d-1})$ along coordinate $i$. -/
def dmmLowerSlice {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) : ℝ :=
  U (WithLp.toLp 2 (Function.update (dmmLowerSplice q Q i.succ).ofLp i t))

/-- Definitional unfolding of `ProbabilityTheory.dmmLowerSlice`. -/
theorem dmmLowerSlice_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    dmmLowerSlice U q Q i t =
      U (WithLp.toLp 2 (Function.update (dmmLowerSplice q Q i.succ).ofLp i t)) := rfl

/-- Symmetrized DMM divided-difference force $\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q}) \in
\ell^2(\mathrm{Fin}\, d)$, guarded on each coordinate diagonal $Q_i = q_i$ via `dslope`. -/
noncomputable def dmmForce {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    dslope (dmmUpperSlice U q Q i) (q i) (Q i) + dslope (dmmLowerSlice U q Q i) (q i) (Q i)

/-- Definitional unfolding of `ProbabilityTheory.dmmForce`. -/
theorem dmmForce_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) :
    dmmForce U Q q = WithLp.toLp 2 fun i ↦
      dslope (dmmUpperSlice U q Q i) (q i) (Q i) +
        dslope (dmmLowerSlice U q Q i) (q i) (Q i) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.dmmForce`. -/
@[simp, grind =]
theorem dmmForce_apply {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmForce U Q q i =
      dslope (dmmUpperSlice U q Q i) (q i) (Q i) +
        dslope (dmmLowerSlice U q Q i) (q i) (Q i) := rfl

/-- Left endpoint evaluation `dmmUpperSlice U q Q i (q i) = U (dmmUpperSplice q Q i.castSucc)`. -/
@[simp, grind =]
theorem dmmUpperSlice_apply_left {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmUpperSlice U q Q i (q i) = U (dmmUpperSplice q Q i.castSucc) := by
  rw [dmmUpperSlice_def, update_ofLp_eq_add_smul_single]
  simp

/-- Right endpoint evaluation `dmmUpperSlice U q Q i (Q i) = U (dmmUpperSplice q Q i.succ)`. -/
@[simp, grind =]
theorem dmmUpperSlice_apply_right {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmUpperSlice U q Q i (Q i) = U (dmmUpperSplice q Q i.succ) := by
  rw [dmmUpperSlice_def, update_ofLp_eq_add_smul_single]
  congr 1
  have hdiff := dmmUpperSplice_succ_sub_castSucc q Q i
  have hat : dmmUpperSplice q Q i.castSucc i = q i := by simp
  rw [hat, ← hdiff, add_sub_cancel]

/-- Swap identity identifying `dmmLowerSlice U q Q i` with `dmmUpperSlice U Q q i`. -/
theorem dmmLowerSlice_eq_dmmUpperSlice_swap {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmLowerSlice U q Q i = dmmUpperSlice U Q q i := by
  ext t
  rw [dmmLowerSlice_def, dmmUpperSlice_def, update_ofLp_eq_add_smul_single,
    update_ofLp_eq_add_smul_single]
  congr 1
  have hL : dmmLowerSplice q Q i.succ i = q i := by simp
  have hU : dmmUpperSplice Q q i.castSucc i = Q i := by simp
  have hdiff : dmmUpperSplice Q q i.castSucc - dmmLowerSplice q Q i.succ =
      (Q i - q i) • EuclideanSpace.single i 1 := by
    rw [← dmmLowerSplice_eq_dmmUpperSplice_swap]
    exact dmmLowerSplice_castSucc_sub_succ q Q i
  rw [hL, hU]
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hdiff
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
  linarith

/-- Left endpoint evaluation `dmmLowerSlice U q Q i (q i) = U (dmmLowerSplice q Q i.succ)`. -/
@[simp, grind =]
theorem dmmLowerSlice_apply_left {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmLowerSlice U q Q i (q i) = U (dmmLowerSplice q Q i.succ) := by
  rw [dmmLowerSlice_eq_dmmUpperSlice_swap, dmmUpperSlice_apply_right,
    dmmLowerSplice_eq_dmmUpperSplice_swap]

/-- Right endpoint evaluation `dmmLowerSlice U q Q i (Q i) = U (dmmLowerSplice q Q i.castSucc)`. -/
@[simp, grind =]
theorem dmmLowerSlice_apply_right {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q Q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmLowerSlice U q Q i (Q i) = U (dmmLowerSplice q Q i.castSucc) := by
  rw [dmmLowerSlice_eq_dmmUpperSlice_swap, dmmUpperSlice_apply_left,
    dmmLowerSplice_eq_dmmUpperSplice_swap]

/-- Off-diagonal quotient formula for `ProbabilityTheory.dmmForce` when $Q_i \neq q_i$. -/
theorem dmmForce_apply_of_ne {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    {Q q : EuclideanSpace ℝ (Fin d)} {i : Fin d} (h : Q i ≠ q i) :
    dmmForce U Q q i =
      (U (dmmUpperSplice q Q i.succ) - U (dmmUpperSplice q Q i.castSucc)) / (Q i - q i) +
        (U (dmmLowerSplice q Q i.castSucc) - U (dmmLowerSplice q Q i.succ)) / (Q i - q i) := by
  rw [dmmForce_apply, dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field,
    dmmUpperSlice_apply_right, dmmUpperSlice_apply_left, dmmLowerSlice_apply_right,
    dmmLowerSlice_apply_left]

/-- Exact coordinatewise discrete chain-rule identity for `ProbabilityTheory.dmmForce`, valid for
all $Q, q$ (including $Q_i = q_i$) with no regularity assumptions on $U$. -/
theorem sub_mul_dmmForce_apply {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Q i - q i) * dmmForce U Q q i =
      (U (dmmUpperSplice q Q i.succ) - U (dmmUpperSplice q Q i.castSucc)) +
        (U (dmmLowerSplice q Q i.castSucc) - U (dmmLowerSplice q Q i.succ)) := by
  have h1 : (Q i - q i) * dslope (dmmUpperSlice U q Q i) (q i) (Q i) =
      U (dmmUpperSplice q Q i.succ) - U (dmmUpperSplice q Q i.castSucc) := by
    simpa [smul_eq_mul, dmmUpperSlice_apply_right, dmmUpperSlice_apply_left] using
      sub_smul_dslope (dmmUpperSlice U q Q i) (q i) (Q i)
  have h2 : (Q i - q i) * dslope (dmmLowerSlice U q Q i) (q i) (Q i) =
      U (dmmLowerSplice q Q i.castSucc) - U (dmmLowerSplice q Q i.succ) := by
    simpa [smul_eq_mul, dmmLowerSlice_apply_right, dmmLowerSlice_apply_left] using
      sub_smul_dslope (dmmLowerSlice U q Q i) (q i) (Q i)
  rw [dmmForce_apply, mul_add, h1, h2]

/-- Telescoping inner-product identity
$\langle \boldsymbol{Q} - \boldsymbol{q}, \boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q}) \rangle =
2(U(\boldsymbol{Q}) - U(\boldsymbol{q}))$ for arbitrary $U$ and all
$\boldsymbol{Q}, \boldsymbol{q}$. -/
theorem inner_sub_dmmForce {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) :
    ⟪Q - q, dmmForce U Q q⟫ = 2 * (U Q - U q) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin d, ⟪(Q - q) i, dmmForce U Q q i⟫ =
      (U (dmmUpperSplice q Q i.succ) - U (dmmUpperSplice q Q i.castSucc)) -
        (U (dmmLowerSplice q Q i.succ) - U (dmmLowerSplice q Q i.castSucc)) := fun i ↦ by
    rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mul_comm, sub_mul_dmmForce_apply]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib,
    sum_fin_succ_sub_castSucc (fun k ↦ U (dmmUpperSplice q Q k)),
    sum_fin_succ_sub_castSucc (fun k ↦ U (dmmLowerSplice q Q k)),
    dmmUpperSplice_last, dmmUpperSplice_zero, dmmLowerSplice_last, dmmLowerSplice_zero]
  ring

/-- Unconditional swap symmetry $\boldsymbol{F}(\boldsymbol{q}, \boldsymbol{Q}) =
\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$ for every potential $U$. -/
theorem dmmForce_swap {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q q : EuclideanSpace ℝ (Fin d)) :
    dmmForce U q Q = dmmForce U Q q := by
  ext i
  rw [dmmForce_apply, dmmForce_apply, dmmLowerSlice_eq_dmmUpperSlice_swap U Q q i,
    ← dmmLowerSlice_eq_dmmUpperSlice_swap U q Q i, dslope_comm (dmmLowerSlice U q Q i) (Q i) (q i),
    dslope_comm (dmmUpperSlice U q Q i) (Q i) (q i), add_comm]

/-- Diagonal evaluation of `ProbabilityTheory.dmmForce` at $\boldsymbol{Q} = \boldsymbol{q}$ in
terms of coordinatewise partial derivatives. -/
theorem dmmForce_self {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    dmmForce U q q =
      WithLp.toLp 2 fun i ↦ 2 * deriv (fun t ↦ U (WithLp.toLp 2 (Function.update q.ofLp i t)))
        (q i) := by
  ext i
  have hU : dmmUpperSlice U q q i = fun t ↦ U (WithLp.toLp 2 (Function.update q.ofLp i t)) := by
    ext t
    rw [dmmUpperSlice_def, dmmUpperSplice_self]
  have hL : dmmLowerSlice U q q i = fun t ↦ U (WithLp.toLp 2 (Function.update q.ofLp i t)) := by
    rw [dmmLowerSlice_eq_dmmUpperSlice_swap, hU]
  rw [dmmForce_apply, hU, hL, dslope_same]
  dsimp only
  ring

/-- When $U$ is Fréchet differentiable at $\boldsymbol{q}$, the diagonal force satisfies
$\boldsymbol{F}(\boldsymbol{q}, \boldsymbol{q}) = 2 \nabla U(\boldsymbol{q})$. -/
theorem dmmForce_self_of_differentiableAt {d : ℕ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} (hU : DifferentiableAt ℝ U q) :
    dmmForce U q q = (2 : ℝ) • gradient U q := by
  rw [dmmForce_self]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hcurve : ∀ t : ℝ, WithLp.toLp 2 (Function.update q.ofLp i t) =
      q + (t - q i) • EuclideanSpace.single i 1 := update_ofLp_eq_add_smul_single q i
  have hfun : (fun t : ℝ ↦ U (WithLp.toLp 2 (Function.update q.ofLp i t))) =
      U ∘ fun t : ℝ ↦ q + (t - q i) • EuclideanSpace.single i 1 := by
    ext t
    simp [hcurve t]
  have hderiv_curve : HasDerivAt (fun t : ℝ ↦ q + (t - q i) • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) (q i) := by
    simpa using (((hasDerivAt_id (q i)).sub_const (q i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add q
  have hbase : q + (q i - q i) • EuclideanSpace.single i 1 = q := by simp
  have hfd : HasFDerivAt U (fderiv ℝ U q) (q + (q i - q i) • EuclideanSpace.single i 1) := by
    rw [hbase]
    exact hU.hasFDerivAt
  have hcomp : HasDerivAt (U ∘ fun t : ℝ ↦ q + (t - q i) • EuclideanSpace.single i 1)
      ((fderiv ℝ U q) (EuclideanSpace.single i 1)) (q i) :=
    hfd.comp_hasDerivAt (q i) hderiv_curve
  have hgrad : (fderiv ℝ U q) (EuclideanSpace.single i 1) = gradient U q i := by
    have hg := (hU.hasGradientAt.hasFDerivAt.unique hU.hasFDerivAt).symm
    rw [hg, toDual_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [hfun, hcomp.deriv, hgrad]

private lemma dslope_quadratic {f : ℝ → ℝ} {a c₀ c₁ c₂ : ℝ}
    (hf : ∀ t, f t = c₀ + (t - a) * c₁ + (1 / 2 : ℝ) * (t - a) ^ 2 * c₂) (b : ℝ) :
    dslope f a b = c₁ + (1 / 2 : ℝ) * (b - a) * c₂ := by
  have hfeq : f = fun t ↦ c₀ + (t - a) * c₁ + (1 / 2 : ℝ) * (t - a) ^ 2 * c₂ := funext hf
  rw [hfeq]
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same]
    have hd1 : HasDerivAt (fun t : ℝ ↦ c₀ + (t - b) * c₁) c₁ b := by
      simpa using (((hasDerivAt_id b).sub_const b).mul_const c₁).const_add c₀
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - b) ^ 2 * c₂) 0 b := by
      simpa using ((((hasDerivAt_id b).sub_const b).pow 2).const_mul (1 / 2 : ℝ)).mul_const c₂
    have hd : HasDerivAt (fun t : ℝ ↦ c₀ + (t - b) * c₁ + (1 / 2 : ℝ) * (t - b) ^ 2 * c₂)
        (c₁ + 0) b := hd1.add hd2
    simpa using hd.deriv
  · rw [dslope_of_ne _ hne, slope_def_field]
    have hsub : b - a ≠ 0 := sub_ne_zero.mpr hne
    have hnum : c₀ + (b - a) * c₁ + (1 / 2 : ℝ) * (b - a) ^ 2 * c₂ -
        (c₀ + (a - a) * c₁ + (1 / 2 : ℝ) * (a - a) ^ 2 * c₂) =
        (b - a) * (c₁ + (1 / 2 : ℝ) * (b - a) * c₂) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hsub]

private lemma inner_toEuclideanLin_inv_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪M⁻¹.toEuclideanLin x, y⟫ = ⟪x, M⁻¹.toEuclideanLin y⟫ := by
  have h1 : M⁻¹.IsHermitian := by simpa using hM.inv
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr h1) x y

private lemma toEuclideanLin_inv_apply_eq_inner_single {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    M⁻¹.toEuclideanLin x i = ⟪x, M⁻¹.toEuclideanLin (EuclideanSpace.single i 1)⟫ := by
  rw [← inner_toEuclideanLin_inv_symm hM, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

private lemma dslope_hmcKineticEnergy_slice {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) (b : ℝ) :
    dslope (fun t ↦ hmcKineticEnergy M (WithLp.toLp 2 (Function.update u.ofLp i t))) (u i) b =
      ⟪u + ((1 / 2 : ℝ) * (b - u i)) • EuclideanSpace.single i 1,
        M⁻¹.toEuclideanLin (EuclideanSpace.single i 1)⟫ := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hquad : ∀ t : ℝ, hmcKineticEnergy M (WithLp.toLp 2 (Function.update u.ofLp i t)) =
      hmcKineticEnergy M u + (t - u i) * ⟪u, M⁻¹.toEuclideanLin e⟫ +
        (1 / 2 : ℝ) * (t - u i) ^ 2 * ⟪e, M⁻¹.toEuclideanLin e⟫ := fun t ↦ by
    rw [update_ofLp_eq_add_smul_single, hmcKineticEnergy_def, hmcKineticEnergy_def, map_add,
      map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, conj_trivial]
    have hsym : ⟪e, M⁻¹.toEuclideanLin u⟫ = ⟪u, M⁻¹.toEuclideanLin e⟫ := by
      rw [← inner_toEuclideanLin_inv_symm hM, real_inner_comm]
    rw [hsym]
    ring
  rw [dslope_quadratic hquad b, inner_add_left, inner_smul_left, conj_trivial]

/-- Coordinatewise quadratic-kinetic divided-difference formula
$F_{K_M, i}(\boldsymbol{P}, \boldsymbol{p}) =
\langle \boldsymbol{P} + \boldsymbol{p}, M^{-1}\boldsymbol{e}_i \rangle$ for symmetric $M$,
holding for all $\boldsymbol{P}, \boldsymbol{p}$ (including $P_i = p_i$). -/
theorem dmmForce_hmcKineticEnergy_apply {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (P p : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmForce (hmcKineticEnergy M) P p i =
      ⟪P + p, M⁻¹.toEuclideanLin (EuclideanSpace.single i 1)⟫ := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hU_at : dmmUpperSplice p P i.castSucc i = p i := by simp
  have hL_at : dmmLowerSplice p P i.succ i = p i := by simp
  have h1 : dslope (dmmUpperSlice (hmcKineticEnergy M) p P i) (p i) (P i) =
      (1 / 2 : ℝ) * ⟪dmmUpperSplice p P i.succ + dmmUpperSplice p P i.castSucc,
        M⁻¹.toEuclideanLin e⟫ := by
    have hfun : dmmUpperSlice (hmcKineticEnergy M) p P i =
        fun t ↦ hmcKineticEnergy M
          (WithLp.toLp 2 (Function.update (dmmUpperSplice p P i.castSucc).ofLp i t)) := rfl
    have hvec : dmmUpperSplice p P i.castSucc + ((1 / 2 : ℝ) * (P i - p i)) • e =
        (1 / 2 : ℝ) • (dmmUpperSplice p P i.succ + dmmUpperSplice p P i.castSucc) := by
      have hdiff := dmmUpperSplice_succ_sub_castSucc p P i
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hdiff
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e] at hj ⊢
      linarith
    rw [hfun, ← hU_at, dslope_hmcKineticEnergy_slice hM, hU_at, hvec, inner_smul_left,
      conj_trivial]
  have h2 : dslope (dmmLowerSlice (hmcKineticEnergy M) p P i) (p i) (P i) =
      (1 / 2 : ℝ) * ⟪dmmLowerSplice p P i.castSucc + dmmLowerSplice p P i.succ,
        M⁻¹.toEuclideanLin e⟫ := by
    have hfun : dmmLowerSlice (hmcKineticEnergy M) p P i =
        fun t ↦ hmcKineticEnergy M
          (WithLp.toLp 2 (Function.update (dmmLowerSplice p P i.succ).ofLp i t)) := rfl
    have hvec : dmmLowerSplice p P i.succ + ((1 / 2 : ℝ) * (P i - p i)) • e =
        (1 / 2 : ℝ) • (dmmLowerSplice p P i.castSucc + dmmLowerSplice p P i.succ) := by
      have hdiff := dmmLowerSplice_castSucc_sub_succ p P i
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hdiff
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e] at hj ⊢
      linarith
    rw [hfun, ← hL_at, dslope_hmcKineticEnergy_slice hM, hL_at, hvec, inner_smul_left,
      conj_trivial]
  rw [dmmForce_apply, h1, h2, ← mul_add, ← inner_add_left]
  have hsum : (dmmUpperSplice p P i.succ + dmmUpperSplice p P i.castSucc) +
      (dmmLowerSplice p P i.castSucc + dmmLowerSplice p P i.succ) = (2 : ℝ) • (P + p) := by
    rw [← add_assoc]
    exact dmmUpperSplice_succ_add_castSucc_add_dmmLowerSplice p P i
  rw [hsum, inner_smul_left, conj_trivial]
  ring

/-- Vector-form quadratic-kinetic divided-difference identity
$\boldsymbol{F}_{K_M}(\boldsymbol{P}, \boldsymbol{p}) = M^{-1}(\boldsymbol{P} + \boldsymbol{p})$
for symmetric $M$ and all $\boldsymbol{P}, \boldsymbol{p}$. -/
theorem dmmForce_hmcKineticEnergy {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (P p : EuclideanSpace ℝ (Fin d)) :
    dmmForce (hmcKineticEnergy M) P p = M⁻¹.toEuclideanLin (P + p) := by
  ext i
  rw [dmmForce_hmcKineticEnergy_apply hM, toEuclideanLin_inv_apply_eq_inner_single hM]

end DMMForce

/-! ### 3. Symmetrized DMM Scheme, Energy Conservation, and $R$-Reversibility -/

section DMMScheme

/-- Implicit one-step symmetrized DMM relation between $z = (\boldsymbol{q}, \boldsymbol{p})$ and
$Z = (\boldsymbol{Q}, \boldsymbol{P})$ with step size $\tau \in \mathbb{R}$:
$\boldsymbol{Q} = \boldsymbol{q} + \frac{\tau}{2} M^{-1}(\boldsymbol{P} + \boldsymbol{p})$ and
$\boldsymbol{P} = \boldsymbol{p} - \frac{\tau}{2}\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$. -/
def IsDMMStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : Prop :=
  Z.1 = z.1 + (τ / 2) • M⁻¹.toEuclideanLin (Z.2 + z.2) ∧
    Z.2 = z.2 - (τ / 2) • dmmForce U Z.1 z.1

/-- Definitional unfolding of `ProbabilityTheory.IsDMMStep`. -/
theorem isDMMStep_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IsDMMStep M U τ z Z =
      (Z.1 = z.1 + (τ / 2) • M⁻¹.toEuclideanLin (Z.2 + z.2) ∧
        Z.2 = z.2 - (τ / 2) • dmmForce U Z.1 z.1) := rfl

/-- Position equation of `ProbabilityTheory.IsDMMStep`. -/
theorem IsDMMStep.fst_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (h : IsDMMStep M U τ z Z) :
    Z.1 = z.1 + (τ / 2) • M⁻¹.toEuclideanLin (Z.2 + z.2) := h.1

/-- Momentum equation of `ProbabilityTheory.IsDMMStep`. -/
theorem IsDMMStep.snd_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (h : IsDMMStep M U τ z Z) :
    Z.2 = z.2 - (τ / 2) • dmmForce U Z.1 z.1 := h.2

/-- At step size $\tau = 0$, the implicit DMM relation reduces to $Z = z$. -/
@[simp, grind =]
theorem isDMMStep_zero_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IsDMMStep M U 0 z Z ↔ Z = z := by
  rw [isDMMStep_def, Prod.ext_iff]
  simp

/-- Coordinatewise characterization of `ProbabilityTheory.IsDMMStep` for symmetric $M$:
$Q_i = q_i + \frac{\tau}{2}\langle \boldsymbol{P} + \boldsymbol{p}, M^{-1}\boldsymbol{e}_i \rangle$
and $P_i = p_i - \frac{\tau}{2} F_i(\boldsymbol{Q}, \boldsymbol{q})$ for all $i$. -/
theorem isDMMStep_iff_forall_coord {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    IsDMMStep M U τ z Z ↔
      ∀ i : Fin d,
        Z.1 i = z.1 i + (τ / 2) * ⟪Z.2 + z.2, M⁻¹.toEuclideanLin (EuclideanSpace.single i 1)⟫ ∧
          Z.2 i = z.2 i - (τ / 2) * dmmForce U Z.1 z.1 i := by
  rw [isDMMStep_def, forall_and]
  refine and_congr ?_ ?_
  · refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · rw [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_inv_apply_eq_inner_single hM]
    · ext i
      rw [h i, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_inv_apply_eq_inner_single hM]
  · refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · rw [h, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    · ext i
      rw [h i, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- Exact energy preservation of the symmetrized DMM scheme: for symmetric $M$, any solution $Z$ of
`IsDMMStep M U τ z Z` satisfies $H_{M, U}(Z) = H_{M, U}(z)$ for every $\tau \in \mathbb{R}$ and
arbitrary potential $U$. -/
theorem separableHamiltonian_eq_of_isDMMStep {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (h : IsDMMStep M U τ z Z) :
    separableHamiltonian M U Z = separableHamiltonian M U z := by
  have hQ : Z.1 - z.1 = (τ / 2) • M⁻¹.toEuclideanLin (Z.2 + z.2) :=
    sub_eq_iff_eq_add'.mpr h.fst_eq
  have hP : Z.2 - z.2 = -((τ / 2) • dmmForce U Z.1 z.1) := by
    rw [h.snd_eq]
    abel
  have hK : hmcKineticEnergy M Z.2 - hmcKineticEnergy M z.2 =
      (1 / 2 : ℝ) * ⟪Z.2 - z.2, M⁻¹.toEuclideanLin (Z.2 + z.2)⟫ := by
    rw [hmcKineticEnergy_def, hmcKineticEnergy_def, map_add, inner_sub_left, inner_add_right,
      inner_add_right]
    have hsym : ⟪z.2, M⁻¹.toEuclideanLin Z.2⟫ = ⟪Z.2, M⁻¹.toEuclideanLin z.2⟫ := by
      rw [← inner_toEuclideanLin_inv_symm hM, real_inner_comm]
    rw [hsym]
    ring
  have hKU : hmcKineticEnergy M Z.2 - hmcKineticEnergy M z.2 = -(U Z.1 - U z.1) := by
    rw [hK, hP, inner_neg_left, inner_smul_left, conj_trivial, ← inner_smul_right, ← hQ,
      real_inner_comm, inner_sub_dmmForce]
    ring
  rw [separableHamiltonian_def, separableHamiltonian_def]
  linarith

/-- Step-negation symmetry of `ProbabilityTheory.IsDMMStep`: $(Z, z)$ is a step of size $-\tau$ if
and only if $(z, Z)$ is a step of size $\tau$. -/
theorem isDMMStep_neg_step_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IsDMMStep M U (-τ) Z z ↔ IsDMMStep M U τ z Z := by
  rw [isDMMStep_def, isDMMStep_def, dmmForce_swap U Z.1 z.1]
  have hτ : (-τ) / 2 = -(τ / 2) := by ring
  rw [hτ, add_comm z.2 Z.2, neg_smul, neg_smul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1]
      abel
    · rw [h2]
      abel
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1]
      abel
    · rw [h2]
      abel

/-- Momentum-flip $R$-reversibility of the implicit DMM relation:
`IsDMMStep M U τ (momentumFlip Z) (momentumFlip z) ↔ IsDMMStep M U τ z Z`. -/
@[simp, grind =]
theorem isDMMStep_momentumFlip_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IsDMMStep M U τ (momentumFlip Z) (momentumFlip z) ↔ IsDMMStep M U τ z Z := by
  rw [isDMMStep_def, isDMMStep_def, momentumFlip_fst, momentumFlip_fst, momentumFlip_snd,
    momentumFlip_snd, dmmForce_swap U Z.1 z.1]
  have hneg : -z.2 + -Z.2 = -(Z.2 + z.2) := by abel
  rw [hneg, map_neg, smul_neg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1]
      abel
    · calc
        Z.2 = -(-Z.2 - (τ / 2) • dmmForce U Z.1 z.1) - (τ / 2) • dmmForce U Z.1 z.1 := by abel
        _ = -(-z.2) - (τ / 2) • dmmForce U Z.1 z.1 := by rw [← h2]
        _ = z.2 - (τ / 2) • dmmForce U Z.1 z.1 := by abel
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1]
      abel
    · rw [h2]
      abel

/-- For any map $\Psi_D$ implicitly defined by `IsDMMStep M U τ` (`∀ z Z, Ψ_D z = Z ↔
IsDMMStep M U τ z Z`), the $R$-reversibility identity
$R \circ \Psi_D \circ R \circ \Psi_D = \mathrm{id}$ holds. -/
theorem momentumFlip_comp_of_forall_isDMMStep_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {Ψ_D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ z Z, Ψ_D z = Z ↔ IsDMMStep M U τ z Z) :
    momentumFlip ∘ Ψ_D ∘ momentumFlip ∘ Ψ_D = id := by
  ext z : 1
  simp only [Function.comp_apply, id_eq]
  have hstep : IsDMMStep M U τ z (Ψ_D z) := (hΨ z (Ψ_D z)).mp rfl
  have hrev : IsDMMStep M U τ (momentumFlip (Ψ_D z)) (momentumFlip z) :=
    (isDMMStep_momentumFlip_iff M U τ z (Ψ_D z)).mpr hstep
  rw [(hΨ (momentumFlip (Ψ_D z)) (momentumFlip z)).mpr hrev, momentumFlip_momentumFlip]

/-- `momentumFlip ∘ Ψ_D ∘ momentumFlip` is a left inverse of any map $\Psi_D$ characterized by
`IsDMMStep M U τ`. -/
theorem leftInverse_momentumFlip_comp_of_forall_isDMMStep_iff {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {Ψ_D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ z Z, Ψ_D z = Z ↔ IsDMMStep M U τ z Z) :
    Function.LeftInverse (momentumFlip ∘ Ψ_D ∘ momentumFlip) Ψ_D :=
  fun z ↦ congrFun (momentumFlip_comp_of_forall_isDMMStep_iff hΨ) z

/-- `momentumFlip ∘ Ψ_D ∘ momentumFlip` is a right inverse of any map $\Psi_D$ characterized by
`IsDMMStep M U τ`. -/
theorem rightInverse_momentumFlip_comp_of_forall_isDMMStep_iff {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {Ψ_D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ z Z, Ψ_D z = Z ↔ IsDMMStep M U τ z Z) :
    Function.RightInverse (momentumFlip ∘ Ψ_D ∘ momentumFlip) Ψ_D := by
  intro Z
  simp only [Function.comp_apply]
  set w := Ψ_D (momentumFlip Z)
  have hw : IsDMMStep M U τ (momentumFlip Z) w := (hΨ (momentumFlip Z) w).mp rfl
  have hw' : IsDMMStep M U τ (momentumFlip Z) (momentumFlip (momentumFlip w)) := by
    simpa only [momentumFlip_momentumFlip] using hw
  have hrev : IsDMMStep M U τ (momentumFlip w) Z :=
    (isDMMStep_momentumFlip_iff M U τ (momentumFlip w) Z).mp hw'
  exact (hΨ (momentumFlip w) Z).mpr hrev

/-- Any map $\Psi_D$ implicitly characterized by `IsDMMStep M U τ` is bijective. -/
theorem bijective_of_forall_isDMMStep_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {Ψ_D : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hΨ : ∀ z Z, Ψ_D z = Z ↔ IsDMMStep M U τ z Z) :
    Function.Bijective Ψ_D :=
  ⟨(leftInverse_momentumFlip_comp_of_forall_isDMMStep_iff hΨ).injective,
    (rightInverse_momentumFlip_comp_of_forall_isDMMStep_iff hΨ).surjective⟩

/-- Canonical one-step DMM map $\Psi_D$ selecting a solution of `IsDMMStep M U τ z Z` when one
exists and fixing $z$ otherwise. -/
noncomputable def dmmMap {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃ Z, IsDMMStep M U τ z Z) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ z)

/-- Definitional unfolding of `ProbabilityTheory.dmmMap`. -/
theorem dmmMap_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    dmmMap M U τ z =
      @dite _ (∃ Z, IsDMMStep M U τ z Z) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ z) := rfl

/-- When a solution of `IsDMMStep M U τ z` exists, `dmmMap M U τ z` satisfies the DMM step
equations. -/
theorem isDMMStep_dmmMap_of_exists {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (h : ∃ Z, IsDMMStep M U τ z Z) :
    IsDMMStep M U τ z (dmmMap M U τ z) := by
  simp only [dmmMap_def, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- When no solution of `IsDMMStep M U τ z` exists, `dmmMap M U τ z` falls back to $z$. -/
theorem dmmMap_of_not_exists {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (h : ¬ ∃ Z, IsDMMStep M U τ z Z) :
    dmmMap M U τ z = z := by
  simp only [dmmMap_def, h, ↓reduceDIte]

/-- Pointwise uniqueness characterization `dmmMap M U τ z = Z ↔ IsDMMStep M U τ z Z` whenever $z$
admits a unique DMM step. -/
theorem dmmMap_eq_iff_isDMMStep_of_existsUnique {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hu : ∃! W, IsDMMStep M U τ z W) :
    dmmMap M U τ z = Z ↔ IsDMMStep M U τ z Z := by
  have hstep : IsDMMStep M U τ z (dmmMap M U τ z) := isDMMStep_dmmMap_of_exists hu.exists
  exact ⟨fun h ↦ h ▸ hstep, fun hZ ↦ hu.unique hstep hZ⟩

/-- Global graph characterization `dmmMap M U τ z = Z ↔ IsDMMStep M U τ z Z` under unique
solvability of the DMM step equations. -/
theorem dmmMap_eq_iff_isDMMStep {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (huniq : ∀ z, ∃! Z, IsDMMStep M U τ z Z)
    {z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    dmmMap M U τ z = Z ↔ IsDMMStep M U τ z Z :=
  dmmMap_eq_iff_isDMMStep_of_existsUnique (huniq z)

/-- At step size $\tau = 0$, `dmmMap M U 0` is the identity map. -/
@[simp, grind =]
theorem dmmMap_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    dmmMap M U 0 z = z := by
  refine (dmmMap_eq_iff_isDMMStep_of_existsUnique ?_).mpr (by simp)
  exact ⟨z, by simp, fun W hW ↦ (isDMMStep_zero_iff M U z W).mp hW⟩

/-- Unconditional energy preservation of `ProbabilityTheory.dmmMap` for symmetric $M$: holds for
every $\tau \in \mathbb{R}$, every $U$, and every $z$ without existence or uniqueness assumptions.
-/
@[simp, grind =]
theorem separableHamiltonian_dmmMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    separableHamiltonian M U (dmmMap M U τ z) = separableHamiltonian M U z := by
  by_cases h : ∃ Z, IsDMMStep M U τ z Z
  · exact separableHamiltonian_eq_of_isDMMStep hM (isDMMStep_dmmMap_of_exists h)
  · rw [dmmMap_of_not_exists h]

/-- Unconditional multi-step energy preservation $H_{M, U}(\Psi_D^N(z)) = H_{M, U}(z)$ for
symmetric $M$ and all $N \in \mathbb{N}$. -/
@[simp, grind =]
theorem separableHamiltonian_iterate_dmmMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    separableHamiltonian M U ((dmmMap M U τ)^[N] z) = separableHamiltonian M U z := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', separableHamiltonian_dmmMap hM, ih]

/-- Under unique solvability of `IsDMMStep M U τ`, `dmmMap M U τ` satisfies
$R \circ \Psi_D \circ R \circ \Psi_D = \mathrm{id}$. -/
theorem momentumFlip_comp_dmmMap_comp_momentumFlip_comp_dmmMap {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (huniq : ∀ z, ∃! Z, IsDMMStep M U τ z Z) :
    momentumFlip ∘ dmmMap M U τ ∘ momentumFlip ∘ dmmMap M U τ = id :=
  momentumFlip_comp_of_forall_isDMMStep_iff fun _ _ ↦ dmmMap_eq_iff_isDMMStep huniq

/-- Under unique solvability of `IsDMMStep M U τ`, `dmmMap M U τ` is bijective. -/
theorem bijective_dmmMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (huniq : ∀ z, ∃! Z, IsDMMStep M U τ z Z) :
    Function.Bijective (dmmMap M U τ) :=
  bijective_of_forall_isDMMStep_iff fun _ _ ↦ dmmMap_eq_iff_isDMMStep huniq

/-- Any $R$-reversible map $\Psi$ with respect to an involution $R$ ($R \circ R = \mathrm{id}$ and
$R \circ \Psi \circ R \circ \Psi = \mathrm{id}$) is automatically bijective. -/
theorem bijective_of_comp_involutive {α : Type*} {R Ψ : α → α}
    (hR : R ∘ R = id) (hΨ : R ∘ Ψ ∘ R ∘ Ψ = id) :
    Function.Bijective Ψ := by
  have hR_app : ∀ x, R (R x) = x := congrFun hR
  have hΨ_app : ∀ x, R (Ψ (R (Ψ x))) = x := congrFun hΨ
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨R (Ψ (R y)), ?_⟩⟩
  · calc
      x = R (Ψ (R (Ψ x))) := (hΨ_app x).symm
      _ = R (Ψ (R (Ψ y))) := by rw [hxy]
      _ = y := hΨ_app y
  · calc
      Ψ (R (Ψ (R y))) = R (R (Ψ (R (Ψ (R y))))) := (hR_app _).symm
      _ = R (R y) := congrArg R (hΨ_app (R y))
      _ = y := hR_app y

/-- Iterates of an $R$-reversible map remain $R$-reversible: if $R \circ R = \mathrm{id}$ and
$R \circ \Psi \circ R \circ \Psi = \mathrm{id}$, then
$R \circ \Psi^k \circ R \circ \Psi^k = \mathrm{id}$ for every $k \in \mathbb{N}$. -/
theorem comp_iterate_comp_eq_id_of_involutive {α : Type*} {R Ψ : α → α}
    (hR : R ∘ R = id) (hΨ : R ∘ Ψ ∘ R ∘ Ψ = id) (k : ℕ) :
    R ∘ Ψ^[k] ∘ R ∘ Ψ^[k] = id := by
  have hR_app : ∀ x, R (R x) = x := congrFun hR
  have hΨ_app : ∀ x, R (Ψ (R (Ψ x))) = x := congrFun hΨ
  induction k with
  | zero => exact hR
  | succ k ih =>
    ext x : 1
    simp only [Function.comp_apply, id_eq]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hmid : Ψ (R (Ψ (Ψ^[k] x))) = R (Ψ^[k] x) := by
      calc
        Ψ (R (Ψ (Ψ^[k] x))) = R (R (Ψ (R (Ψ (Ψ^[k] x))))) := (hR_app _).symm
        _ = R (Ψ^[k] x) := congrArg R (hΨ_app (Ψ^[k] x))
    rw [hmid]
    exact congrFun ih x

/-- Multi-step $R$-reversibility $R \circ \Psi_D^k \circ R \circ \Psi_D^k = \mathrm{id}$ of the
canonical DMM map under unique single-step solvability. -/
theorem momentumFlip_comp_iterate_dmmMap_comp_momentumFlip_comp_iterate {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (huniq : ∀ z, ∃! Z, IsDMMStep M U τ z Z) (k : ℕ) :
    momentumFlip ∘ (dmmMap M U τ)^[k] ∘ momentumFlip ∘ (dmmMap M U τ)^[k] = id :=
  comp_iterate_comp_eq_id_of_involutive momentumFlip_comp_momentumFlip
    (momentumFlip_comp_dmmMap_comp_momentumFlip_comp_dmmMap huniq) k

end DMMScheme

/-! ### 4. Fixed-Point Iteration and Quartic Generalized Gaussian -/

section FixedPointIteration

/-- One iteration of the fixed-point map solving the implicit DMM equations at $z = (\boldsymbol{q},
\boldsymbol{p})$:
$(\boldsymbol{Q}, \boldsymbol{P}) \mapsto (\boldsymbol{q} + \frac{\tau}{2}M^{-1}(\boldsymbol{P} +
\boldsymbol{p}),\, \boldsymbol{p} - \frac{\tau}{2}\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q}))$.
-/
noncomputable def dmmFixedPointStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z QP : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (z.1 + (τ / 2) • M⁻¹.toEuclideanLin (QP.2 + z.2),
    z.2 - (τ / 2) • dmmForce U QP.1 z.1)

/-- Definitional unfolding of `ProbabilityTheory.dmmFixedPointStep`. -/
theorem dmmFixedPointStep_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z QP : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    dmmFixedPointStep M U τ z QP =
      (z.1 + (τ / 2) • M⁻¹.toEuclideanLin (QP.2 + z.2),
        z.2 - (τ / 2) • dmmForce U QP.1 z.1) := rfl

/-- First (position) component of `ProbabilityTheory.dmmFixedPointStep`. -/
@[simp, grind =]
theorem dmmFixedPointStep_fst {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z QP : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (dmmFixedPointStep M U τ z QP).1 = z.1 + (τ / 2) • M⁻¹.toEuclideanLin (QP.2 + z.2) := rfl

/-- Second (momentum) component of `ProbabilityTheory.dmmFixedPointStep`. -/
@[simp, grind =]
theorem dmmFixedPointStep_snd {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z QP : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (dmmFixedPointStep M U τ z QP).2 = z.2 - (τ / 2) • dmmForce U QP.1 z.1 := rfl

/-- Fixed points of `ProbabilityTheory.dmmFixedPointStep` coincide with solutions of
`ProbabilityTheory.IsDMMStep`. -/
@[simp, grind =]
theorem isFixedPt_dmmFixedPointStep_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ)
    (z QP : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Function.IsFixedPt (dmmFixedPointStep M U τ z) QP ↔ IsDMMStep M U τ z QP := by
  rw [Function.IsFixedPt, dmmFixedPointStep_def, Prod.ext_iff, isDMMStep_def]
  exact and_congr eq_comm eq_comm

/-- Explicit Lipschitz bound on `ProbabilityTheory.dmmFixedPointStep` in the product metric on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` when $\boldsymbol{Q} \mapsto
\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$ is $L$-Lipschitz. -/
theorem lipschitzWith_dmmFixedPointStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (τ : ℝ)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {L K : ℝ≥0}
    (hF : LipschitzWith L (fun Q ↦ dmmForce U Q z.1))
    (hK : (|τ| / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ (L : ℝ) ≤ K) :
    LipschitzWith K (dmmFixedPointStep M U τ z) := by
  refine LipschitzWith.of_dist_le_mul fun QP₁ QP₂ ↦ ?_
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
  have hhalf_nonneg : 0 ≤ |τ| / 2 := by positivity
  have h1 : dist (dmmFixedPointStep M U τ z QP₁).1 (dmmFixedPointStep M U τ z QP₂).1 ≤
      K * dist QP₁ QP₂ := by
    have hdiff : (dmmFixedPointStep M U τ z QP₁).1 - (dmmFixedPointStep M U τ z QP₂).1 =
        (τ / 2) • A (QP₁.2 - QP₂.2) := by
      simp only [dmmFixedPointStep_fst]
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, add_sub_add_right_eq_sub]
      rfl
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_two]
    calc
      (|τ| / 2) * ‖A (QP₁.2 - QP₂.2)‖
        ≤ (|τ| / 2) * (‖A‖ * ‖QP₁.2 - QP₂.2‖) := by
          gcongr
          exact A.le_opNorm (QP₁.2 - QP₂.2)
      _ = ((|τ| / 2) * ‖A‖) * dist QP₁.2 QP₂.2 := by rw [← dist_eq_norm, mul_assoc]
      _ ≤ ((|τ| / 2) * max ‖A‖ (L : ℝ)) * dist QP₁ QP₂ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ ≤ K * dist QP₁ QP₂ := by gcongr
  have h2 : dist (dmmFixedPointStep M U τ z QP₁).2 (dmmFixedPointStep M U τ z QP₂).2 ≤
      K * dist QP₁ QP₂ := by
    have hdiff : (dmmFixedPointStep M U τ z QP₁).2 - (dmmFixedPointStep M U τ z QP₂).2 =
        -((τ / 2) • (dmmForce U QP₁.1 z.1 - dmmForce U QP₂.1 z.1)) := by
      simp only [dmmFixedPointStep_snd, smul_sub]
      abel
    rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_two,
      ← dist_eq_norm]
    calc
      (|τ| / 2) * dist (dmmForce U QP₁.1 z.1) (dmmForce U QP₂.1 z.1)
        ≤ (|τ| / 2) * ((L : ℝ) * dist QP₁.1 QP₂.1) := by
          gcongr
          exact hF.dist_le_mul QP₁.1 QP₂.1
      _ = ((|τ| / 2) * (L : ℝ)) * dist QP₁.1 QP₂.1 := by ring
      _ ≤ ((|τ| / 2) * max ‖A‖ (L : ℝ)) * dist QP₁ QP₂ := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
      _ ≤ K * dist QP₁ QP₂ := by gcongr
  rw [Prod.dist_eq]
  exact max_le h1 h2

/-- Contraction property `ContractingWith K (dmmFixedPointStep M U τ z)` when
$\boldsymbol{Q} \mapsto \boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$ is $L$-Lipschitz and
$(|\tau| / 2) \max(\|M^{-1}\|, L) \le K < 1$. -/
theorem contractingWith_dmmFixedPointStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (τ : ℝ)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {L K : ℝ≥0}
    (hF : LipschitzWith L (fun Q ↦ dmmForce U Q z.1))
    (hK : (|τ| / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ (L : ℝ) ≤ K)
    (hK_lt : K < 1) :
    ContractingWith K (dmmFixedPointStep M U τ z) :=
  ⟨hK_lt, lipschitzWith_dmmFixedPointStep M τ hF hK⟩

/-- Whenever `dmmFixedPointStep M U τ z` is a contraction, the implicit DMM step equation admits a
unique solution. -/
theorem existsUnique_isDMMStep_of_contractingWith {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hC : ContractingWith K (dmmFixedPointStep M U τ z)) :
    ∃! Z, IsDMMStep M U τ z Z := by
  refine ⟨ContractingWith.fixedPoint (dmmFixedPointStep M U τ z) hC, ?_, fun Z hZ ↦ ?_⟩
  · exact (isFixedPt_dmmFixedPointStep_iff M U τ z _).mp hC.fixedPoint_isFixedPt
  · exact hC.fixedPoint_unique ((isFixedPt_dmmFixedPointStep_iff M U τ z Z).mpr hZ)

/-- Unique solvability of `IsDMMStep M U τ z` when $\boldsymbol{Q} \mapsto
\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$ is $L$-Lipschitz and
$(|\tau| / 2) \max(\|M^{-1}\|, L) < 1$. -/
theorem existsUnique_isDMMStep_of_lipschitzWith {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (τ : ℝ)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {L : ℝ≥0}
    (hF : LipschitzWith L (fun Q ↦ dmmForce U Q z.1))
    (hτ : (|τ| / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ (L : ℝ) < 1) :
    ∃! Z, IsDMMStep M U τ z Z := by
  let K : ℝ≥0 := (‖τ‖₊ / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖₊ L
  have hK_eq : (K : ℝ) = (|τ| / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ (L : ℝ) := by
    simp [K, coe_nnNorm, Real.norm_eq_abs]
  have hK_lt : K < 1 := by exact_mod_cast hK_eq.trans_lt hτ
  exact existsUnique_isDMMStep_of_contractingWith
    (contractingWith_dmmFixedPointStep M τ hF hK_eq.symm.le hK_lt)

/-- Under contraction of `dmmFixedPointStep M U τ z`, Banach's unique fixed point coincides with
`dmmMap M U τ z`. -/
theorem fixedPoint_dmmFixedPointStep_eq_dmmMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hC : ContractingWith K (dmmFixedPointStep M U τ z)) :
    ContractingWith.fixedPoint (dmmFixedPointStep M U τ z) hC = dmmMap M U τ z := by
  symm
  exact (dmmMap_eq_iff_isDMMStep_of_existsUnique
    (existsUnique_isDMMStep_of_contractingWith hC)).mpr
      ((isFixedPt_dmmFixedPointStep_iff M U τ z _).mp hC.fixedPoint_isFixedPt)

/-- Under `ContractingWith K (dmmFixedPointStep M U τ z)`, the fixed-point iterates converge to
`dmmMap M U τ z` from any initial guess `QP₀`. -/
theorem tendsto_iterate_dmmFixedPointStep_of_contractingWith {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hC : ContractingWith K (dmmFixedPointStep M U τ z))
    (QP₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun j ↦ (dmmFixedPointStep M U τ z)^[j] QP₀) atTop (𝓝 (dmmMap M U τ z)) := by
  rw [← fixedPoint_dmmFixedPointStep_eq_dmmMap hC]
  exact hC.tendsto_iterate_fixedPoint QP₀

/-- Convergence of the fixed-point iteration `(dmmFixedPointStep M U τ z)^[j] QP₀` to
`dmmMap M U τ z` when $\boldsymbol{Q} \mapsto \boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$ is
$L$-Lipschitz and $(|\tau| / 2) \max(\|M^{-1}\|, L) < 1$. -/
theorem tendsto_iterate_dmmFixedPointStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (τ : ℝ)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {L : ℝ≥0}
    (hF : LipschitzWith L (fun Q ↦ dmmForce U Q z.1))
    (hτ : (|τ| / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ (L : ℝ) < 1)
    (QP₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun j ↦ (dmmFixedPointStep M U τ z)^[j] QP₀) atTop (𝓝 (dmmMap M U τ z)) := by
  let K : ℝ≥0 := (‖τ‖₊ / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖₊ L
  have hK_eq : (K : ℝ) = (|τ| / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ (L : ℝ) := by
    simp [K, coe_nnNorm, Real.norm_eq_abs]
  have hK_lt : K < 1 := by exact_mod_cast hK_eq.trans_lt hτ
  exact tendsto_iterate_dmmFixedPointStep_of_contractingWith
    (contractingWith_dmmFixedPointStep M τ hF hK_eq.symm.le hK_lt) QP₀

/-- Explicit a priori geometric error bound for `dmmFixedPointStep` under
`ContractingWith K (dmmFixedPointStep M U τ z)`. -/
theorem dist_iterate_dmmFixedPointStep_dmmMap_le_of_contractingWith {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hC : ContractingWith K (dmmFixedPointStep M U τ z))
    (QP₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    dist ((dmmFixedPointStep M U τ z)^[j] QP₀) (dmmMap M U τ z) ≤
      dist QP₀ (dmmFixedPointStep M U τ z QP₀) * (K : ℝ) ^ j / (1 - K) := by
  rw [← fixedPoint_dmmFixedPointStep_eq_dmmMap hC]
  exact hC.apriori_dist_iterate_fixedPoint_le QP₀ j

/-- Explicit a priori geometric error bound for `dmmFixedPointStep` when
$\boldsymbol{Q} \mapsto \boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$ is $L$-Lipschitz and
$(|\tau| / 2) \max(\|M^{-1}\|, L) \le K < 1$. -/
theorem dist_iterate_dmmFixedPointStep_dmmMap_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (τ : ℝ)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} {L K : ℝ≥0}
    (hF : LipschitzWith L (fun Q ↦ dmmForce U Q z.1))
    (hK : (|τ| / 2) * max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ (L : ℝ) ≤ K)
    (hK_lt : K < 1)
    (QP₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    dist ((dmmFixedPointStep M U τ z)^[j] QP₀) (dmmMap M U τ z) ≤
      dist QP₀ (dmmFixedPointStep M U τ z QP₀) * (K : ℝ) ^ j / (1 - K) :=
  dist_iterate_dmmFixedPointStep_dmmMap_le_of_contractingWith
    (contractingWith_dmmFixedPointStep M τ hF hK hK_lt) QP₀ j

/-- Global Lipschitz property of `Q ↦ dmmForce (hmcKineticEnergy N) Q q` for a symmetric quadratic
potential $U = K_N$, providing a global benchmark for `contractingWith_dmmFixedPointStep`. -/
theorem lipschitzWith_dmmForce_hmcKineticEnergy {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (hN : N.IsSymm) (q : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith ‖Matrix.toEuclideanCLM (𝕜 := ℝ) N⁻¹‖₊
      (fun Q ↦ dmmForce (hmcKineticEnergy N) Q q) := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) N⁻¹
  refine LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_
  rw [dmmForce_hmcKineticEnergy hN Q₁ q, dmmForce_hmcKineticEnergy hN Q₂ q, dist_eq_norm,
    ← map_sub, add_sub_add_right_eq_sub, dist_eq_norm]
  exact A.le_opNorm (Q₁ - Q₂)

end FixedPointIteration

section QuarticGeneralizedGaussian

/-- Separable quartic potential $U(\boldsymbol{q}) = \sum_{i=0}^{d-1} q_i^4$ of the centered
generalized Gaussian distribution ($\alpha = 1$, $\beta = 4$) on $\ell^2(\mathrm{Fin}\, d)$. -/
def quarticPotential (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (q i) ^ 4

/-- Definitional unfolding of `ProbabilityTheory.quarticPotential`. -/
theorem quarticPotential_def (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) :
    quarticPotential d q = ∑ i : Fin d, (q i) ^ 4 := rfl

/-- `ProbabilityTheory.quarticPotential` vanishes at the origin. -/
@[simp, grind =]
theorem quarticPotential_zero (d : ℕ) : quarticPotential d 0 = 0 := by
  simp [quarticPotential_def]

/-- `ProbabilityTheory.quarticPotential` is even: $U(-\boldsymbol{q}) = U(\boldsymbol{q})$. -/
@[simp, grind =]
theorem quarticPotential_neg (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) :
    quarticPotential d (-q) = quarticPotential d q := by
  rw [quarticPotential_def, quarticPotential_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.neg_apply]
  ring

/-- `ProbabilityTheory.quarticPotential` is nonnegative everywhere. -/
theorem quarticPotential_nonneg (d : ℕ) (q : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quarticPotential d q :=
  Finset.sum_nonneg fun i _ ↦ by positivity

private lemma dslope_quartic_add_const (C a b : ℝ) :
    dslope (fun t : ℝ ↦ t ^ 4 + C) a b = (b ^ 2 + a ^ 2) * (b + a) := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 4 + C) ((4 : ℕ) * b ^ (4 - 1)) b := by
      simpa using (hasDerivAt_pow 4 b).add_const C
    rw [hd.deriv]
    push_cast
    ring
  · rw [dslope_of_ne _ hne, slope_def_field]
    have hsub : b - a ≠ 0 := sub_ne_zero.mpr hne
    have hnum : (b ^ 4 + C) - (a ^ 4 + C) = (b - a) * ((b ^ 2 + a ^ 2) * (b + a)) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hsub]

private lemma quarticPotential_update (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    quarticPotential d (WithLp.toLp 2 (Function.update u.ofLp i t)) =
      t ^ 4 + ∑ j ∈ Finset.univ.erase i, (u j) ^ 4 := by
  rw [quarticPotential_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hne]

/-- Exact coordinatewise divided-difference force for `ProbabilityTheory.quarticPotential`:
$F_i(\boldsymbol{Q}, \boldsymbol{q}) = 2(Q_i^2 + q_i^2)(Q_i + q_i)$ for all $\boldsymbol{Q},
\boldsymbol{q}$ (including $Q_i = q_i$). -/
@[grind =]
theorem dmmForce_quarticPotential_apply {d : ℕ} (Q q : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dmmForce (quarticPotential d) Q q i = 2 * ((Q i) ^ 2 + (q i) ^ 2) * (Q i + q i) := by
  have hU : dmmUpperSlice (quarticPotential d) q Q i =
      fun t ↦ t ^ 4 + ∑ j ∈ Finset.univ.erase i, (dmmUpperSplice q Q i.castSucc j) ^ 4 :=
    funext fun t ↦ quarticPotential_update d (dmmUpperSplice q Q i.castSucc) i t
  have hL : dmmLowerSlice (quarticPotential d) q Q i =
      fun t ↦ t ^ 4 + ∑ j ∈ Finset.univ.erase i, (dmmLowerSplice q Q i.succ j) ^ 4 :=
    funext fun t ↦ quarticPotential_update d (dmmLowerSplice q Q i.succ) i t
  rw [dmmForce_apply, hU, hL, dslope_quartic_add_const, dslope_quartic_add_const]
  ring

/-- Vector-form divided-difference force for `ProbabilityTheory.quarticPotential`. -/
theorem dmmForce_quarticPotential {d : ℕ} (Q q : EuclideanSpace ℝ (Fin d)) :
    dmmForce (quarticPotential d) Q q =
      WithLp.toLp 2 fun i ↦ 2 * ((Q i) ^ 2 + (q i) ^ 2) * (Q i + q i) := by
  ext i
  exact dmmForce_quarticPotential_apply Q q i

/-- Specialization of `ProbabilityTheory.IsDMMStep` to $M = I$ and
`ProbabilityTheory.quarticPotential`:
$Q_i = q_i + \frac{\tau}{2}(P_i + p_i)$ and $P_i = p_i - \tau(Q_i^2 + q_i^2)(Q_i + q_i)$ for all
$i$. -/
theorem isDMMStep_one_quarticPotential_iff {d : ℕ} {τ : ℝ}
    {z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    IsDMMStep (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ z Z ↔
      ∀ i : Fin d,
        Z.1 i = z.1 i + (τ / 2) * (Z.2 i + z.2 i) ∧
          Z.2 i = z.2 i - τ * ((Z.1 i) ^ 2 + (z.1 i) ^ 2) * (Z.1 i + z.1 i) := by
  rw [isDMMStep_iff_forall_coord Matrix.isSymm_one]
  refine forall_congr' fun i ↦ and_congr ?_ ?_
  · rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.add_apply]
  · rw [dmmForce_quarticPotential_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma existsUnique_scalar_quartic_dmm (τ a b : ℝ) :
    ∃! x : ℝ, x + (τ ^ 2 / 2) * (x ^ 2 + a ^ 2) * (x + a) = a + τ * b := by
  let g : ℝ → ℝ := fun x ↦ x + (τ ^ 2 / 2) * (x ^ 2 + a ^ 2) * (x + a)
  let c : ℝ := a + τ * b
  have hdiff : ∀ x y : ℝ, g y - g x =
      (y - x) * (1 + (τ ^ 2 / 4) * ((y + x) ^ 2 + (y + a) ^ 2 + (x + a) ^ 2)) := fun x y ↦ by
    dsimp only [g]
    ring
  have hcoerc : ∀ {x y : ℝ}, x ≤ y → y - x ≤ g y - g x := by
    intro x y hxy
    have hnonneg : 0 ≤ (y - x) * ((τ ^ 2 / 4) * ((y + x) ^ 2 + (y + a) ^ 2 + (x + a) ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
    rw [hdiff]
    linarith
  have hstrict : StrictMono g := by
    intro x y hxy
    have hle := hcoerc hxy.le
    linarith
  have hcont : Continuous g := by
    dsimp only [g]
    fun_prop
  let xL : ℝ := min 0 (c - g 0)
  let xR : ℝ := max 0 (c - g 0)
  have hxL_nonpos : xL ≤ 0 := min_le_left _ _
  have hxR_nonneg : 0 ≤ xR := le_max_left _ _
  have hxLR : xL ≤ xR := hxL_nonpos.trans hxR_nonneg
  have hgL : g xL ≤ c := by
    have h1 := hcoerc hxL_nonpos
    have h2 : xL ≤ c - g 0 := min_le_right _ _
    linarith
  have hgR : c ≤ g xR := by
    have h1 := hcoerc hxR_nonneg
    have h2 : c - g 0 ≤ xR := le_max_right _ _
    linarith
  obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc hxLR hcont.continuousOn ⟨hgL, hgR⟩
  exact ⟨x₀, hx₀, fun y hy ↦ hstrict.injective (hy.trans hx₀.symm)⟩

/-- Global existence and uniqueness of the symmetrized DMM step for $M = I$ and
`ProbabilityTheory.quarticPotential` for every dimension $d \in \mathbb{N}$, every step size
$\tau \in \mathbb{R}$, and every initial phase-space state $z$. -/
theorem existsUnique_isDMMStep_one_quarticPotential (d : ℕ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃! Z, IsDMMStep (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ z Z := by
  have hcoord : ∀ i : Fin d, ∃! x : ℝ,
      x + (τ ^ 2 / 2) * (x ^ 2 + (z.1 i) ^ 2) * (x + z.1 i) = z.1 i + τ * z.2 i :=
    fun i ↦ existsUnique_scalar_quartic_dmm τ (z.1 i) (z.2 i)
  let Q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ Classical.choose (hcoord i).exists
  let P : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ z.2 i - τ * ((Q i) ^ 2 + (z.1 i) ^ 2) * (Q i + z.1 i)
  have hQ_spec : ∀ i : Fin d,
      Q i + (τ ^ 2 / 2) * ((Q i) ^ 2 + (z.1 i) ^ 2) * (Q i + z.1 i) = z.1 i + τ * z.2 i :=
    fun i ↦ Classical.choose_spec (hcoord i).exists
  refine ⟨(Q, P), ?_, ?_⟩
  · dsimp only
    rw [isDMMStep_one_quarticPotential_iff]
    intro i
    have hQi := hQ_spec i
    have hPi : P i = z.2 i - τ * ((Q i) ^ 2 + (z.1 i) ^ 2) * (Q i + z.1 i) := rfl
    refine ⟨?_, hPi⟩
    dsimp only
    rw [hPi]
    linarith
  · intro Z hZ
    rw [isDMMStep_one_quarticPotential_iff] at hZ
    have hZ1 : Z.1 = Q := by
      ext i
      obtain ⟨hZQi, hZPi⟩ := hZ i
      have hZ_cubic :
          Z.1 i + (τ ^ 2 / 2) * ((Z.1 i) ^ 2 + (z.1 i) ^ 2) * (Z.1 i + z.1 i) =
            z.1 i + τ * z.2 i := by
        rw [hZPi] at hZQi
        linarith
      exact (hcoord i).unique hZ_cubic (hQ_spec i)
    have hZ2 : Z.2 = P := by
      ext i
      obtain ⟨_, hZPi⟩ := hZ i
      rw [hZPi, hZ1]
    exact Prod.ext hZ1 hZ2

/-- For $M = I$ and `ProbabilityTheory.quarticPotential`, `dmmMap` globally solves `IsDMMStep` at
every step size $\tau \in \mathbb{R}$ and state $z$. -/
theorem isDMMStep_dmmMap_one_quarticPotential (d : ℕ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IsDMMStep (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ z
      (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ z) :=
  isDMMStep_dmmMap_of_exists (existsUnique_isDMMStep_one_quarticPotential d τ z).exists

/-- Graph characterization of `dmmMap` for $M = I$ and `ProbabilityTheory.quarticPotential` at
arbitrary step size $\tau \in \mathbb{R}$. -/
theorem dmmMap_one_quarticPotential_eq_iff {d : ℕ} (τ : ℝ)
    (z Z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ z = Z ↔
      IsDMMStep (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ z Z :=
  dmmMap_eq_iff_isDMMStep (existsUnique_isDMMStep_one_quarticPotential d τ)

/-- Global multi-step $R$-reversibility of `dmmMap` on the quartic generalized Gaussian benchmark
for every $d, k \in \mathbb{N}$ and $\tau \in \mathbb{R}$. -/
theorem momentumFlip_comp_iterate_dmmMap_one_quarticPotential (d : ℕ) (τ : ℝ) (k : ℕ) :
    momentumFlip ∘ (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ)^[k] ∘
      momentumFlip ∘ (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ)^[k] = id :=
  momentumFlip_comp_iterate_dmmMap_comp_momentumFlip_comp_iterate
    (existsUnique_isDMMStep_one_quarticPotential d τ) k

/-- Global bijectivity of `dmmMap` on the quartic generalized Gaussian benchmark for every
$d \in \mathbb{N}$ and $\tau \in \mathbb{R}$. -/
theorem bijective_dmmMap_one_quarticPotential (d : ℕ) (τ : ℝ) :
    Function.Bijective (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ) :=
  bijective_dmmMap (existsUnique_isDMMStep_one_quarticPotential d τ)

end QuarticGeneralizedGaussian

end Papers.arxiv_2206_06901

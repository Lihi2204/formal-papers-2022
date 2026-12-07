module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Nitya Gadhiwala, Ritvik R.
   Radhakrishnan, "Elliptic Harnack Inequality for ${\mathbb{Z}}^d$", arXiv:2201.11947 (v2),
   https://arxiv.org/abs/2201.11947, DOI: https://doi.org/10.2140/involve.2022.15.687. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.BoxConfinement
public import Papers.arxiv_2201_11947.LatticeGeometry

/-!
# Simple Symmetric Random Walk Law, Killed Transitions, and Green Function on $\mathbb{Z}^d$

Probabilistic foundations on $\mathbb{Z}^d$ (`Fin d → ℤ`) for the elliptic Harnack inequality
(`arXiv:2201.11947v2`), proved under standard Lean axioms:
1. **Simple random walk path-space law and transitions**: `srwLaw`, `srwProb`, symmetry,
   translation invariance, finite-speed propagation, and the Chapman–Kolmogorov identity.
2. **Entrance times and killed transitions**: `entranceTime`, `killedSrwProb`, finite-domain
   Chapman–Kolmogorov identities, walk lower bounds, and two-step ball lower bounds.
3. **Exit-time exponential tails and killed Green function**: uniform exponential exit-time tail
   bounds on finite domains, almost-sure finiteness of `boxExitTime`, `killedGreen`, and
   summability of `killedSrwProb`.

## Main declarations

- `Papers.«arxiv-2201.11947».srwLaw`,
  `Papers.«arxiv-2201.11947».srwProb`,
  `Papers.«arxiv-2201.11947».srwProb_eq_zero_of_lt_intL1Dist`,
  `Papers.«arxiv-2201.11947».srwProb_add_eq_tsum`
- `Papers.«arxiv-2201.11947».entranceTime`,
  `Papers.«arxiv-2201.11947».killedSrwProb`,
  `Papers.«arxiv-2201.11947».killedSrwProb_add_eq_tsum`,
  `Papers.«arxiv-2201.11947».killedSrwProb_add_eq_sum`,
  `Papers.«arxiv-2201.11947».killedSrwProb_ge_of_walk`,
  `Papers.«arxiv-2201.11947».killedSrwProb_add_succ_ge_of_mem_half_latticeBall`
- `Papers.«arxiv-2201.11947».killedGreen`,
  `Papers.«arxiv-2201.11947».exists_geom_bound_lt_boxExitTime`,
  `Papers.«arxiv-2201.11947».not_forall_exit_prob_le_one_sub_pow_floor_div`,
  `Papers.«arxiv-2201.11947».ae_boxExitTime_lt_top_of_finite`,
  `Papers.«arxiv-2201.11947».summable_killedSrwProb_of_finite`

## Source correspondence

- `arXiv:2201.11947v2` (`arxiv_submissionv3.tex`): Section 1 (lines 208–213) and Equations (2.1),
  (2.4), (2.5), and (3.12). See `README.md` (`## Formalization Notes`) for details on Equation
  (3.12) and `not_forall_exit_prob_le_one_sub_pow_floor_div`.
-/

public section
noncomputable section

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

namespace Papers.arxiv_2201_11947

/-! ### 1. Simple Symmetric Random Walk Law and Transition Probabilities -/

/-- Canonical path-space law $\mathbb{P}^x$ of simple random walk from $x \in \mathbb{Z}^d$. -/
def srwLaw (d : ℕ) (x : Fin d → ℤ) : Measure (ℕ → (Fin d → ℤ)) :=
  if hd : d = 0 then 0 else have : NeZero d := ⟨hd⟩
    markovChainLaw (Measure.dirac x) (latticeWalk d)

/-- Definitional expansion of `Papers.«arxiv-2201.11947».srwLaw`. -/
theorem srwLaw_def (d : ℕ) (x : Fin d → ℤ) : srwLaw d x = if hd : d = 0 then 0 else
    have : NeZero d := ⟨hd⟩; markovChainLaw (Measure.dirac x) (latticeWalk d) := (rfl)

/-- For $d \ge 1$ (`[NeZero d]`), `srwLaw d x` coincides with `markovChainLaw`. -/
theorem srwLaw_eq_markovChainLaw (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    srwLaw d x = markovChainLaw (Measure.dirac x) (latticeWalk d) := by
  rw [srwLaw_def, dite_eq_right (NeZero.ne d)]

/-- For $d \ge 1$ (`[NeZero d]`), `srwLaw d x` is a probability measure on path space. -/
instance instIsProbabilityMeasureSrwLaw (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    IsProbabilityMeasure (srwLaw d x) := by rw [srwLaw_eq_markovChainLaw]; infer_instance

private lemma srwLaw_zero_apply_ne_null (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    srwLaw d x {ω | ¬ ω 0 = x} = 0 :=
  srwLaw_eq_markovChainLaw d x ▸ ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x)

private lemma srwLaw_real_le_one (d : ℕ) (x : Fin d → ℤ) (s : Set (ℕ → (Fin d → ℤ))) :
    (srwLaw d x).real s ≤ 1 := by
  by_cases hd : d = 0
  · subst hd; rw [srwLaw_def, dite_eq_left rfl]; simp
  · have : NeZero d := ⟨hd⟩; rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- The $n$-step transition probability $p_n(x, y) = \mathbb{P}^x(X_n = y)$. -/
def srwProb (d : ℕ) (n : ℕ) (x y : Fin d → ℤ) : ℝ := (srwLaw d x).real {ω | ω n = y}

/-- Definitional expansion of `Papers.«arxiv-2201.11947».srwProb`. -/
theorem srwProb_def (d : ℕ) (n : ℕ) (x y : Fin d → ℤ) :
    srwProb d n x y = (srwLaw d x).real {ω | ω n = y} := (rfl)

/-- For $d \ge 1$ (`[NeZero d]`), `srwProb d n x y = ((latticeWalk d ^ n) x).real {y}`. -/
@[simp] theorem srwProb_eq_latticeWalk_pow (d : ℕ) [NeZero d] (n : ℕ) (x y : Fin d → ℤ) :
    srwProb d n x y = ((latticeWalk d ^ n) x).real {y} := by
  rw [srwProb_def, srwLaw_eq_markovChainLaw, measureReal_def,
    Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _),
    ← measureReal_def]

/-- Nonnegativity of `srwProb d n x y`. -/
theorem srwProb_nonneg (d : ℕ) (n : ℕ) (x y : Fin d → ℤ) :
    0 ≤ srwProb d n x y := measureReal_nonneg

/-- Upper bound `srwProb d n x y ≤ 1`. -/
theorem srwProb_le_one (d : ℕ) (n : ℕ) (x y : Fin d → ℤ) : srwProb d n x y ≤ 1 :=
  srwLaw_real_le_one d x _

/-- At $n = 0$ ($d \ge 1$), `srwProb d 0 x y` is the Kronecker delta $\mathbf{1}_{x = y}$. -/
theorem srwProb_zero (d : ℕ) [NeZero d] (x y : Fin d → ℤ) :
    srwProb d 0 x y = if x = y then 1 else 0 := by
  rw [srwProb_eq_latticeWalk_pow, ← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph,
    measureReal_def, ← Kernel.matrixPow_def, Kernel.matrixPow_zero_eq_ite]

/-- At $n = 1$ ($d \ge 1$), `srwProb d 1 x y` is $\frac{1}{2d}$ on neighbors and $0$ else. -/
theorem srwProb_one (d : ℕ) [NeZero d] (x y : Fin d → ℤ) :
    srwProb d 1 x y = if (SimpleGraph.latticeGraph d).Adj x y then 1 / (2 * (d : ℝ)) else 0 := by
  have hP : Kernel.IsStochasticMatrix (SimpleGraph.latticeGraph d).srwMatrix :=
    (SimpleGraph.latticeGraph d).isStochasticMatrix_srwMatrix fun v ↦ by
      rw [SimpleGraph.degree_latticeGraph]
      exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [srwProb_eq_latticeWalk_pow, ← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph,
    measureReal_def, ← Kernel.matrixPow_def, Kernel.matrixPow_one hP]
  by_cases hadj : (SimpleGraph.latticeGraph d).Adj x y
  · rw [ite_eq_left hadj, (SimpleGraph.latticeGraph d).srwMatrix_of_adj hadj,
      SimpleGraph.degree_latticeGraph, Nat.cast_mul, Nat.cast_ofNat, one_div]
  · rw [ite_eq_right hadj, (SimpleGraph.latticeGraph d).srwMatrix_of_not_adj hadj]

/-- Symmetry of $n$-step transition probabilities: `srwProb d n x y = srwProb d n y x`. -/
theorem srwProb_symm (d : ℕ) (n : ℕ) (x y : Fin d → ℤ) : srwProb d n x y = srwProb d n y x := by
  by_cases hd : d = 0
  · subst hd; simp [srwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩
    simp only [srwProb_eq_latticeWalk_pow, measureReal_def, latticeWalk_pow_symm]

/-- Right translation invariance of `srwProb`. -/
theorem srwProb_add_right (d : ℕ) (n : ℕ) (x y z : Fin d → ℤ) :
    srwProb d n (x + z) (y + z) = srwProb d n x y := by
  by_cases hd : d = 0
  · subst hd; simp [srwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩
    simp only [srwProb_eq_latticeWalk_pow, measureReal_def, latticeWalk_pow_add_right]

private lemma intL1Norm_sum_le {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℤ)) :
    intL1Norm (∑ t ∈ s, f t) ≤ ∑ t ∈ s, intL1Norm (f t) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (intL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Finite-speed propagation: if $n < d(x, y)$, then `srwProb d n x y = 0`. -/
theorem srwProb_eq_zero_of_lt_intL1Dist {d n : ℕ} {x y : Fin d → ℤ}
    (h : n < intL1Dist x y) : srwProb d n x y = 0 := by
  by_cases hd : d = 0
  · subst hd; simp [srwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩; rw [srwProb_eq_latticeWalk_pow, latticeWalk_pow_real_singleton]
    have hnorm1 (p : Fin d × Bool) : intL1Norm (latticeSignedBasis d p) = 1 := by
      rw [show latticeSignedBasis d p = intAxisPoint d p.1 (if p.2 then 1 else -1) by
        ext j; simp [latticeSignedBasis_apply, intAxisPoint_apply], intL1Norm_intAxisPoint]
      cases p.2 <;> rfl
    have hempty : ({w : Fin n → Fin d × Bool |
        x + ∑ t : Fin n, latticeSignedBasis d (w t) = y} : Finset _) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w _ hw
      have hsub : y - x = ∑ t : Fin n, latticeSignedBasis d (w t) := (eq_sub_of_add_eq' hw).symm
      have hle : intL1Dist x y ≤ n :=
        calc intL1Dist x y = intL1Norm (y - x) := by rw [intL1Dist_comm, intL1Dist_def]
          _ ≤ ∑ t : Fin n, intL1Norm (latticeSignedBasis d (w t)) :=
              hsub ▸ intL1Norm_sum_le Finset.univ _
          _ = n := by simp [hnorm1]
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Chapman–Kolmogorov identity: $p_{m + n}(x, y) = \sum_z p_m(x, z) \, p_n(z, y)$. -/
theorem srwProb_add_eq_tsum (d : ℕ) (m n : ℕ) (x y : Fin d → ℤ) :
    srwProb d (m + n) x y = ∑' z : Fin d → ℤ, srwProb d m x z * srwProb d n z y := by
  by_cases hd : d = 0
  · subst hd; simp [srwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩
    have hP : Kernel.IsStochasticMatrix (SimpleGraph.latticeGraph d).srwMatrix :=
      (SimpleGraph.latticeGraph d).isStochasticMatrix_srwMatrix fun v ↦ by
        rw [SimpleGraph.degree_latticeGraph]
        exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (NeZero.ne d))
    simp_rw [srwProb_eq_latticeWalk_pow,
      ← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph, measureReal_def,
      ← Kernel.matrixPow_def]
    exact Kernel.matrixPow_add hP m n x y

/-! ### 2. Entrance Times and Killed Transition Probabilities -/

/-- First entrance time $T_D = \inf \{k \ge 0 : \omega_k \in D\}$, valued in $\mathbb{N}_\infty$. -/
def entranceTime {V : Type*} (D : Set V) (ω : ℕ → V) : ℕ∞ :=
  hittingAfter (fun k (ω : ℕ → V) ↦ ω k) D 0 ω

/-- Definitional expansion of `Papers.«arxiv-2201.11947».entranceTime`. -/
theorem entranceTime_def {V : Type*} (D : Set V) (ω : ℕ → V) :
    entranceTime D ω = (hittingAfter (fun k (ω : ℕ → V) ↦ ω k) D 0 ω : ℕ∞) := (rfl)

/-- The entrance time into $D^c$ coincides with `TauCeti.Probability.boxExitTime D`. -/
@[simp] theorem entranceTime_compl {V : Type*} (D : Set V) (ω : ℕ → V) :
    entranceTime Dᶜ ω = boxExitTime D ω := by rw [entranceTime_def, boxExitTime_def]

/-- Characterization of `entranceTime D ω ≤ n`. -/
@[simp, grind =] theorem entranceTime_le_iff {V : Type*} (D : Set V) (ω : ℕ → V) (n : ℕ) :
    entranceTime D ω ≤ n ↔ ∃ k ≤ n, ω k ∈ D := by
  rw [← compl_compl D, entranceTime_compl, boxExitTime_le_iff]; simp

/-- Characterization of `entranceTime D ω < n`. -/
@[simp, grind =] theorem entranceTime_lt_iff {V : Type*} (D : Set V) (ω : ℕ → V) (n : ℕ) :
    entranceTime D ω < n ↔ ∃ k < n, ω k ∈ D := by
  rw [← compl_compl D, entranceTime_compl, boxExitTime_lt_iff]; simp

/-- Characterization of `(n : ℕ∞) ≤ entranceTime D ω`. -/
@[simp, grind =] theorem le_entranceTime_iff {V : Type*} (D : Set V) (ω : ℕ → V) (n : ℕ) :
    (n : ℕ∞) ≤ entranceTime D ω ↔ ∀ k < n, ω k ∉ D := by
  rw [← compl_compl D, entranceTime_compl, le_boxExitTime_iff]; simp

/-- `entranceTime D ω = ⊤` iff $\omega$ never visits $D$. -/
@[simp, grind =] theorem entranceTime_eq_top_iff {V : Type*} (D : Set V) (ω : ℕ → V) :
    entranceTime D ω = ⊤ ↔ ∀ k : ℕ, ω k ∉ D := by
  rw [← compl_compl D, entranceTime_compl, boxExitTime_eq_top_iff]; simp

/-- Measurability of `entranceTime D` for any measurable subset $D \subseteq V$. -/
theorem measurable_entranceTime {V : Type*} [MeasurableSpace V] {D : Set V}
    (hD : MeasurableSet D) : Measurable (entranceTime D) := by
  have heq : entranceTime D = boxExitTime Dᶜ := funext fun ω ↦ by
    rw [← entranceTime_compl, compl_compl]
  exact heq ▸ measurable_boxExitTime hD.compl

/-- Killed $n$-step transition probability $p_n^D(x, y) = \mathbb{P}^x(X_n = y,\, n < \tau_D)$. -/
def killedSrwProb (d : ℕ) (D : Set (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) : ℝ :=
  (srwLaw d x).real {ω | ω n = y ∧ (n : ℕ∞) < boxExitTime D ω}

/-- Definitional expansion of `Papers.«arxiv-2201.11947».killedSrwProb`. -/
theorem killedSrwProb_def (d : ℕ) (D : Set (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) :
    killedSrwProb d D n x y =
      (srwLaw d x).real {ω | ω n = y ∧ (n : ℕ∞) < boxExitTime D ω} := (rfl)

private lemma measurableSet_lt_boxExitTime (d : ℕ) (D : Set (Fin d → ℤ)) (n : ℕ) :
    MeasurableSet {ω : ℕ → (Fin d → ℤ) | (n : ℕ∞) < boxExitTime D ω} := by
  simpa [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top n)] using
    measurableSet_le_boxExitTime (B := D) MeasurableSet.of_discrete (n + 1)

private lemma measurableSet_killedEvent (d : ℕ) (D : Set (Fin d → ℤ)) (n : ℕ) (y : Fin d → ℤ) :
    MeasurableSet {ω : ℕ → (Fin d → ℤ) | ω n = y ∧ (n : ℕ∞) < boxExitTime D ω} :=
  ((measurableSet_singleton y).preimage (measurable_pi_apply n)).inter
    (measurableSet_lt_boxExitTime d D n)

/-- Nonnegativity of `killedSrwProb d D n x y`. -/
theorem killedSrwProb_nonneg (d : ℕ) (D : Set (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) :
    0 ≤ killedSrwProb d D n x y := measureReal_nonneg

/-- `killedSrwProb d D n x y` is bounded above by `srwProb d n x y`. -/
theorem killedSrwProb_le_srwProb (d : ℕ) (D : Set (Fin d → ℤ)) (n : ℕ) (x y : Fin d → ℤ) :
    killedSrwProb d D n x y ≤ srwProb d n x y := by
  by_cases hd : d = 0; · subst hd; simp [killedSrwProb_def, srwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩; exact measureReal_mono (fun _ h ↦ h.1) (measure_ne_top _ _)

/-- `killedSrwProb d D n x y` is bounded above by $\mathbb{P}^x(n < \tau_D)$. -/
theorem killedSrwProb_le_prob_lt_boxExitTime (d : ℕ) (D : Set (Fin d → ℤ)) (n : ℕ)
    (x y : Fin d → ℤ) :
    killedSrwProb d D n x y ≤ (srwLaw d x).real {ω | (n : ℕ∞) < boxExitTime D ω} := by
  by_cases hd : d = 0; · subst hd; simp [killedSrwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩; exact measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)

/-- If $x \notin D$, then `killedSrwProb d D n x y = 0`. -/
theorem killedSrwProb_eq_zero_of_notMem_left {d : ℕ} {D : Set (Fin d → ℤ)} (n : ℕ)
    {x y : Fin d → ℤ} (hx : x ∉ D) : killedSrwProb d D n x y = 0 := by
  by_cases hd : d = 0; · subst hd; simp [killedSrwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩; rw [killedSrwProb_def, measureReal_def]
    have hsub : {ω : ℕ → (Fin d → ℤ) | ω n = y ∧ (n : ℕ∞) < boxExitTime D ω} ⊆
        {ω | ¬ ω 0 = x} := fun ω ⟨_, hlt⟩ h0 ↦
      hx (h0 ▸ (lt_boxExitTime_iff D ω n).mp hlt 0 (Nat.zero_le n))
    rw [measure_mono_null hsub (srwLaw_zero_apply_ne_null d x), ENNReal.toReal_zero]

/-- If $y \notin D$, then `killedSrwProb d D n x y = 0`. -/
theorem killedSrwProb_eq_zero_of_notMem_right {d : ℕ} {D : Set (Fin d → ℤ)} (n : ℕ)
    {x y : Fin d → ℤ} (hy : y ∉ D) : killedSrwProb d D n x y = 0 := by
  rw [killedSrwProb_def]
  have hempty : {ω : ℕ → (Fin d → ℤ) | ω n = y ∧ (n : ℕ∞) < boxExitTime D ω} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, lt_boxExitTime_iff, Set.mem_empty_iff_false, iff_false,
      not_and]; exact fun hωn hall ↦ hy (hωn ▸ hall n le_rfl)
  rw [hempty, measureReal_empty]

/-- At $n = 0$ ($d \ge 1$), `killedSrwProb d D 0 x y = if x ∈ D ∧ x = y then 1 else 0`. -/
theorem killedSrwProb_zero (d : ℕ) [NeZero d] (D : Set (Fin d → ℤ)) (x y : Fin d → ℤ)
    [Decidable (x ∈ D)] : killedSrwProb d D 0 x y = if x ∈ D ∧ x = y then 1 else 0 := by
  by_cases hx : x ∈ D
  · by_cases hxy : x = y
    · subst hxy; rw [ite_eq_left ⟨hx, rfl⟩, killedSrwProb_def, measureReal_def]
      have hae : {ω : ℕ → (Fin d → ℤ) | ω 0 = x ∧ ((0 : ℕ) : ℕ∞) < boxExitTime D ω} =ᵐ[srwLaw d x]
          Set.univ := by
        rw [srwLaw_eq_markovChainLaw]
        filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x] with ω hω0
        exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ ⟨hω0,
          (lt_boxExitTime_iff D ω 0).mpr fun k hk ↦ by rw [Nat.le_zero.mp hk, hω0]; exact hx⟩⟩
      rw [measure_congr hae, measure_univ, ENNReal.toReal_one]
    · rw [ite_eq_right (fun h : x ∈ D ∧ x = y ↦ hxy h.2), killedSrwProb_def, measureReal_def]
      have hsub : {ω : ℕ → (Fin d → ℤ) | ω 0 = y ∧ ((0 : ℕ) : ℕ∞) < boxExitTime D ω} ⊆
          {ω | ¬ ω 0 = x} := fun ω ⟨h0y, _⟩ h0x ↦ hxy (h0x.symm.trans h0y)
      rw [measure_mono_null hsub (srwLaw_zero_apply_ne_null d x), ENNReal.toReal_zero]
  · rw [ite_eq_right (fun h : x ∈ D ∧ x = y ↦ hx h.1)]
    exact killedSrwProb_eq_zero_of_notMem_left 0 hx

/-- At $n = 1$ ($d \ge 1$), `killedSrwProb d D 1 x y` is `srwProb d 1 x y` on $D \times D$. -/
theorem killedSrwProb_one (d : ℕ) [NeZero d] (D : Set (Fin d → ℤ)) (x y : Fin d → ℤ)
    [Decidable (x ∈ D)] [Decidable (y ∈ D)] :
    killedSrwProb d D 1 x y = if x ∈ D ∧ y ∈ D then srwProb d 1 x y else 0 := by
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · rw [ite_eq_left ⟨hx, hy⟩, killedSrwProb_def, srwProb_def, measureReal_def, measureReal_def]
      have hae : {ω : ℕ → (Fin d → ℤ) | ω 1 = y ∧ ((1 : ℕ) : ℕ∞) < boxExitTime D ω} =ᵐ[srwLaw d x]
          {ω | ω 1 = y} := by
        rw [srwLaw_eq_markovChainLaw]
        filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x] with ω hω0
        exact ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, (lt_boxExitTime_iff D ω 1).mpr fun k hk ↦ by
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · exact hω0.symm ▸ hx
          · exact h1.symm ▸ hy⟩⟩
      rw [measure_congr hae]
    · rw [ite_eq_right (fun h : x ∈ D ∧ y ∈ D ↦ hy h.2)]
      exact killedSrwProb_eq_zero_of_notMem_right 1 hy
  · rw [ite_eq_right (fun h : x ∈ D ∧ y ∈ D ↦ hx h.1)]
    exact killedSrwProb_eq_zero_of_notMem_left 1 hx

private lemma killedSrwProb_ENNReal_mul_shift (d : ℕ) [NeZero d] (D : Set (Fin d → ℤ)) (m : ℕ)
    (x z : Fin d → ℤ) {G : Set (ℕ → (Fin d → ℤ))} (hG : MeasurableSet G) :
    srwLaw d x ({ω | ω m = z ∧ (m : ℕ∞) < boxExitTime D ω} ∩ (shift (Fin d → ℤ))^[m] ⁻¹' G) =
      srwLaw d x {ω | ω m = z ∧ (m : ℕ∞) < boxExitTime D ω} * srwLaw d z G := by
  let A : Set (Fin (m + 1) → Fin d → ℤ) :=
    {w | w (Fin.last m) = z ∧ ∀ j : Fin (m + 1), w j ∈ D}
  let H : Set (ℕ → (Fin d → ℤ)) := (fun (ω : ℕ → (Fin d → ℤ)) (j : Fin (m + 1)) ↦ ω j.1) ⁻¹' A
  have hH : H = {ω | ω m = z ∧ (m : ℕ∞) < boxExitTime D ω} := by
    ext ω; simp only [H, A, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last, lt_boxExitTime_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk ↦ h2 ⟨k, Nat.lt_succ_of_le hk⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 (Nat.lt_succ_iff.mp j.2)⟩⟩
  have hmarkov : (((srwLaw d x).restrict H).map (shift (Fin d → ℤ))^[m]) =
      markovChainLaw ((((srwLaw d x).restrict H).map fun ω ↦ ω m)) (latticeWalk d) := by
    rw [srwLaw_eq_markovChainLaw]; exact Measure.markovChainLaw_restrict_map_shift_iterate
      (Measure.dirac x) (latticeWalk d) m (A := A) MeasurableSet.of_discrete
  calc srwLaw d x ({ω | ω m = z ∧ (m : ℕ∞) < boxExitTime D ω} ∩ (shift (Fin d → ℤ))^[m] ⁻¹' G)
      = (((srwLaw d x).restrict H).map (shift (Fin d → ℤ))^[m]) G := by
          rw [← hH, Measure.map_apply (measurable_shift_iterate m) hG,
            Measure.restrict_apply (hG.preimage (measurable_shift_iterate m)), Set.inter_comm]
    _ = ∫⁻ ω in H, srwLaw d (ω m) G ∂(srwLaw d x) := by
          rw [hmarkov, Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hG (Kernel.aemeasurable _),
            lintegral_map (Kernel.measurable_coe _ hG) (measurable_pi_apply m)]
          exact lintegral_congr fun ω ↦ by
            simp [srwLaw_eq_markovChainLaw, Measure.markovChainLaw_eq_comp]
    _ = ∫⁻ _ω in H, srwLaw d z G ∂(srwLaw d x) :=
          setLIntegral_congr_fun (MeasurableSet.of_discrete.preimage (by fun_prop))
            fun ω hω ↦ by rw [hH] at hω; rw [hω.1]
    _ = srwLaw d x {ω | ω m = z ∧ (m : ℕ∞) < boxExitTime D ω} * srwLaw d z G := by
          rw [setLIntegral_const, hH, mul_comm]

/-- Chapman–Kolmogorov identity: $p_{m + n}^D(x, y) = \sum_z p_m^D(x, z) \, p_n^D(z, y)$. -/
theorem killedSrwProb_add_eq_tsum (d : ℕ) (D : Set (Fin d → ℤ)) (m n : ℕ) (x y : Fin d → ℤ) :
    killedSrwProb d D (m + n) x y =
      ∑' z : Fin d → ℤ, killedSrwProb d D m x z * killedSrwProb d D n z y := by
  by_cases hd : d = 0
  · subst hd; simp [killedSrwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩
    let E (z : Fin d → ℤ) : Set (ℕ → (Fin d → ℤ)) :=
      {ω | ω m = z ∧ (m : ℕ∞) < boxExitTime D ω} ∩
        (shift (Fin d → ℤ))^[m] ⁻¹' {η | η n = y ∧ (n : ℕ∞) < boxExitTime D η}
    have hE_meas (z : Fin d → ℤ) : MeasurableSet (E z) :=
      (measurableSet_killedEvent d D m z).inter
        ((measurableSet_killedEvent d D n y).preimage (measurable_shift_iterate m))
    have hdisj : Pairwise (Disjoint on E) := fun z₁ z₂ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.1.symm.trans h2.1.1)
    have hunion : {ω : ℕ → (Fin d → ℤ) | ω (m + n) = y ∧ ((m + n : ℕ) : ℕ∞) < boxExitTime D ω} =
        ⋃ z : Fin d → ℤ, E z := by
      ext ω; dsimp only [E]
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        lt_boxExitTime_iff, shift_iterate_apply]
      refine ⟨fun ⟨hymn, hall⟩ ↦ ⟨ω m, ⟨rfl, fun k hk ↦ hall k (by omega)⟩,
        by simpa [Nat.add_comm] using hymn, ?_⟩, ?_⟩
      · intro j hj; simpa [Nat.add_comm] using hall (m + j) (by omega)
      · rintro ⟨_, ⟨_, hmD⟩, hyn, hnD⟩
        refine ⟨by simpa [Nat.add_comm] using hyn, fun k hk ↦ ?_⟩
        by_cases hkm : k ≤ m
        · exact hmD k hkm
        · simpa [show k - m + m = k by omega] using hnD (k - m) (by omega)
    rw [killedSrwProb_def, hunion, measureReal_def, measure_iUnion hdisj hE_meas,
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
    refine tsum_congr fun z ↦ ?_
    rw [killedSrwProb_ENNReal_mul_shift d D m x z (measurableSet_killedEvent d D n y),
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← killedSrwProb_def,
      ← killedSrwProb_def]

/-- Finite-domain Chapman–Kolmogorov identity for `killedSrwProb` on a `Finset`. -/
theorem killedSrwProb_add_eq_sum (d : ℕ) (D : Finset (Fin d → ℤ)) (m n : ℕ) (x y : Fin d → ℤ) :
    killedSrwProb d (D : Set (Fin d → ℤ)) (m + n) x y =
      ∑ z ∈ D, killedSrwProb d (D : Set (Fin d → ℤ)) m x z *
        killedSrwProb d (D : Set (Fin d → ℤ)) n z y := by
  rw [killedSrwProb_add_eq_tsum]; exact tsum_eq_sum fun z hz ↦ by
    rw [killedSrwProb_eq_zero_of_notMem_right m (by simpa using hz), zero_mul]

/-- Summing $p_n^D(x, y)$ over a `Finset` $D$ yields $\mathbb{P}^x(n < \tau_D)$. -/
theorem sum_killedSrwProb_eq_prob_lt_boxExitTime (d : ℕ) (D : Finset (Fin d → ℤ)) (n : ℕ)
    (x : Fin d → ℤ) : ∑ y ∈ D, killedSrwProb d (D : Set (Fin d → ℤ)) n x y =
      (srwLaw d x).real {ω | (n : ℕ∞) < boxExitTime (D : Set (Fin d → ℤ)) ω} := by
  by_cases hd : d = 0
  · subst hd; simp [killedSrwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩
    have hunion : {ω : ℕ → (Fin d → ℤ) | (n : ℕ∞) < boxExitTime (D : Set (Fin d → ℤ)) ω} =
        ⋃ y ∈ D, {ω | ω n = y ∧ (n : ℕ∞) < boxExitTime (D : Set (Fin d → ℤ)) ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lt_boxExitTime_iff, Finset.mem_coe]
      exact ⟨fun h ↦ ⟨ω n, h n le_rfl, rfl, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
    have hdisj : Set.PairwiseDisjoint (D : Set (Fin d → ℤ)) (fun y ↦
        {ω : ℕ → (Fin d → ℤ) | ω n = y ∧ (n : ℕ∞) < boxExitTime (D : Set (Fin d → ℤ)) ω}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    rw [hunion, measureReal_biUnion_finset hdisj
      (fun y _ ↦ measurableSet_killedEvent d (D : Set (Fin d → ℤ)) n y)
      (fun _ _ ↦ measure_ne_top _ _)]; rfl

private lemma srwLaw_real_prefix_singleton_of_adj (d : ℕ) [NeZero d] {n : ℕ}
    {w : Fin (n + 1) → (Fin d → ℤ)} {x : Fin d → ℤ} (hw0 : w 0 = x)
    (hadj : ∀ k : Fin n, (SimpleGraph.latticeGraph d).Adj (w k.castSucc) (w k.succ)) :
    (srwLaw d x).real {ω | ∀ i : Fin (n + 1), ω i.1 = w i} = (2 * (d : ℝ)) ^ (-(n : ℤ)) := by
  have hpre : {ω : ℕ → (Fin d → ℤ) | ∀ i : Fin (n + 1), ω i.1 = w i} =
      (fun (ω : ℕ → (Fin d → ℤ)) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w} := by ext ω; simp [funext_iff]
  have hm : Measurable fun (ω : ℕ → (Fin d → ℤ)) (i : Fin (n + 1)) ↦ ω i.1 := by fun_prop
  have hstep (k : Fin n) : latticeWalk d (w k.castSucc) {w k.succ} = (2 * (d : ℝ≥0∞))⁻¹ := by
    obtain ⟨p, hp⟩ := hadj k; rw [hp, latticeWalk_apply_add_signedBasis]
  rw [measureReal_def, srwLaw_eq_markovChainLaw, hpre,
    ← Measure.map_apply hm (measurableSet_singleton w),
    markovChainLaw_map_prefix_apply_singleton, hw0, Measure.dirac_apply_of_mem rfl, one_mul]
  simp_rw [hstep, Finset.prod_const, Finset.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, inv_pow, zpow_neg, zpow_natCast]

private lemma killedSrwProb_ge_of_chain (d : ℕ) [NeZero d] {D : Set (Fin d → ℤ)} {n : ℕ}
    {x y : Fin d → ℤ} {w : Fin (n + 1) → (Fin d → ℤ)} (hw0 : w 0 = x)
    (hwlast : w (Fin.last n) = y) (hwD : ∀ i, w i ∈ D)
    (hadj : ∀ k : Fin n, (SimpleGraph.latticeGraph d).Adj (w k.castSucc) (w k.succ)) :
    (2 * (d : ℝ)) ^ (-(n : ℤ)) ≤ killedSrwProb d D n x y := by
  rw [← srwLaw_real_prefix_singleton_of_adj d hw0 hadj, killedSrwProb_def]
  refine measureReal_mono (fun ω hω ↦ ⟨by simpa [hwlast] using hω (Fin.last n), ?_⟩)
    (measure_ne_top _ _)
  rw [lt_boxExitTime_iff]
  exact fun k hk ↦ by simpa [hω ⟨k, Nat.lt_succ_of_le hk⟩] using hwD ⟨k, Nat.lt_succ_of_le hk⟩

/-- **Walk lower bound for `killedSrwProb`**: for $d \ge 1$ and a walk $p$ of length $n$ supported
in $D$, $(2d)^{-n} \le p_n^D(x, y)$. -/
theorem killedSrwProb_ge_of_walk (d : ℕ) [NeZero d] {D : Set (Fin d → ℤ)} {n : ℕ}
    {x y : Fin d → ℤ} (p : (SimpleGraph.latticeGraph d).Walk x y) (hlen : p.length = n)
    (hpD : ∀ z ∈ p.support, z ∈ D) : (2 * (d : ℝ)) ^ (-(n : ℤ)) ≤ killedSrwProb d D n x y := by
  subst hlen; exact killedSrwProb_ge_of_chain d (w := fun i : Fin (p.length + 1) ↦ p.getVert i.1)
    p.getVert_zero p.getVert_length
    (fun i ↦ hpD _ (p.getVert_mem_support i.1)) fun k ↦ p.adj_getVert_succ k.2

/-- **Two-step ball lower bound for `killedSrwProb`**: for $d \ge 1$, $R \ge 2$,
$x, y \in B(x_0, R / 2)$, and $n \ge \max\{1, d(x, y)\}$,
$(2d)^{-(n + 1)} \le p_n^{B(x_0, R)}(x, y) + p_{n + 1}^{B(x_0, R)}(x, y)$. -/
theorem killedSrwProb_add_succ_ge_of_mem_half_latticeBall (d : ℕ) [NeZero d]
    {x₀ x y : Fin d → ℤ} {R : ℝ} (hR : 2 ≤ R) (hx : x ∈ latticeBall x₀ (R / 2))
    (hy : y ∈ latticeBall x₀ (R / 2)) {n : ℕ} (hn : max 1 (intL1Dist x y) ≤ n) :
    (2 * (d : ℝ)) ^ (-((n + 1 : ℕ) : ℤ)) ≤
      killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y +
        killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + 1) x y := by
  let B := latticeBall x₀ R; let L : ℕ := intL1Dist x y
  have hLn : L ≤ n := (le_max_right 1 L).trans hn
  obtain ⟨γ, hγ0, hγlast, hγadj, hγmem, _⟩ := exists_geodesic_in_latticeBall hx hy
  have hsub_ball : latticeBall x₀ (R / 2) ⊆ B := latticeBall_mono x₀ (by linarith)
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let y' : Fin d → ℤ := y + latticeSignedBasis d (i₀, true)
  have hyy' : (SimpleGraph.latticeGraph d).Adj y y' := ⟨(i₀, true), rfl⟩
  have hy_B : y ∈ B := hsub_ball hy
  have hy'_B : y' ∈ B := by
    rw [mem_latticeBall] at hy ⊢
    have hstep1 : intL1Dist y' y = 1 := by
      rw [← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
        ← latticeGraph_eq_intLatticeGraph]
      exact hyy'.symm
    have htri : (intL1Dist y' x₀ : ℝ) ≤ 1 + (intL1Dist y x₀ : ℝ) := by
      exact_mod_cast (intL1Dist_triangle y' y x₀).trans (by rw [hstep1])
    linarith
  have hd_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
    linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))]
  have hp1_yy' : killedSrwProb d (B : Set (Fin d → ℤ)) 1 y y' = (2 * (d : ℝ))⁻¹ := by
    rw [killedSrwProb_one, ite_eq_left ⟨hy_B, hy'_B⟩, srwProb_one, ite_eq_left hyy', one_div]
  have hp1_y'y : killedSrwProb d (B : Set (Fin d → ℤ)) 1 y' y = (2 * (d : ℝ))⁻¹ := by
    rw [killedSrwProb_one, ite_eq_left ⟨hy'_B, hy_B⟩, srwProb_one, ite_eq_left hyy'.symm, one_div]
  have hstep_sum {m : ℕ} {u v w : Fin d → ℤ} (hv : v ∈ B) :
      killedSrwProb d (B : Set (Fin d → ℤ)) m u v * killedSrwProb d (B : Set (Fin d → ℤ)) 1 v w ≤
        killedSrwProb d (B : Set (Fin d → ℤ)) (m + 1) u w := by
    rw [killedSrwProb_add_eq_sum]
    exact Finset.single_le_sum (f := fun z ↦ killedSrwProb d (B : Set (Fin d → ℤ)) m u z *
      killedSrwProb d (B : Set (Fin d → ℤ)) 1 z w)
      (fun _ _ ↦ mul_nonneg (killedSrwProb_nonneg _ _ _ _ _) (killedSrwProb_nonneg _ _ _ _ _)) hv
  have hex_even (k : ℕ) : (2 * (d : ℝ)) ^ (-((L + 2 * k : ℕ) : ℤ)) ≤
      killedSrwProb d (B : Set (Fin d → ℤ)) (L + 2 * k) x y := by
    induction k with
    | zero =>
      simpa using killedSrwProb_ge_of_chain d hγ0 hγlast (fun i ↦ hsub_ball (hγmem i)) hγadj
    | succ k ih =>
      have h1 := hstep_sum (m := L + 2 * k) (u := x) (w := y') hy_B
      have h2 := hstep_sum (m := L + 2 * k + 1) (u := x) (w := y) hy'_B
      rw [hp1_yy'] at h1; rw [hp1_y'y] at h2
      calc (2 * (d : ℝ)) ^ (-((L + 2 * (k + 1) : ℕ) : ℤ))
          = (2 * (d : ℝ)) ^ (-((L + 2 * k : ℕ) : ℤ)) * (2 * (d : ℝ))⁻¹ * (2 * (d : ℝ))⁻¹ := by
              rw [show (L + 2 * (k + 1) : ℕ) = (L + 2 * k) + 1 + 1 by omega]
              simp only [Nat.cast_add, Nat.cast_one, neg_add_rev,
                zpow_add₀ (by positivity : (2 * (d : ℝ)) ≠ 0), zpow_neg_one]; ring
        _ ≤ killedSrwProb d (B : Set (Fin d → ℤ)) (L + 2 * k) x y *
              (2 * (d : ℝ))⁻¹ * (2 * (d : ℝ))⁻¹ := by gcongr
        _ ≤ killedSrwProb d (B : Set (Fin d → ℤ)) (L + 2 * (k + 1)) x y := by
              rw [show L + 2 * (k + 1) = L + 2 * k + 1 + 1 by omega]
              exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  rcases Nat.even_or_odd' (n - L) with ⟨k, hk | hk⟩
  · have hn_eq : n = L + 2 * k := by omega
    linarith [zpow_le_zpow_right₀ hd_ge1 (by omega : -((n + 1 : ℕ) : ℤ) ≤ -(n : ℤ)),
      killedSrwProb_nonneg d (B : Set (Fin d → ℤ)) (n + 1) x y, hn_eq ▸ hex_even k]
  · have hn1_eq : n + 1 = L + 2 * (k + 1) := by omega
    linarith [killedSrwProb_nonneg d (B : Set (Fin d → ℤ)) n x y, hn1_eq ▸ hex_even (k + 1)]

/-! ### 3. Exit-Time Exponential Tail Bounds and Killed Green Function -/

/-- Killed Green function $g_D(x, y) = \sum_{n = 0}^\infty p_n^D(x, y)$. -/
def killedGreen (d : ℕ) (D : Set (Fin d → ℤ)) (x y : Fin d → ℤ) : ℝ :=
  ∑' n : ℕ, killedSrwProb d D n x y

/-- Definitional expansion of `Papers.«arxiv-2201.11947».killedGreen`. -/
theorem killedGreen_def (d : ℕ) (D : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    killedGreen d D x y = ∑' n : ℕ, killedSrwProb d D n x y := (rfl)

/-- Nonnegativity of `killedGreen d D x y`. -/
theorem killedGreen_nonneg (d : ℕ) (D : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    0 ≤ killedGreen d D x y := tsum_nonneg fun n ↦ killedSrwProb_nonneg d D n x y

/-- **Uniform exponential exit-time tail bound on finite domains**: for $d \ge 1$ (`[NeZero d]`)
and finite $D \subseteq \mathbb{Z}^d$, there exist $C, c > 0$ such that
$\mathbb{P}^x(n < \tau_D) \le C \exp(-c n)$ for all $x \in \mathbb{Z}^d$ and $n \in \mathbb{N}$. -/
theorem exists_geom_bound_lt_boxExitTime (d : ℕ) [NeZero d] {D : Set (Fin d → ℤ)}
    (hD : D.Finite) : ∃ C > 0, ∃ c > 0, ∀ (x : Fin d → ℤ) (n : ℕ),
      (srwLaw d x).real {ω | (n : ℕ∞) < boxExitTime D ω} ≤ C * Real.exp (-c * (n : ℝ)) := by
  let B : Finset (Fin d → ℤ) := hD.toFinset
  have hB : (B : Set (Fin d → ℤ)) = D := hD.coe_toFinset
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let M : ℕ := B.sup fun z : Fin d → ℤ ↦ (z i₀).natAbs
  let K : ℕ := 2 * M + 1; have hK_pos : 1 ≤ K := by omega
  let p : ℝ := (2 * (d : ℝ)) ^ (-(K : ℤ))
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hp_pos : 0 < p := zpow_pos (by positivity) _
  have hp_le_half : p ≤ 1 / 2 :=
    calc p = ((2 * (d : ℝ))⁻¹) ^ K := by dsimp only [p]; rw [zpow_neg, zpow_natCast, inv_pow]
      _ ≤ ((2 * (d : ℝ))⁻¹) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hK_pos
      _ ≤ 1 / 2 := by rw [pow_one, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  have hstep_escape (z : Fin d → ℤ) :
      (srwLaw d z).real {ω | (K : ℕ∞) < boxExitTime D ω} ≤ 1 - p := by
    by_cases hz : z ∈ D
    · let w : Fin (K + 1) → (Fin d → ℤ) :=
        fun j ↦ z + (j.1 : ℤ) • latticeSignedBasis d (i₀, true)
      have hw0 : w 0 = z := by simp [w]
      have hadj (k : Fin K) : (SimpleGraph.latticeGraph d).Adj (w k.castSucc) (w k.succ) :=
        ⟨(i₀, true), by ext j; simp only [w, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
          Nat.cast_one, add_smul, one_smul, Pi.add_apply]; ring⟩
      have hw_notMem : w (Fin.last K) ∉ D := fun hmem ↦ by
        have hz_abs : (z i₀).natAbs ≤ M := Finset.le_sup (f := fun u : Fin d → ℤ ↦ (u i₀).natAbs)
          (hD.mem_toFinset.mpr hz)
        have hw_abs : (w (Fin.last K) i₀).natAbs ≤ M :=
          Finset.le_sup (f := fun u : Fin d → ℤ ↦ (u i₀).natAbs) (hD.mem_toFinset.mpr hmem)
        have hw_coord : w (Fin.last K) i₀ = z i₀ + (2 * M + 1 : ℕ) := by simp [w, K]
        omega
      have hsub : {ω : ℕ → (Fin d → ℤ) | ∀ j : Fin (K + 1), ω j.1 = w j} ⊆
          {ω | (K : ℕ∞) < boxExitTime D ω}ᶜ := fun ω hω hstay ↦ by
        have hK := (lt_boxExitTime_iff D ω K).mp hstay K le_rfl
        have hlast : ω K = w (Fin.last K) := hω (Fin.last K); exact hw_notMem (hlast ▸ hK)
      linarith [probReal_compl_eq_one_sub (μ := srwLaw d z) (measurableSet_lt_boxExitTime d D K),
        srwLaw_real_prefix_singleton_of_adj d hw0 hadj,
        measureReal_mono (μ := srwLaw d z) hsub (measure_ne_top _ _)]
    · rw [← hB, ← sum_killedSrwProb_eq_prob_lt_boxExitTime]
      simp [hB, killedSrwProb_eq_zero_of_notMem_left _ hz, h1p_nonneg]
  have hepoch (q : ℕ) : ∀ x : Fin d → ℤ,
      (srwLaw d x).real {ω | ((q * K : ℕ) : ℕ∞) < boxExitTime D ω} ≤ (1 - p) ^ q := by
    induction q with
    | zero => intro x; rw [pow_zero]; exact srwLaw_real_le_one d x _
    | succ q ih =>
      intro x
      calc (srwLaw d x).real {ω | (((q + 1) * K : ℕ) : ℕ∞) < boxExitTime D ω}
          = ∑ z ∈ B, killedSrwProb d (B : Set (Fin d → ℤ)) (q * K) x z *
              ∑ y ∈ B, killedSrwProb d (B : Set (Fin d → ℤ)) K z y := by
              rw [Nat.succ_mul, ← hB, ← sum_killedSrwProb_eq_prob_lt_boxExitTime]
              simp_rw [killedSrwProb_add_eq_sum, Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ z ∈ B, killedSrwProb d (B : Set (Fin d → ℤ)) (q * K) x z * (1 - p) :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                (by rw [sum_killedSrwProb_eq_prob_lt_boxExitTime, hB]; exact hstep_escape z)
                (killedSrwProb_nonneg _ _ _ _ _)
        _ ≤ (1 - p) ^ (q + 1) := by
              rw [← Finset.sum_mul, sum_killedSrwProb_eq_prob_lt_boxExitTime, hB, pow_succ]
              exact mul_le_mul_of_nonneg_right (ih x) h1p_nonneg
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  refine ⟨Real.exp p, Real.exp_pos p, p / (K : ℝ), div_pos hp_pos hK_real_pos, fun x n ↦ ?_⟩
  let q : ℕ := n / K
  have hsub_n : {ω : ℕ → (Fin d → ℤ) | (n : ℕ∞) < boxExitTime D ω} ⊆
      {ω | ((q * K : ℕ) : ℕ∞) < boxExitTime D ω} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, lt_boxExitTime_iff] at hω ⊢
    exact fun k hk ↦ hω k (hk.trans (Nat.div_mul_le_self n K))
  have hq_ge : (n : ℝ) / (K : ℝ) - 1 ≤ q := by
    rw [sub_le_iff_le_add, div_le_iff₀ hK_real_pos]
    have hnat : n < (q + 1) * K := by
      have := Nat.lt_div_mul_add (a := n) (b := K) hK_pos
      dsimp only [q]; rw [Nat.add_mul, one_mul]; omega
    exact_mod_cast hnat.le
  have hexp_arg : -p * (q : ℝ) ≤ p + -(p / (K : ℝ)) * (n : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hq_ge hp_pos.le,
      show p * ((n : ℝ) / (K : ℝ) - 1) = (p / (K : ℝ)) * (n : ℝ) - p by ring]
  calc (srwLaw d x).real {ω | (n : ℕ∞) < boxExitTime D ω}
      ≤ (1 - p) ^ q := (measureReal_mono hsub_n (measure_ne_top _ _)).trans (hepoch q x)
    _ ≤ (Real.exp (-p)) ^ q :=
        pow_le_pow_left₀ h1p_nonneg (by linarith [Real.add_one_le_exp (-p)]) q
    _ = Real.exp (-p * (q : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp p * Real.exp (-(p / (K : ℝ)) * (n : ℝ)) :=
        (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_add _ _)

/-- For $d \ge 1$ (`[NeZero d]`) and finite $D \subseteq \mathbb{Z}^d$, `boxExitTime D` is almost
surely finite under `srwLaw d x`. -/
theorem ae_boxExitTime_lt_top_of_finite (d : ℕ) [NeZero d] {D : Set (Fin d → ℤ)}
    (hD : D.Finite) (x : Fin d → ℤ) : ∀ᵐ ω ∂(srwLaw d x), boxExitTime D ω < ⊤ := by
  obtain ⟨C, _, c, hc_pos, htail⟩ := exists_geom_bound_lt_boxExitTime d hD
  have hle_n (n : ℕ) : (srwLaw d x).real {ω | boxExitTime D ω = ⊤} ≤ C * (Real.exp (-c)) ^ n :=
    calc (srwLaw d x).real {ω | boxExitTime D ω = ⊤}
        ≤ (srwLaw d x).real {ω | (n : ℕ∞) < boxExitTime D ω} :=
          measureReal_mono (fun ω (hω : boxExitTime D ω = ⊤) ↦
            show (n : ℕ∞) < boxExitTime D ω from hω ▸ ENat.natCast_lt_top n) (measure_ne_top _ _)
      _ ≤ C * Real.exp (-c * (n : ℝ)) := htail x n
      _ = C * (Real.exp (-c)) ^ n := by rw [← Real.exp_nat_mul]; ring_nf
  have htend : Tendsto (fun n : ℕ ↦ C * (Real.exp (-c)) ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).const_mul C
  have hreal_zero : (srwLaw d x).real {ω | boxExitTime D ω = ⊤} = 0 :=
    le_antisymm (ge_of_tendsto' htend hle_n) measureReal_nonneg
  rw [ae_iff]
  simpa [lt_top_iff_ne_top] using
    (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hreal_zero

/-- For $d \ge 1$ (`[NeZero d]`) and finite $D \subseteq \mathbb{Z}^d$,
`n ↦ killedSrwProb d D n x y` is summable. -/
theorem summable_killedSrwProb_of_finite (d : ℕ) [NeZero d] {D : Set (Fin d → ℤ)}
    (hD : D.Finite) (x y : Fin d → ℤ) : Summable (fun n : ℕ ↦ killedSrwProb d D n x y) := by
  obtain ⟨C, _, c, hc_pos, htail⟩ := exists_geom_bound_lt_boxExitTime d hD
  have hgeom : Summable (fun n : ℕ ↦ C * (Real.exp (-c)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C
  refine Summable.of_nonneg_of_le (fun n ↦ killedSrwProb_nonneg d D n x y) (fun n ↦ ?_) hgeom
  calc killedSrwProb d D n x y
      ≤ C * Real.exp (-c * (n : ℝ)) :=
        (killedSrwProb_le_prob_lt_boxExitTime d D n x y).trans (htail x n)
    _ = C * (Real.exp (-c)) ^ n := by rw [← Real.exp_nat_mul]; ring_nf

/-- **Counterexample to `\label{eq:tfwp1}`**: for $d = 1$, $x_0 = 0$, $R = 1$, $n = 1$, and
$p = (2 d)^{-3 R} = 1 / 8$, the walk starting at $0$ stays inside $B(0, 1) = \{-1, 0, 1\}$ after
$1$ step with probability $\mathbb{P}^0(\tau_{B(0, 1)} > 1) = 1 > 7 / 8 =
(1 - p)^{\lfloor R / n \rfloor}$. -/
theorem not_forall_exit_prob_le_one_sub_pow_floor_div :
    ¬ ∀ (d : ℕ) [NeZero d] (x₀ : Fin d → ℤ) (R : ℝ), 1 ≤ R → ∀ (n : ℕ), 1 ≤ n →
      let p : ℝ := (2 * (d : ℝ)) ^ (-3 * R)
      (srwLaw d x₀).real {ω | (n : ℕ∞) < boxExitTime (latticeBall x₀ R : Set (Fin d → ℤ)) ω} ≤
        (1 - p) ^ ⌊R / (n : ℝ)⌋₊ := by
  intro hall
  have h1 := hall 1 (0 : Fin 1 → ℤ) 1 le_rfl 1 le_rfl
  dsimp only at h1
  let B : Finset (Fin 1 → ℤ) := latticeBall (0 : Fin 1 → ℤ) 1
  have hstay : (srwLaw 1 (0 : Fin 1 → ℤ)).real
      {ω | ((1 : ℕ) : ℕ∞) < boxExitTime (B : Set (Fin 1 → ℤ)) ω} = 1 := by
    rw [← sum_killedSrwProb_eq_prob_lt_boxExitTime]
    have h0B : (0 : Fin 1 → ℤ) ∈ B := self_mem_latticeBall 0 zero_le_one
    have h1_mem (b : Bool) : latticeSignedBasis 1 (0, b) ∈ B := by
      rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_one]
      cases b <;> simp
    have hsub : ({(0 : Fin 1 → ℤ), latticeSignedBasis 1 (0, true),
        latticeSignedBasis 1 (0, false)} : Finset (Fin 1 → ℤ)) ⊆ B := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact h0B
      · exact h1_mem true
      · exact h1_mem false
    have hne_pt : latticeSignedBasis 1 (0, true) ≠ latticeSignedBasis 1 (0, false) := by
      intro h; have := congr_fun h 0; simp at this
    have hp_true : killedSrwProb 1 (B : Set (Fin 1 → ℤ)) 1 0 (latticeSignedBasis 1 (0, true)) =
        1 / 2 := by
      classical
      rw [killedSrwProb_one, ite_eq_left ⟨h0B, h1_mem true⟩, srwProb_one,
        ite_eq_left ⟨(0, true), by simp⟩]
      norm_num
    have hp_false : killedSrwProb 1 (B : Set (Fin 1 → ℤ)) 1 0 (latticeSignedBasis 1 (0, false)) =
        1 / 2 := by
      classical
      rw [killedSrwProb_one, ite_eq_left ⟨h0B, h1_mem false⟩, srwProb_one,
        ite_eq_left ⟨(0, false), by simp⟩]
      norm_num
    have hge1 : (1 : ℝ) ≤ ∑ y ∈ B, killedSrwProb 1 (B : Set (Fin 1 → ℤ)) 1 0 y := by
      have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun z _ _ ↦ killedSrwProb_nonneg 1 (B : Set (Fin 1 → ℤ)) 1 0 z
      rw [Finset.sum_insert (by
            intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            exact h.elim (fun h ↦ by have := congr_fun h 0; simp at this)
              (fun h ↦ by have := congr_fun h 0; simp at this)),
        Finset.sum_insert (by simpa using hne_pt),
        Finset.sum_singleton, hp_true, hp_false] at hsum_sub
      linarith [killedSrwProb_nonneg 1 (B : Set (Fin 1 → ℤ)) 1 0 0]
    have hle1 : ∑ y ∈ B, killedSrwProb 1 (B : Set (Fin 1 → ℤ)) 1 0 y ≤ 1 := by
      rw [sum_killedSrwProb_eq_prob_lt_boxExitTime]; exact srwLaw_real_le_one 1 0 _
    linarith
  have hp_val : (2 * ((1 : ℕ) : ℝ)) ^ (-3 * (1 : ℝ)) = 1 / 8 := by norm_num
  have hfl : ⌊(1 : ℝ) / ((1 : ℕ) : ℝ)⌋₊ = 1 := by norm_num
  rw [hstay, hp_val, hfl, pow_one] at h1
  norm_num at h1

end Papers.arxiv_2201_11947
end
end

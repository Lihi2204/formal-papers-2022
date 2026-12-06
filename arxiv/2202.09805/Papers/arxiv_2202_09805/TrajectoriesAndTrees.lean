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

public import Papers.arxiv_2202_09805.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finsupp.Basic

/-!
# Mahler Trajectories, Trees, and Cycles

Formalization of maximal Mahler trajectories $\mathbb{Z}/\mathcal{P}$, the trajectory
decomposition of Laurent polynomials, Mahler trees $\mathcal{T}_M$, Mahler cycles
$\mathcal{C}(\tau)$, and cycle lengths $e(\tau)$ over a field `K` under standard Lean axioms.

## Main declarations

* `Trajectory`: maximal trajectories in $\mathbb{Z}/\mathcal{P}$, consisting of `{0}` and
  multiplicative rays `{i * p ^ n | n ∈ ℕ}` with `¬ (p : ℤ) ∣ i`.
* `trajectoryOf`: the surjective partition map `ℤ → Trajectory p` for `2 ≤ p`.
* `trajectoryProj`: the `K`-linear projection `LaurentPolynomial K →ₗ[K] LaurentPolynomial K`
  onto the $\theta$-subspace `trajectorySubspace p θ`.
* `laurentMahlerDelta_eq_iff_trajectoryProj`: `fL = Δ_L(gL)` if and only if
  `trajectoryProj p hp θ fL = Δ_L(trajectoryProj p hp θ gL)` for every `θ : Trajectory p`.
* `MahlerTree`, `mahlerTreeOf`: the quotient `Kˣ / ~` by the Mahler equivalence relation
  `α ^ (p ^ r) = γ ^ (p ^ s)` and the canonical projection `τ : Kˣ → MahlerTree K p hp`.
* `IsTorsionTree`: predicate characterizing torsion Mahler trees (`τ ⊂ Kˣ_t`).
* `mahlerCycle`, `cycleLength`: the Mahler cycle `𝒞(τ)` of roots of unity in `τ` of order
  coprime to `p`, and its cardinality `e(τ)`.
* `cyclePow`: the action of `ZMod (cycleLength τ)` on `mahlerCycle τ` in the torsion case.

## Source correspondence

* Section 2.1 (`sec:trajectories-trees-cycles`, `arXiv:2202.09805v1`):
  `defn:trajectory-projection`, `eq:trajectory-subspace`, `lem:trajectory-projection`,
  `defn:trees`, `defn:cycles`, `eg:trees`, and `rem:cycle-facts`.
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc LaurentPolynomial

section Trajectories

/-- A maximal trajectory in $\mathbb{Z}/\mathcal{P}$ for the multiplicative action of
$\mathcal{P} = \{p^n \mid n \in \mathbb{N}\}$ on $\mathbb{Z}$: either `{0}` or a ray
`{i * p ^ n | n : ℕ}` where `¬ (p : ℤ) ∣ i`. -/
inductive Trajectory (p : ℕ) : Type
  | zero : Trajectory p
  | orbit (i : ℤ) (hi : ¬ (p : ℤ) ∣ i) : Trajectory p
  deriving DecidableEq

/-- Membership of an integer `j` in a maximal trajectory `θ : Trajectory p`. -/
@[expose] def memTrajectory {p : ℕ} (j : ℤ) : Trajectory p → Prop
  | .zero => j = 0
  | .orbit i _ => ∃ n : ℕ, j = i * (p : ℤ) ^ n

@[simp]
lemma memTrajectory_zero (p : ℕ) (j : ℤ) :
    memTrajectory j (Trajectory.zero (p := p)) ↔ j = 0 :=
  Iff.rfl

@[simp]
lemma memTrajectory_orbit (p : ℕ) (j i : ℤ) (hi : ¬ (p : ℤ) ∣ i) :
    memTrajectory j (Trajectory.orbit i hi) ↔ ∃ n : ℕ, j = i * (p : ℤ) ^ n :=
  Iff.rfl

/-- Decidability of membership in a maximal trajectory. -/
scoped instance decidablePredMemTrajectory (p : ℕ) (θ : Trajectory p) :
    DecidablePred (fun j : ℤ ↦ memTrajectory j θ) := by
  intro j
  cases θ with
  | zero => exact inferInstanceAs (Decidable (j = 0))
  | orbit i hi =>
    by_cases hp : 2 ≤ p
    · refine decidable_of_iff
        (((Finset.range (j.natAbs + 1)).filter (fun n ↦ j = i * (p : ℤ) ^ n)).Nonempty) ?_
      simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨n, _, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        refine ⟨n, ?_, rfl⟩
        have hi0 : i ≠ 0 := fun h0 ↦ hi (h0 ▸ dvd_zero _)
        have hi1 : 1 ≤ i.natAbs := Int.natAbs_pos.mpr hi0
        have hpn : n + 1 ≤ p ^ n := by
          induction n with
          | zero => simp
          | succ k ih =>
            calc k + 1 + 1 ≤ p ^ k + 1 := Nat.add_le_add_right ih 1
              _ ≤ p ^ k + p ^ k := Nat.add_le_add_left (Nat.one_le_pow k p (by omega)) _
              _ = p ^ k * 2 := by ring
              _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
              _ = p ^ (k + 1) := (pow_succ p k).symm
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hlt : n < i.natAbs * p ^ n := by
          calc n < n + 1 := Nat.lt_succ_self n
            _ ≤ p ^ n := hpn
            _ = 1 * p ^ n := (one_mul _).symm
            _ ≤ i.natAbs * p ^ n := Nat.mul_le_mul_right _ hi1
        omega
    · refine decidable_of_iff
        (((Finset.range 2).filter (fun n ↦ j = i * (p : ℤ) ^ n)).Nonempty) ?_
      simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨n, _, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        interval_cases p
        · cases n with
          | zero => exact ⟨0, by omega, by simp⟩
          | succ k => exact ⟨1, by omega, by simp⟩
        · exact ⟨0, by omega, by simp⟩

/-- Every nonzero integer `j` can be written as `i * (p : ℤ) ^ n` with `¬ (p : ℤ) ∣ i` when
`2 ≤ p`. -/
lemma exists_not_dvd_mul_prime_pow {p : ℕ} (hp : 2 ≤ p) {j : ℤ} (hj : j ≠ 0) :
    ∃ i : ℤ, ¬ (p : ℤ) ∣ i ∧ ∃ n : ℕ, j = i * (p : ℤ) ^ n := by
  induction hlen : j.natAbs using Nat.strongRecOn generalizing j with
  | ind m ih =>
    by_cases hdiv : (p : ℤ) ∣ j
    · obtain ⟨k, rfl⟩ := hdiv
      have hk0 : k ≠ 0 := right_ne_zero_of_mul hj
      have hk_lt : k.natAbs < m := by
        rw [← hlen, Int.natAbs_mul, Int.natAbs_natCast]
        have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
        nlinarith
      obtain ⟨i, hi, n, rfl⟩ := ih k.natAbs hk_lt hk0 rfl
      refine ⟨i, hi, n + 1, ?_⟩
      rw [pow_succ']
      ring
    · exact ⟨j, hdiv, 0, by simp⟩

/-- Uniqueness of the representation `j = i * (p : ℤ) ^ n` with `¬ (p : ℤ) ∣ i` when `2 ≤ p`. -/
lemma eq_and_eq_of_not_dvd_mul_pow_eq {p : ℕ} (hp : 2 ≤ p) {i₁ i₂ : ℤ}
    (hi₁ : ¬ (p : ℤ) ∣ i₁) (hi₂ : ¬ (p : ℤ) ∣ i₂) {n₁ n₂ : ℕ}
    (heq : i₁ * (p : ℤ) ^ n₁ = i₂ * (p : ℤ) ^ n₂) :
    i₁ = i₂ ∧ n₁ = n₂ := by
  have hpz : (p : ℤ) ≠ 0 := by omega
  suffices hle : ∀ {a b : ℤ} {u v : ℕ},
      ¬ (p : ℤ) ∣ a → u ≤ v → a * (p : ℤ) ^ u = b * (p : ℤ) ^ v → a = b ∧ u = v by
    rcases le_total n₁ n₂ with h12 | h21
    · exact hle hi₁ h12 heq
    · obtain ⟨hba, hvu⟩ := hle hi₂ h21 heq.symm
      exact ⟨hba.symm, hvu.symm⟩
  intro a b u v ha huv h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  rw [add_comm u d, pow_add, ← mul_assoc] at h
  have hab : a = b * (p : ℤ) ^ d := mul_right_cancel₀ (pow_ne_zero u hpz) h
  cases d with
  | zero =>
    simp only [pow_zero, mul_one] at hab
    exact ⟨hab, rfl⟩
  | succ d' =>
    exfalso
    apply ha
    rw [hab, pow_succ]
    exact ⟨b * (p : ℤ) ^ d', by ring⟩

/-- The canonical maximal trajectory `θ(j) ∈ ℤ / 𝒫` containing `j : ℤ` when `2 ≤ p`. -/
noncomputable def trajectoryOf (p : ℕ) (hp : 2 ≤ p) (j : ℤ) : Trajectory p :=
  if hj : j = 0 then .zero
  else
    let h := exists_not_dvd_mul_prime_pow hp hj
    .orbit (Classical.choose h) (Classical.choose_spec h).1

@[simp]
lemma trajectoryOf_zero (p : ℕ) (hp : 2 ≤ p) : trajectoryOf p hp 0 = .zero := by
  simp [trajectoryOf]

@[simp]
lemma mem_trajectoryOf_self (p : ℕ) (hp : 2 ≤ p) (j : ℤ) :
    memTrajectory j (trajectoryOf p hp j) := by
  unfold trajectoryOf
  split_ifs with hj
  · exact hj
  · exact (Classical.choose_spec (exists_not_dvd_mul_prime_pow hp hj)).2

/-- Any two maximal trajectories sharing an element are equal when `2 ≤ p`. -/
lemma eq_of_memTrajectory_both {p : ℕ} (hp : 2 ≤ p) {j : ℤ} {θ₁ θ₂ : Trajectory p}
    (h₁ : memTrajectory j θ₁) (h₂ : memTrajectory j θ₂) :
    θ₁ = θ₂ := by
  have hpz : (p : ℤ) ≠ 0 := by omega
  cases θ₁ with
  | zero =>
    cases θ₂ with
    | zero => rfl
    | orbit i₂ hi₂ =>
      rcases h₂ with ⟨n₂, hn₂⟩
      rw [h₁] at hn₂
      rcases mul_eq_zero.mp hn₂.symm with hi0 | hp0
      · exact absurd (hi0 ▸ dvd_zero _) hi₂
      · exact absurd hp0 (pow_ne_zero n₂ hpz)
  | orbit i₁ hi₁ =>
    cases θ₂ with
    | zero =>
      rcases h₁ with ⟨n₁, hn₁⟩
      rw [h₂] at hn₁
      rcases mul_eq_zero.mp hn₁.symm with hi0 | hp0
      · exact absurd (hi0 ▸ dvd_zero _) hi₁
      · exact absurd hp0 (pow_ne_zero n₁ hpz)
    | orbit i₂ hi₂ =>
      rcases h₁ with ⟨n₁, rfl⟩
      rcases h₂ with ⟨n₂, hn₂⟩
      obtain ⟨rfl, _⟩ := eq_and_eq_of_not_dvd_mul_pow_eq hp hi₁ hi₂ hn₂
      rfl

/-- If `j` belongs to `θ`, then `θ = trajectoryOf p hp j`. -/
lemma eq_trajectoryOf_of_mem {p : ℕ} (hp : 2 ≤ p) {j : ℤ} {θ : Trajectory p}
    (h : memTrajectory j θ) :
    θ = trajectoryOf p hp j :=
  eq_of_memTrajectory_both hp h (mem_trajectoryOf_self p hp j)

/-- Distinct maximal trajectories in `Trajectory p` have disjoint integer supports when `2 ≤ p`. -/
lemma trajectory_disjoint {p : ℕ} (hp : 2 ≤ p) {θ₁ θ₂ : Trajectory p} (hne : θ₁ ≠ θ₂) :
    Disjoint {j : ℤ | memTrajectory j θ₁} {j : ℤ | memTrajectory j θ₂} := by
  rw [Set.disjoint_left]
  intro j h₁ h₂
  exact hne (eq_of_memTrajectory_both hp h₁ h₂)

/-- The partition map `trajectoryOf p hp : ℤ → Trajectory p` is surjective for `2 ≤ p`. -/
lemma trajectoryOf_surjective (p : ℕ) (hp : 2 ≤ p) :
    Function.Surjective (trajectoryOf p hp) := by
  intro θ
  cases θ with
  | zero => exact ⟨0, trajectoryOf_zero p hp⟩
  | orbit i hi =>
    refine ⟨i, (eq_trajectoryOf_of_mem hp ?_).symm⟩
    exact ⟨0, by simp⟩

/-- Multiplying `j` by `p ^ n` preserves membership in any maximal trajectory `θ` when `2 ≤ p`. -/
lemma mul_prime_pow_mem_iff {p : ℕ} (hp : 2 ≤ p) (θ : Trajectory p) (j : ℤ) (n : ℕ) :
    memTrajectory (j * (p : ℤ) ^ n) θ ↔ memTrajectory j θ := by
  have hpz : (p : ℤ) ≠ 0 := by omega
  cases θ with
  | zero =>
    simp [mul_eq_zero, pow_ne_zero n hpz]
  | orbit i hi =>
    simp only [memTrajectory_orbit]
    constructor
    · rintro ⟨m, hm⟩
      rcases lt_or_ge m n with hmn | hnm
      · exfalso
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
        have hexp : m.succ + d = (d + 1) + m := by omega
        rw [hexp, pow_add, ← mul_assoc] at hm
        have hi_eq : j * (p : ℤ) ^ (d + 1) = i :=
          mul_right_cancel₀ (pow_ne_zero m hpz) hm
        apply hi
        rw [← hi_eq, pow_succ]
        exact ⟨j * (p : ℤ) ^ d, by ring⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        refine ⟨k, ?_⟩
        rw [add_comm, pow_add, ← mul_assoc] at hm
        exact mul_right_cancel₀ (pow_ne_zero n hpz) hm
    · rintro ⟨m, rfl⟩
      exact ⟨m + n, by rw [pow_add, mul_assoc]⟩

section TrajectoryProjection

variable {K : Type*} [Field K]

/-- The `θ`-subspace `K[x, x⁻¹]_θ` of Laurent polynomials supported inside the maximal
trajectory `θ : Trajectory p`. -/
@[expose]
def trajectorySubspace (p : ℕ) (θ : Trajectory p) :
    Submodule K (LaurentPolynomial K) where
  carrier := {f : LaurentPolynomial K | ∀ j : ℤ, ¬ memTrajectory j θ → f.coeff j = 0}
  add_mem' hf hg j hj := by simp [hf j hj, hg j hj]
  zero_mem' j _ := by simp
  smul_mem' c {f} hf j hj := by simp [hf j hj]

/-- The `K`-linear trajectory projection `f_L ↦ (f_L)_θ` onto the `θ`-subspace
`K[x, x⁻¹]_θ` when `2 ≤ p`. -/
def trajectoryProj (p : ℕ) (_hp : 2 ≤ p) (θ : Trajectory p) :
    LaurentPolynomial K →ₗ[K] LaurentPolynomial K where
  toFun f := AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun j ↦ memTrajectory j θ))
  map_add' f g := by
    ext j
    change (Finsupp.filter (fun i : ℤ ↦ memTrajectory i θ) (f + g).coeff) j =
      (Finsupp.filter (fun i : ℤ ↦ memTrajectory i θ) f.coeff) j +
      (Finsupp.filter (fun i : ℤ ↦ memTrajectory i θ) g.coeff) j
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.filter_apply]
    split_ifs <;> simp
  map_smul' c f := by
    ext j
    change (Finsupp.filter (fun i : ℤ ↦ memTrajectory i θ) (c • f).coeff) j =
      c * (Finsupp.filter (fun i : ℤ ↦ memTrajectory i θ) f.coeff) j
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.filter_apply]
    split_ifs <;> simp

@[simp]
lemma trajectoryProj_coeff (p : ℕ) (hp : 2 ≤ p) (θ : Trajectory p)
    (f : LaurentPolynomial K) (j : ℤ) :
    (trajectoryProj p hp θ f).coeff j = if memTrajectory j θ then f.coeff j else 0 :=
  Finsupp.filter_apply (fun i : ℤ ↦ memTrajectory i θ) f.coeff j

/-- The image of `trajectoryProj p hp θ` lies in `trajectorySubspace p θ`. -/
lemma trajectoryProj_mem_trajectorySubspace (p : ℕ) (hp : 2 ≤ p) (θ : Trajectory p)
    (f : LaurentPolynomial K) :
    trajectoryProj p hp θ f ∈ trajectorySubspace p θ := by
  intro j hj
  rw [trajectoryProj_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]

/-- A Laurent polynomial lies in `trajectorySubspace p θ` iff it is fixed by `trajectoryProj`. -/
lemma mem_trajectorySubspace_iff_trajectoryProj_eq (p : ℕ) (hp : 2 ≤ p) (θ : Trajectory p)
    (f : LaurentPolynomial K) :
    f ∈ trajectorySubspace p θ ↔ trajectoryProj p hp θ f = f := by
  constructor
  · intro hf
    ext j
    rw [trajectoryProj_coeff]
    by_cases hj : memTrajectory j θ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), hf j hj]
  · intro h
    rw [← h]
    exact trajectoryProj_mem_trajectorySubspace p hp θ f

/-- `trajectoryProj p hp θ` commutes with `laurentMahlerOp p` when `2 ≤ p`. -/
lemma trajectoryProj_laurentMahlerOp (p : ℕ) (hp : 2 ≤ p) (θ : Trajectory p)
    (f : LaurentPolynomial K) :
    trajectoryProj p hp θ (laurentMahlerOp p f) =
      laurentMahlerOp p (trajectoryProj p hp θ f) := by
  have hp1 : 1 ≤ p := by omega
  have hpz : (p : ℤ) ≠ 0 := by omega
  ext m
  rw [trajectoryProj_coeff, laurentMahlerOp_coeff p hp1, laurentMahlerOp_coeff p hp1]
  by_cases hdiv : (p : ℤ) ∣ m
  · obtain ⟨k, rfl⟩ := hdiv
    have hdvd : (p : ℤ) ∣ (p : ℤ) * k := dvd_mul_right (p : ℤ) k
    have hdiv_eq : ((p : ℤ) * k) / (p : ℤ) = k := by
      rw [mul_comm, Int.mul_ediv_cancel _ hpz]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), hdiv_eq, trajectoryProj_coeff]
    have hmem : memTrajectory ((p : ℤ) * k) θ ↔ memTrajectory k θ := by
      rw [mul_comm]
      simpa using mul_prime_pow_mem_iff hp θ k 1
    by_cases hk : memTrajectory k θ
    · have hpk : memTrajectory ((p : ℤ) * k) θ := hmem.mpr hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpk h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    · have hpk : ¬ memTrajectory ((p : ℤ) * k) θ := fun h ↦ hk (hmem.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv), ite_self]

/-- `trajectoryProj p hp θ` commutes with `laurentMahlerDelta p` when `2 ≤ p`. -/
lemma trajectoryProj_laurentMahlerDelta (p : ℕ) (hp : 2 ≤ p) (θ : Trajectory p)
    (f : LaurentPolynomial K) :
    trajectoryProj p hp θ (laurentMahlerDelta p f) =
      laurentMahlerDelta p (trajectoryProj p hp θ f) := by
  rw [laurentMahlerDelta_apply, map_sub, trajectoryProj_laurentMahlerOp,
    laurentMahlerDelta_apply]

/-- Every Laurent polynomial has nonzero `trajectoryProj p hp θ f` for only finitely many `θ`. -/
lemma exists_finset_trajectoryProj_ne_zero (p : ℕ) (hp : 2 ≤ p) (f : LaurentPolynomial K) :
    ∃ S : Finset (Trajectory p), ∀ θ : Trajectory p, θ ∉ S → trajectoryProj p hp θ f = 0 := by
  classical
  refine ⟨f.coeff.support.image (trajectoryOf p hp), fun θ hθ ↦ ?_⟩
  ext j
  rw [trajectoryProj_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hj
  · have hθ_eq : θ = trajectoryOf p hp j := eq_trajectoryOf_of_mem hp hj
    have hj_not_supp : j ∉ f.coeff.support := by
      intro hj_supp
      apply hθ
      rw [hθ_eq]
      exact Finset.mem_image_of_mem _ hj_supp
    simpa [Finsupp.mem_support_iff] using hj_not_supp
  · rfl

/-- Summing `trajectoryProj p hp θ f` over any finite superset of its trajectory support recovers
`f`. -/
lemma sum_trajectoryProj_eq (p : ℕ) (hp : 2 ≤ p) (f : LaurentPolynomial K)
    {S : Finset (Trajectory p)}
    (hS : ∀ θ : Trajectory p, θ ∉ S → trajectoryProj p hp θ f = 0) :
    ∑ θ ∈ S, trajectoryProj p hp θ f = f := by
  classical
  ext j
  have hsum : (∑ θ ∈ S, trajectoryProj p hp θ f).coeff j =
      ∑ θ ∈ S, (trajectoryProj p hp θ f).coeff j := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha => simp [Finset.sum_insert ha]
  rw [hsum]
  simp only [trajectoryProj_coeff]
  set θ₀ := trajectoryOf p hp j
  have hiff : ∀ θ : Trajectory p, memTrajectory j θ ↔ θ = θ₀ := fun θ ↦
    ⟨eq_trajectoryOf_of_mem hp, fun h ↦ h ▸ mem_trajectoryOf_self p hp j⟩
  simp_rw [hiff]
  by_cases hθ₀ : θ₀ ∈ S
  · simp [hθ₀]
  · have hzero_proj : trajectoryProj p hp θ₀ f = 0 := hS θ₀ hθ₀
    have hcoeff_zero : f.coeff j = 0 := by
      have h := congrArg (fun q : LaurentPolynomial K ↦ q.coeff j) hzero_proj
      rw [trajectoryProj_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left_iff.mpr (fun hn ↦ absurd (mem_trajectoryOf_self p hp j) hn)] at h
      exact h
    simp [hcoeff_zero]

/-- Trajectory-wise characterization of `fL = Δ_L(gL)` for Laurent polynomials (`2 ≤ p`). -/
theorem laurentMahlerDelta_eq_iff_trajectoryProj (p : ℕ) (hp : 2 ≤ p)
    (fL gL : LaurentPolynomial K) :
    fL = laurentMahlerDelta p gL ↔
      ∀ θ : Trajectory p,
        trajectoryProj p hp θ fL = laurentMahlerDelta p (trajectoryProj p hp θ gL) := by
  constructor
  · rintro rfl θ
    exact trajectoryProj_laurentMahlerDelta p hp θ gL
  · intro h
    obtain ⟨Sf, hSf⟩ := exists_finset_trajectoryProj_ne_zero p hp fL
    obtain ⟨Sg, hSg⟩ := exists_finset_trajectoryProj_ne_zero p hp gL
    let S := Sf ∪ Sg
    have hSf' : ∀ θ : Trajectory p, θ ∉ S → trajectoryProj p hp θ fL = 0 :=
      fun θ hθ ↦ hSf θ (fun hf ↦ hθ (Finset.mem_union_left _ hf))
    have hSg' : ∀ θ : Trajectory p, θ ∉ S → trajectoryProj p hp θ gL = 0 :=
      fun θ hθ ↦ hSg θ (fun hg ↦ hθ (Finset.mem_union_right _ hg))
    calc fL = ∑ θ ∈ S, trajectoryProj p hp θ fL := (sum_trajectoryProj_eq p hp fL hSf').symm
      _ = ∑ θ ∈ S, laurentMahlerDelta p (trajectoryProj p hp θ gL) :=
        Finset.sum_congr rfl (fun θ _ ↦ h θ)
      _ = laurentMahlerDelta p (∑ θ ∈ S, trajectoryProj p hp θ gL) := (map_sum _ _ _).symm
      _ = laurentMahlerDelta p gL := by rw [sum_trajectoryProj_eq p hp gL hSg']

end TrajectoryProjection

end Trajectories

section TreesAndCycles

/-- The Mahler equivalence relation `α ~ γ` on `Kˣ`: there exist `r, s : ℕ` such that
`α ^ (p ^ r) = γ ^ (p ^ s)`. -/
@[expose]
def mahlerRel {K : Type*} [Field K] (p : ℕ) (α γ : Kˣ) : Prop :=
  ∃ r s : ℕ, α ^ (p ^ r) = γ ^ (p ^ s)

/-- `mahlerRel p` is an equivalence relation on `Kˣ`. -/
lemma mahlerRel_equivalence {K : Type*} [Field K] (p : ℕ) :
    Equivalence (mahlerRel (K := K) p) where
  refl _ := ⟨0, 0, rfl⟩
  symm := fun ⟨r, s, h⟩ ↦ ⟨s, r, h.symm⟩
  trans := by
    rintro α β γ ⟨r₁, s₁, h₁⟩ ⟨r₂, s₂, h₂⟩
    refine ⟨r₁ + r₂, s₂ + s₁, ?_⟩
    calc α ^ (p ^ (r₁ + r₂)) = (α ^ (p ^ r₁)) ^ (p ^ r₂) := by rw [pow_add, pow_mul]
      _ = (β ^ (p ^ s₁)) ^ (p ^ r₂) := by rw [h₁]
      _ = β ^ (p ^ (s₁ + r₂)) := by rw [← pow_mul, ← pow_add]
      _ = β ^ (p ^ (r₂ + s₁)) := by rw [add_comm]
      _ = (β ^ (p ^ r₂)) ^ (p ^ s₁) := by rw [pow_add, pow_mul]
      _ = (γ ^ (p ^ s₂)) ^ (p ^ s₁) := by rw [h₂]
      _ = γ ^ (p ^ (s₂ + s₁)) := by rw [← pow_mul, ← pow_add]

/-- The setoid on `Kˣ` defined by `mahlerRel p` for `1 ≤ p`. -/
@[expose] def mahlerSetoid (K : Type*) [Field K] (p : ℕ) (_hp : 1 ≤ p) : Setoid Kˣ where
  r := mahlerRel p
  iseqv := mahlerRel_equivalence p

/-- The set `𝒯_M` of Mahler trees: equivalence classes of `Kˣ` under `mahlerRel p`. -/
@[expose] def MahlerTree (K : Type*) [Field K] (p : ℕ) (hp : 1 ≤ p) : Type _ :=
  Quotient (mahlerSetoid K p hp)

variable {K : Type*} [Field K]

/-- The canonical projection `τ : Kˣ → MahlerTree K p hp` sending `α` to its Mahler tree. -/
@[expose] def mahlerTreeOf (p : ℕ) (hp : 1 ≤ p) (α : Kˣ) : MahlerTree K p hp :=
  Quotient.mk (mahlerSetoid K p hp) α

@[simp]
lemma mahlerTreeOf_eq_iff (p : ℕ) (hp : 1 ≤ p) (α γ : Kˣ) :
    mahlerTreeOf p hp α = mahlerTreeOf p hp γ ↔ mahlerRel p α γ :=
  Quotient.eq'

@[simp]
lemma mahlerTreeOf_pow_prime_pow (p : ℕ) (hp : 1 ≤ p) (α : Kˣ) (n : ℕ) :
    mahlerTreeOf p hp (α ^ (p ^ n)) = mahlerTreeOf p hp α :=
  (mahlerTreeOf_eq_iff p hp _ _).mpr ⟨0, n, by simp⟩

@[simp]
lemma mahlerTreeOf_pow_prime (p : ℕ) (hp : 1 ≤ p) (α : Kˣ) :
    mahlerTreeOf p hp (α ^ p) = mahlerTreeOf p hp α :=
  (mahlerTreeOf_eq_iff p hp _ _).mpr ⟨0, 1, by simp⟩

/-- `mahlerTreeOf p hp : Kˣ → MahlerTree K p hp` is surjective. -/
lemma mahlerTreeOf_surjective (p : ℕ) (hp : 1 ≤ p) :
    Function.Surjective (mahlerTreeOf (K := K) p hp) :=
  Quotient.mk_surjective

/-- Raising to `p ^ n` (`1 ≤ p`) preserves finite multiplicative order. -/
lemma isOfFinOrder_pow_prime_pow_iff {p : ℕ} (hp : 1 ≤ p) (α : Kˣ) (n : ℕ) :
    IsOfFinOrder (α ^ (p ^ n)) ↔ IsOfFinOrder α := by
  have hpn : 0 < p ^ n := pow_pos (by omega) n
  rw [isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨m, hm, hpow⟩
    refine ⟨p ^ n * m, Nat.mul_pos hpn hm, ?_⟩
    rw [pow_mul]
    exact hpow
  · rintro ⟨m, hm, hpow⟩
    refine ⟨m, hm, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]

/-- Elements in the same Mahler tree have the same torsion status when `1 ≤ p`. -/
lemma isOfFinOrder_iff_of_mahlerRel {p : ℕ} (hp : 1 ≤ p) {α γ : Kˣ} (h : mahlerRel p α γ) :
    IsOfFinOrder α ↔ IsOfFinOrder γ := by
  rcases h with ⟨r, s, hrs⟩
  rw [← isOfFinOrder_pow_prime_pow_iff hp α r, ← isOfFinOrder_pow_prime_pow_iff hp γ s, hrs]

/-- A Mahler tree `τ` is a *torsion tree* if every element `α ∈ τ` has finite multiplicative
order (`τ ⊂ Kˣ_t`). -/
@[expose]
def IsTorsionTree {p : ℕ} {hp : 1 ≤ p} (τ : MahlerTree K p hp) : Prop :=
  ∀ α : Kˣ, mahlerTreeOf p hp α = τ → IsOfFinOrder α

@[simp]
lemma isTorsionTree_mahlerTreeOf_iff {p : ℕ} (hp : 1 ≤ p) (α : Kˣ) :
    IsTorsionTree (mahlerTreeOf p hp α) ↔ IsOfFinOrder α := by
  constructor
  · intro h
    exact h α rfl
  · intro hα γ hγ
    exact (isOfFinOrder_iff_of_mahlerRel hp ((mahlerTreeOf_eq_iff p hp γ α).mp hγ)).mpr hα

/-- A Mahler tree `τ` is torsion iff it contains at least one element of finite order. -/
lemma isTorsionTree_iff_exists {p : ℕ} {hp : 1 ≤ p} (τ : MahlerTree K p hp) :
    IsTorsionTree τ ↔ ∃ α : Kˣ, mahlerTreeOf p hp α = τ ∧ IsOfFinOrder α := by
  obtain ⟨α, rfl⟩ := mahlerTreeOf_surjective p hp τ
  rw [isTorsionTree_mahlerTreeOf_iff]
  constructor
  · intro hα
    exact ⟨α, rfl, hα⟩
  · rintro ⟨γ, hγ, hfin⟩
    exact (isOfFinOrder_iff_of_mahlerRel hp ((mahlerTreeOf_eq_iff p hp γ α).mp hγ)).mp hfin

/-- The Mahler cycle `𝒞(τ)` of a Mahler tree `τ`: the roots of unity in `τ` whose order is
coprime to `p`. -/
def mahlerCycle {p : ℕ} {hp : 1 ≤ p} (τ : MahlerTree K p hp) : Set Kˣ :=
  {γ : Kˣ | mahlerTreeOf p hp γ = τ ∧ ∃ r : ℕ, 1 ≤ r ∧ γ ^ r = 1 ∧ Nat.Coprime r p}

/-- The cycle length `e(τ) = |𝒞(τ)|` of a Mahler tree `τ`. -/
noncomputable def cycleLength {p : ℕ} {hp : 1 ≤ p} (τ : MahlerTree K p hp) : ℕ :=
  Set.ncard (mahlerCycle τ)

/-- Characterization of membership in `mahlerCycle τ` via `IsOfFinOrder` and `orderOf`. -/
lemma mem_mahlerCycle_iff_orderOf {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp} {γ : Kˣ} :
    γ ∈ mahlerCycle τ ↔
      mahlerTreeOf p hp γ = τ ∧ IsOfFinOrder γ ∧ Nat.Coprime (orderOf γ) p := by
  simp only [mahlerCycle, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨r, hr1, hpow, hcop⟩
    have hfin : IsOfFinOrder γ := isOfFinOrder_iff_pow_eq_one.mpr ⟨r, by omega, hpow⟩
    exact ⟨hfin, Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hpow) hcop⟩
  · rintro ⟨hfin, hcop⟩
    exact ⟨orderOf γ, orderOf_pos_iff.mpr hfin, pow_orderOf_eq_one γ, hcop⟩

/-- For any torsion unit `α : Kˣ` and `2 ≤ p`, some power `α ^ (p ^ k)` has order coprime to
`p`. -/
lemma exists_pow_prime_pow_coprime_orderOf {p : ℕ} (hp : 2 ≤ p) {α : Kˣ}
    (hα : IsOfFinOrder α) :
    ∃ k : ℕ, Nat.Coprime (orderOf (α ^ (p ^ k))) p := by
  induction hn : orderOf α using Nat.strongRecOn generalizing α with
  | ind n ih =>
    have hn_pos : 1 ≤ n := hn ▸ orderOf_pos_iff.mpr hα
    set d := Nat.gcd n p
    by_cases hd1 : d = 1
    · refine ⟨0, ?_⟩
      simpa [d, hn] using hd1
    · have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left p (by omega)
      have hd2 : 2 ≤ d := by omega
      have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n p
      obtain ⟨m, hm_eq⟩ := hd_dvd_n
      have hm_pos : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hm_eq
          omega
        · omega
      have hm_lt : m < n := by nlinarith
      have hβ_ord : orderOf (α ^ p) = m := by
        rw [hα.orderOf_pow, hn]
        change n / d = m
        rw [hm_eq, Nat.mul_div_cancel_left m (by omega)]
      have hβ_fin : IsOfFinOrder (α ^ p) := by
        have h1 : α ^ p = α ^ (p ^ 1) := by simp
        rw [h1]
        exact (isOfFinOrder_pow_prime_pow_iff (p := p) (by omega) α 1).mpr hα
      obtain ⟨k, hk⟩ := ih m hm_lt hβ_fin hβ_ord
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', pow_mul]
      exact hk

/-- When `τ` is a torsion tree and `2 ≤ p`, `mahlerCycle τ` is nonempty. -/
lemma nonempty_mahlerCycle_of_isTorsionTree {p : ℕ} (hp : 2 ≤ p) {hp1 : 1 ≤ p}
    {τ : MahlerTree K p hp1} (htor : IsTorsionTree τ) :
    (mahlerCycle τ).Nonempty := by
  obtain ⟨α, rfl⟩ := mahlerTreeOf_surjective p hp1 τ
  have hα : IsOfFinOrder α := (isTorsionTree_mahlerTreeOf_iff hp1 α).mp htor
  obtain ⟨k, hk⟩ := exists_pow_prime_pow_coprime_orderOf hp hα
  refine ⟨α ^ (p ^ k), mem_mahlerCycle_iff_orderOf.mpr ⟨?_, ?_, hk⟩⟩
  · exact mahlerTreeOf_pow_prime_pow p hp1 α k
  · exact (isOfFinOrder_pow_prime_pow_iff hp1 α k).mpr hα

/-- `mahlerCycle τ` is empty if and only if `τ` is not a torsion tree (`2 ≤ p`). -/
theorem mahlerCycle_eq_empty_iff {p : ℕ} (hp : 2 ≤ p) {hp1 : 1 ≤ p}
    (τ : MahlerTree K p hp1) :
    mahlerCycle τ = ∅ ↔ ¬ IsTorsionTree τ := by
  constructor
  · intro hemp htor
    obtain ⟨γ, hγ⟩ := nonempty_mahlerCycle_of_isTorsionTree hp htor
    rw [hemp] at hγ
    exact Set.notMem_empty γ hγ
  · intro hnot
    rw [Set.eq_empty_iff_forall_notMem]
    intro γ hγ
    obtain ⟨htree, hfin, _⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
    apply hnot
    rw [← htree, isTorsionTree_mahlerTreeOf_iff]
    exact hfin

/-- Raising `γ ∈ mahlerCycle τ` to `p ^ l` preserves order and membership in `mahlerCycle τ`. -/
lemma pow_prime_pow_mem_mahlerCycle {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp} {γ : Kˣ}
    (hγ : γ ∈ mahlerCycle τ) (l : ℕ) :
    γ ^ (p ^ l) ∈ mahlerCycle τ ∧ orderOf (γ ^ (p ^ l)) = orderOf γ := by
  obtain ⟨htree, hfin, hcop⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
  have hord : orderOf (γ ^ (p ^ l)) = orderOf γ :=
    Nat.Coprime.orderOf_pow (hcop.pow_right l)
  refine ⟨mem_mahlerCycle_iff_orderOf.mpr ⟨?_, ?_, ?_⟩, hord⟩
  · rw [mahlerTreeOf_pow_prime_pow, htree]
  · exact (isOfFinOrder_pow_prime_pow_iff hp γ l).mpr hfin
  · rw [hord]
    exact hcop

/-- All elements of a Mahler cycle `mahlerCycle τ` have the same multiplicative order. -/
lemma orderOf_eq_of_mem_mahlerCycle {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp} {γ δ : Kˣ}
    (hγ : γ ∈ mahlerCycle τ) (hδ : δ ∈ mahlerCycle τ) :
    orderOf δ = orderOf γ := by
  obtain ⟨htree_γ, _, hcop_γ⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
  obtain ⟨htree_δ, _, hcop_δ⟩ := mem_mahlerCycle_iff_orderOf.mp hδ
  have hrel : mahlerRel p δ γ :=
    (mahlerTreeOf_eq_iff p hp δ γ).mp (htree_δ.trans htree_γ.symm)
  rcases hrel with ⟨r, s, hrs⟩
  calc orderOf δ = orderOf (δ ^ (p ^ r)) :=
        (Nat.Coprime.orderOf_pow (hcop_δ.pow_right r)).symm
    _ = orderOf (γ ^ (p ^ s)) := by rw [hrs]
    _ = orderOf γ := Nat.Coprime.orderOf_pow (hcop_γ.pow_right s)

/-- Periodicity of `l ↦ γ ^ (p ^ l)` for `γ ∈ mahlerCycle τ` is governed by the order of `p`
in `(ZMod (orderOf γ))ˣ`. -/
lemma pow_prime_pow_eq_iff_modEq_unitOfCoprime {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (a b : ℕ) :
    γ ^ (p ^ a) = γ ^ (p ^ b) ↔
      let _ : NeZero (orderOf γ) :=
        ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr (mem_mahlerCycle_iff_orderOf.mp hγ).2.1)⟩
      a ≡ b [MOD orderOf (ZMod.unitOfCoprime p (mem_mahlerCycle_iff_orderOf.mp hγ).2.2.symm)] := by
  obtain ⟨_, hfin, hcop⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
  have hne : NeZero (orderOf γ) := ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr hfin)⟩
  let u : (ZMod (orderOf γ))ˣ := ZMod.unitOfCoprime p hcop.symm
  rw [pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]
  have hcast : ∀ n : ℕ, ((p ^ n : ℕ) : ZMod (orderOf γ)) =
      ((u ^ n : (ZMod (orderOf γ))ˣ) : ZMod (orderOf γ)) := by
    intro n
    rw [Nat.cast_pow, ← ZMod.coe_unitOfCoprime p hcop.symm, Units.val_pow_eq_pow_val]
  rw [hcast a, hcast b, Units.val_inj, pow_eq_pow_iff_modEq]

/-- Every element `δ ∈ mahlerCycle τ` lies in the forward `p`-power orbit `{γ ^ (p ^ l) | l : ℕ}`
of any `γ ∈ mahlerCycle τ`. -/
lemma exists_pow_prime_pow_eq_of_mem_mahlerCycle {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ δ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (hδ : δ ∈ mahlerCycle τ) :
    ∃ l : ℕ, γ ^ (p ^ l) = δ := by
  obtain ⟨htree_γ, hfin_γ, hcop_γ⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
  obtain ⟨htree_δ, _, _⟩ := mem_mahlerCycle_iff_orderOf.mp hδ
  have hord_eq : orderOf δ = orderOf γ := orderOf_eq_of_mem_mahlerCycle hγ hδ
  have hne : NeZero (orderOf γ) := ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr hfin_γ)⟩
  obtain ⟨r, s, hrs⟩ : mahlerRel p δ γ :=
    (mahlerTreeOf_eq_iff p hp δ γ).mp (htree_δ.trans htree_γ.symm)
  let u : (ZMod (orderOf γ))ˣ := ZMod.unitOfCoprime p hcop_γ.symm
  let e : ℕ := orderOf u
  have he_pos : 1 ≤ e := orderOf_pos u
  let l : ℕ := s + (r * e - r)
  have hre_ge : r ≤ r * e := Nat.le_mul_of_pos_right r (by omega)
  have hlr : l + r = s + r * e := by omega
  have hmod1 : p ^ (l + r) ≡ p ^ s [MOD orderOf γ] := by
    rw [← ZMod.natCast_eq_natCast_iff, hlr, pow_add, pow_mul]
    simp only [Nat.cast_mul, Nat.cast_pow]
    have hu_e : ((p : ZMod (orderOf γ)) ^ e) = 1 := by
      rw [← ZMod.coe_unitOfCoprime p hcop_γ.symm, ← Units.val_pow_eq_pow_val,
        pow_orderOf_eq_one, Units.val_one]
    rw [← pow_mul, mul_comm r e, pow_mul, hu_e, one_pow, mul_one]
  have hpow_r : (γ ^ (p ^ l)) ^ (p ^ r) = δ ^ (p ^ r) := by
    rw [← pow_mul, ← pow_add, pow_eq_pow_iff_modEq.mpr hmod1, hrs]
  let v : (ZMod (orderOf γ))ˣ := ZMod.unitOfCoprime (p ^ r) (hcop_γ.pow_right r).symm
  let w : ℕ := (v⁻¹).val.val
  have hw_mod : p ^ r * w ≡ 1 [MOD orderOf γ] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    have hw_cast : (w : ZMod (orderOf γ)) = ((v⁻¹ : (ZMod (orderOf γ))ˣ) : ZMod (orderOf γ)) :=
      ZMod.natCast_zmod_val _
    rw [← ZMod.coe_unitOfCoprime (p ^ r) (hcop_γ.pow_right r).symm, hw_cast,
      ← Units.val_mul, _root_.mul_inv_cancel, Units.val_one, Nat.cast_one]
  refine ⟨l, ?_⟩
  have hord_l : orderOf (γ ^ (p ^ l)) = orderOf γ :=
    (pow_prime_pow_mem_mahlerCycle hγ l).2
  calc γ ^ (p ^ l) = (γ ^ (p ^ l)) ^ 1 := (pow_one _).symm
    _ = (γ ^ (p ^ l)) ^ (p ^ r * w) := by
      rw [pow_eq_pow_iff_modEq, hord_l]
      exact hw_mod.symm
    _ = ((γ ^ (p ^ l)) ^ (p ^ r)) ^ w := by rw [pow_mul]
    _ = (δ ^ (p ^ r)) ^ w := by rw [hpow_r]
    _ = δ ^ (p ^ r * w) := by rw [← pow_mul]
    _ = δ ^ 1 := by
      rw [pow_eq_pow_iff_modEq, hord_eq]
      exact hw_mod
    _ = δ := pow_one δ

/-- Explicit representation of `mahlerCycle τ` and `cycleLength τ` from any base element
`γ ∈ mahlerCycle τ`. -/
lemma mahlerCycle_and_cycleLength_of_mem {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) :
    let _ : NeZero (orderOf γ) :=
      ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr (mem_mahlerCycle_iff_orderOf.mp hγ).2.1)⟩
    let e := orderOf (ZMod.unitOfCoprime p (mem_mahlerCycle_iff_orderOf.mp hγ).2.2.symm)
    mahlerCycle τ = Set.image (fun l : ℕ ↦ γ ^ (p ^ l)) (Finset.range e) ∧
      (mahlerCycle τ).Finite ∧
      cycleLength τ = e := by
  classical
  obtain ⟨_, hfin, hcop⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
  have hne : NeZero (orderOf γ) := ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr hfin)⟩
  let u : (ZMod (orderOf γ))ˣ := ZMod.unitOfCoprime p hcop.symm
  let e : ℕ := orderOf u
  have he_pos : 0 < e := orderOf_pos u
  have himg : mahlerCycle τ = Set.image (fun l : ℕ ↦ γ ^ (p ^ l)) (Finset.range e) := by
    ext δ
    simp only [Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · intro hδ
      obtain ⟨l, rfl⟩ := exists_pow_prime_pow_eq_of_mem_mahlerCycle hγ hδ
      refine ⟨l % e, Nat.mod_lt l he_pos, ?_⟩
      exact (pow_prime_pow_eq_iff_modEq_unitOfCoprime hγ (l % e) l).mpr
        (Nat.mod_modEq l e)
    · rintro ⟨l, _, rfl⟩
      exact (pow_prime_pow_mem_mahlerCycle hγ l).1
  have hinj : Set.InjOn (fun l : ℕ ↦ γ ^ (p ^ l)) (Finset.range e : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hmod : a ≡ b [MOD e] :=
      (pow_prime_pow_eq_iff_modEq_unitOfCoprime hγ a b).mp hab
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact hmod
  have hfin_set : (mahlerCycle τ).Finite := by
    rw [himg]
    exact (Finset.finite_toSet _).image _
  have hcard : cycleLength τ = e := by
    rw [cycleLength, himg, ← Finset.coe_image, Set.ncard_coe_finset,
      Finset.card_image_of_injOn hinj, Finset.card_range]
  exact ⟨himg, hfin_set, hcard⟩

/-- Every Mahler cycle `mahlerCycle τ` is a finite set (`2 ≤ p`). -/
theorem finite_mahlerCycle {p : ℕ} (hp : 2 ≤ p) {hp1 : 1 ≤ p} (τ : MahlerTree K p hp1) :
    (mahlerCycle τ).Finite := by
  by_cases htor : IsTorsionTree τ
  · obtain ⟨γ, hγ⟩ := nonempty_mahlerCycle_of_isTorsionTree hp htor
    exact (mahlerCycle_and_cycleLength_of_mem hγ).2.1
  · rw [(mahlerCycle_eq_empty_iff hp τ).mpr htor]
    exact Set.finite_empty

/-- `cycleLength τ = 0` if and only if `τ` is not a torsion tree (`2 ≤ p`). -/
theorem cycleLength_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) {hp1 : 1 ≤ p}
    (τ : MahlerTree K p hp1) :
    cycleLength τ = 0 ↔ ¬ IsTorsionTree τ := by
  rw [cycleLength, Set.ncard_eq_zero (finite_mahlerCycle hp τ), mahlerCycle_eq_empty_iff hp τ]

/-- For a torsion tree `τ` (`2 ≤ p`), the cycle length satisfies `1 ≤ cycleLength τ`. -/
theorem one_le_cycleLength_of_isTorsionTree {p : ℕ} (hp : 2 ≤ p) {hp1 : 1 ≤ p}
    {τ : MahlerTree K p hp1} (htor : IsTorsionTree τ) :
    1 ≤ cycleLength τ := by
  have hne : cycleLength τ ≠ 0 := fun h0 ↦ (cycleLength_eq_zero_iff hp τ).mp h0 htor
  omega

/-- For `γ ∈ mahlerCycle τ`, `γ ^ (p ^ cycleLength τ) = γ`. -/
theorem pow_prime_pow_cycleLength_eq_self {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) :
    γ ^ (p ^ cycleLength τ) = γ := by
  obtain ⟨_, _, hcard⟩ := mahlerCycle_and_cycleLength_of_mem hγ
  rw [hcard]
  have hmod : orderOf (ZMod.unitOfCoprime p (mem_mahlerCycle_iff_orderOf.mp hγ).2.2.symm) ≡
      0 [MOD orderOf (ZMod.unitOfCoprime p (mem_mahlerCycle_iff_orderOf.mp hγ).2.2.symm)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  simpa using (pow_prime_pow_eq_iff_modEq_unitOfCoprime hγ _ 0).mpr hmod

/-- For any `γ ∈ mahlerCycle τ`,
`mahlerCycle τ = {γ ^ (p ^ l) | l ∈ Finset.range (cycleLength τ)}`. -/
theorem mahlerCycle_eq_image_range {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) :
    mahlerCycle τ = Set.image (fun l : ℕ ↦ γ ^ (p ^ l)) (Finset.range (cycleLength τ)) := by
  obtain ⟨himg, _, hcard⟩ := mahlerCycle_and_cycleLength_of_mem hγ
  rw [hcard]
  exact himg

/-- For `γ ∈ mahlerCycle τ`, `γ ^ (p ^ a) = γ ^ (p ^ b)` iff `a ≡ b [MOD cycleLength τ]`. -/
theorem pow_prime_pow_eq_iff_modEq {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) (a b : ℕ) :
    γ ^ (p ^ a) = γ ^ (p ^ b) ↔ a ≡ b [MOD cycleLength τ] := by
  obtain ⟨_, _, hcard⟩ := mahlerCycle_and_cycleLength_of_mem hγ
  rw [hcard]
  exact pow_prime_pow_eq_iff_modEq_unitOfCoprime hγ a b

/-- If `a ≡ b [MOD cycleLength τ]`, then `γ ^ (p ^ a) = γ ^ (p ^ b)` for `γ ∈ mahlerCycle τ`. -/
theorem pow_prime_pow_eq_of_modEq {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) {a b : ℕ} (hab : a ≡ b [MOD cycleLength τ]) :
    γ ^ (p ^ a) = γ ^ (p ^ b) :=
  (pow_prime_pow_eq_iff_modEq hγ a b).mpr hab

/-- When `τ` is a torsion tree, the cycle length `e(τ)` coincides with the multiplicative order
of `p` in `(ZMod (orderOf γ))ˣ` for any `γ ∈ mahlerCycle τ`. -/
theorem cycleLength_eq_orderOf_unitOfCoprime {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) :
    let _ : NeZero (orderOf γ) :=
      ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr (mem_mahlerCycle_iff_orderOf.mp hγ).2.1)⟩
    cycleLength τ =
      orderOf (ZMod.unitOfCoprime p (mem_mahlerCycle_iff_orderOf.mp hγ).2.2.symm) :=
  (mahlerCycle_and_cycleLength_of_mem hγ).2.2

private lemma neZero_cycleLength_of_mem_mahlerCycle {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    {γ : Kˣ} (hγ : γ ∈ mahlerCycle τ) :
    NeZero (cycleLength τ) := by
  obtain ⟨_, _, hcard⟩ := mahlerCycle_and_cycleLength_of_mem hγ
  obtain ⟨_, hfin, hcop⟩ := mem_mahlerCycle_iff_orderOf.mp hγ
  have hne_ord : NeZero (orderOf γ) := ⟨Nat.ne_of_gt (orderOf_pos_iff.mpr hfin)⟩
  have he_pos : 0 < cycleLength τ := by
    rw [hcard]
    exact orderOf_pos (ZMod.unitOfCoprime p hcop.symm)
  exact ⟨Nat.ne_of_gt he_pos⟩

/-- The canonical action of `ZMod (cycleLength τ)` on `γ ∈ mahlerCycle τ`, sending `k` to
`γ ^ (p ^ k.val)`. -/
noncomputable def cyclePow {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp}
    (γ : Kˣ) (k : ZMod (cycleLength τ)) : Kˣ :=
  γ ^ (p ^ k.val)

@[simp]
lemma cyclePow_zero {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp} (γ : Kˣ) :
    cyclePow (τ := τ) γ 0 = γ := by
  simp [cyclePow]

@[simp]
lemma cyclePow_natCast {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp} {γ : Kˣ}
    (hγ : γ ∈ mahlerCycle τ) (a : ℕ) :
    cyclePow (τ := τ) γ (a : ZMod (cycleLength τ)) = γ ^ (p ^ a) := by
  have hne_e : NeZero (cycleLength τ) := neZero_cycleLength_of_mem_mahlerCycle hγ
  rw [cyclePow, ZMod.val_natCast]
  exact pow_prime_pow_eq_of_modEq hγ (Nat.mod_modEq a (cycleLength τ))

/-- `cyclePow γ k` always lies in `mahlerCycle τ` when `γ ∈ mahlerCycle τ`. -/
lemma cyclePow_mem_mahlerCycle {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp} {γ : Kˣ}
    (hγ : γ ∈ mahlerCycle τ) (k : ZMod (cycleLength τ)) :
    cyclePow (τ := τ) γ k ∈ mahlerCycle τ :=
  (pow_prime_pow_mem_mahlerCycle hγ k.val).1

/-- `cyclePow` defines a left action of the additive group `ZMod (cycleLength τ)` on
`mahlerCycle τ`. -/
lemma cyclePow_add {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp} {γ : Kˣ}
    (hγ : γ ∈ mahlerCycle τ) (k₁ k₂ : ZMod (cycleLength τ)) :
    cyclePow (τ := τ) (cyclePow (τ := τ) γ k₁) k₂ = cyclePow (τ := τ) γ (k₁ + k₂) := by
  have hne_e : NeZero (cycleLength τ) := neZero_cycleLength_of_mem_mahlerCycle hγ
  have hcast : ((k₁.val + k₂.val : ℕ) : ZMod (cycleLength τ)) = k₁ + k₂ := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  calc cyclePow (τ := τ) (cyclePow (τ := τ) γ k₁) k₂
      = (γ ^ (p ^ k₁.val)) ^ (p ^ k₂.val) := rfl
    _ = γ ^ (p ^ (k₁.val + k₂.val)) := by rw [← pow_mul, ← pow_add]
    _ = cyclePow (τ := τ) γ ((k₁.val + k₂.val : ℕ) : ZMod (cycleLength τ)) :=
      (cyclePow_natCast hγ (k₁.val + k₂.val)).symm
    _ = cyclePow (τ := τ) γ (k₁ + k₂) := by rw [hcast]

/-- Simple transitivity: `k ↦ ⟨cyclePow γ k, _⟩` is a bijection
`ZMod (cycleLength τ) → mahlerCycle τ`. -/
theorem cyclePow_bijective {p : ℕ} {hp : 1 ≤ p} {τ : MahlerTree K p hp} {γ : Kˣ}
    (hγ : γ ∈ mahlerCycle τ) :
    Function.Bijective (fun k : ZMod (cycleLength τ) ↦
      (⟨cyclePow (τ := τ) γ k, cyclePow_mem_mahlerCycle hγ k⟩ : mahlerCycle τ)) := by
  have hne_e : NeZero (cycleLength τ) := neZero_cycleLength_of_mem_mahlerCycle hγ
  constructor
  · intro k₁ k₂ h
    have hval : γ ^ (p ^ k₁.val) = γ ^ (p ^ k₂.val) := Subtype.ext_iff.mp h
    have hmod : k₁.val ≡ k₂.val [MOD cycleLength τ] :=
      (pow_prime_pow_eq_iff_modEq hγ k₁.val k₂.val).mp hval
    rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt k₁), Nat.mod_eq_of_lt (ZMod.val_lt k₂)] at hmod
    exact ZMod.val_injective (cycleLength τ) hmod
  · rintro ⟨δ, hδ⟩
    obtain ⟨l, rfl⟩ := exists_pow_prime_pow_eq_of_mem_mahlerCycle hγ hδ
    refine ⟨(l : ZMod (cycleLength τ)), Subtype.ext ?_⟩
    exact cyclePow_natCast hγ l

/-- The trivial Mahler tree `τ(1)` is a torsion tree. -/
lemma isTorsionTree_one (p : ℕ) (hp : 1 ≤ p) :
    IsTorsionTree (mahlerTreeOf (K := K) p hp 1) :=
  (isTorsionTree_mahlerTreeOf_iff hp 1).mpr IsOfFinOrder.one

/-- An element `α : Kˣ` belongs to `τ(1)` iff `α ^ (p ^ n) = 1` for some `n : ℕ`. -/
lemma mahlerTreeOf_eq_one_iff (p : ℕ) (hp : 1 ≤ p) (α : Kˣ) :
    mahlerTreeOf p hp α = mahlerTreeOf p hp 1 ↔ ∃ n : ℕ, α ^ (p ^ n) = 1 := by
  rw [mahlerTreeOf_eq_iff]
  constructor
  · rintro ⟨r, s, hrs⟩
    rw [one_pow] at hrs
    exact ⟨r, hrs⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, 0, by simpa using hn⟩

/-- The Mahler cycle of `τ(1)` is the singleton `{1}`. -/
@[simp]
lemma mahlerCycle_one (p : ℕ) (hp : 1 ≤ p) :
    mahlerCycle (mahlerTreeOf (K := K) p hp 1) = {1} := by
  ext γ
  simp only [Set.mem_singleton_iff, mem_mahlerCycle_iff_orderOf, mahlerTreeOf_eq_one_iff]
  constructor
  · rintro ⟨⟨n, hn⟩, _, hcop⟩
    have hdvd : orderOf γ ∣ p ^ n := orderOf_dvd_of_pow_eq_one hn
    have hcop_pn : Nat.Coprime (orderOf γ) (p ^ n) := hcop.pow_right n
    have hord1 : orderOf γ = 1 := (Nat.gcd_eq_left hdvd).symm.trans hcop_pn.gcd_eq_one
    exact orderOf_eq_one_iff.mp hord1
  · rintro rfl
    exact ⟨⟨0, by simp⟩, IsOfFinOrder.one, by simp⟩

/-- The cycle length of `τ(1)` is `1`. -/
@[simp]
lemma cycleLength_one (p : ℕ) (hp : 1 ≤ p) :
    cycleLength (mahlerTreeOf (K := K) p hp 1) = 1 := by
  rw [cycleLength, mahlerCycle_one, Set.ncard_singleton]

end TreesAndCycles

section ExampleTrees

variable {K : Type*} [Field K]

/-- For `p = 3` and a primitive `4`-th root of unity `ζ₄ : Kˣ`, the Mahler cycle of `τ(ζ₄)` has
length `2`. -/
theorem cycleLength_mahlerTreeOf_primitiveRoot_four {ζ₄ : Kˣ} (hζ₄ : IsPrimitiveRoot ζ₄ 4) :
    cycleLength (mahlerTreeOf 3 (by omega) ζ₄) = 2 := by
  set τ := mahlerTreeOf 3 (by omega) ζ₄
  have hord : orderOf ζ₄ = 4 := hζ₄.eq_orderOf.symm
  have hfin : IsOfFinOrder ζ₄ := hζ₄.isOfFinOrder (by omega)
  have hcop : Nat.Coprime (orderOf ζ₄) 3 := by
    rw [hord]
    decide
  have hmem : ζ₄ ∈ mahlerCycle τ := mem_mahlerCycle_iff_orderOf.mpr ⟨rfl, hfin, hcop⟩
  have hpow2 : ζ₄ ^ (3 ^ 2) = ζ₄ ^ (3 ^ 0) := by
    have h9 : (3 : ℕ) ^ 2 = 4 * 2 + 1 := by norm_num
    rw [h9, pow_add, pow_mul, hζ₄.pow_eq_one, one_pow, one_mul, pow_zero, pow_one]
  have hdvd2 : cycleLength τ ∣ 2 :=
    Nat.modEq_zero_iff_dvd.mp ((pow_prime_pow_eq_iff_modEq hmem 2 0).mp hpow2)
  have hge1 : 1 ≤ cycleLength τ :=
    one_le_cycleLength_of_isTorsionTree (by omega)
      ((isTorsionTree_mahlerTreeOf_iff (by omega) ζ₄).mpr hfin)
  have hne1 : cycleLength τ ≠ 1 := by
    intro h1
    have hpow1 := pow_prime_pow_cycleLength_eq_self hmem
    rw [h1, pow_one] at hpow1
    have hsq : ζ₄ ^ 2 = 1 := by
      have hmul : ζ₄ * ζ₄ ^ 2 = ζ₄ * 1 := by
        rw [← pow_succ', hpow1, mul_one]
      exact mul_left_cancel hmul
    exact hζ₄.pow_ne_one_of_pos_of_lt (by omega) (by omega) hsq
  have hle2 : cycleLength τ ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
  omega

/-- For `p = 3` and a primitive `4`-th root of unity `ζ₄ : Kˣ`, `𝒞(τ(ζ₄)) = {ζ₄, ζ₄ ^ 3}`. -/
theorem mahlerCycle_mahlerTreeOf_primitiveRoot_four {ζ₄ : Kˣ} (hζ₄ : IsPrimitiveRoot ζ₄ 4) :
    mahlerCycle (mahlerTreeOf 3 (by omega) ζ₄) = {ζ₄, ζ₄ ^ 3} := by
  set τ := mahlerTreeOf 3 (by omega) ζ₄
  have hord : orderOf ζ₄ = 4 := hζ₄.eq_orderOf.symm
  have hfin : IsOfFinOrder ζ₄ := hζ₄.isOfFinOrder (by omega)
  have hcop : Nat.Coprime (orderOf ζ₄) 3 := by
    rw [hord]
    decide
  have hmem : ζ₄ ∈ mahlerCycle τ := mem_mahlerCycle_iff_orderOf.mpr ⟨rfl, hfin, hcop⟩
  rw [mahlerCycle_eq_image_range hmem, cycleLength_mahlerTreeOf_primitiveRoot_four hζ₄]
  ext x
  simp only [Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    interval_cases l
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩

end ExampleTrees

attribute [nolint defsWithUnderscore]
  instDecidableEqTrajectory.decEq instDecidableEqTrajectory memTrajectory
  decidablePredMemTrajectory trajectoryOf trajectorySubspace trajectoryProj mahlerRel mahlerSetoid
  MahlerTree mahlerTreeOf IsTorsionTree mahlerCycle cycleLength cyclePow

end Papers.arxiv_2202_09805

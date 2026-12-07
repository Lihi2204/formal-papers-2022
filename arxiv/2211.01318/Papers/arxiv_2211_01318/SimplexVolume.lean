module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Thron, "Proving Taylor's
   Theorem from the Fundamental Theorem of Calculus by Fixed-point Iteration", arXiv:2211.01318
   (v1), https://arxiv.org/abs/2211.01318. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01318.TaylorExpansion

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Simplex Volume Evaluation of the Iterated Taylor Remainder

Formalization of Section 3.2 (`TaylorLatex.tex:272-308`, Eqs. (31) and (34))
of Christopher Thron, *Proving Taylor's Theorem from the Fundamental Theorem of Calculus by
Fixed-point Iteration* (`arXiv:2211.01318v2`).

## Main declarations

- `Papers.arxiv_2211_01318.cubeSet`: the $n$-dimensional cube $[a,x]^n \subset \mathbb{R}^n$.
- `Papers.arxiv_2211_01318.orderSimplex`: the monotone simplex
  $\{t \in [a,x]^n \mid t_0 \le \dots \le t_{n-1}\}$.
- `Papers.arxiv_2211_01318.antitoneSimplex`: the antitone simplex
  $\mathtt{S}_n = \{t \in [a,x]^n \mid a \le t_{n-1} \le \dots \le t_0 \le x\}$
  (`TaylorLatex.tex:276`).
- `Papers.arxiv_2211_01318.permOrderSimplex`: permuted simplices covering $[a,x]^n$ up to
  measure-zero diagonal hyperplanes (`TaylorLatex.tex:278-286`, Footnote 1).
- `Papers.arxiv_2211_01318.volume_orderSimplex_toReal`, `volume_antitoneSimplex_toReal`:
  simplex volume $\mathrm{Vol}(\mathtt{S}_n) = (x-a)^n / n!$.
- `Papers.arxiv_2211_01318.slicedSimplex`: the $N$-dimensional cross-section simplex
  $\mathtt{S}'_N(t) = \{s \in [t,x]^N \mid t \le s_{N-1} \le \dots \le s_0 \le x\}$
  (`TaylorLatex.tex:293, 297`).
- `Papers.arxiv_2211_01318.taylorRemainder_eq_volume_integral`: volume-integral representation of
  $R_N(x)$.
- `Papers.arxiv_2211_01318.lastInt_printed_counterexample`: counterexample showing that the
  printed factor $(t-a)^N/N!$ in Eq. (34) (`TaylorLatex.tex:304`) differs from the
  true cross-section volume $(x-t)^N/N!$.

## Source correspondence

- Eq. (31) (`TaylorLatex.tex:275-290`): `cubeSet`, `orderSimplex`, `antitoneSimplex`,
  `permOrderSimplex`, `cubeSet_eq_iUnion_permOrderSimplex`,
  `volume_permOrderSimplex_inter_eq_zero`, `volume_orderSimplex_three`,
  `volume_orderSimplex_toReal`, `volume_antitoneSimplex_toReal`, `setIntegral_antitoneSimplex_one`.
- Slice & volume integral (`TaylorLatex.tex:292-308`, Eq. (34)): `slicedSimplex`,
  `mem_antitoneSimplex_snoc_iff`, `volume_slicedSimplex_toReal`, `setIntegral_slicedSimplex_const`,
  `taylorRemainder_eq_volume_integral`.
-/

public section

namespace Papers.arxiv_2211_01318

open MeasureTheory Set Filter

/-! ### Cube $[a,x]^n$ and ordered simplices (`TaylorLatex.tex:275-286`) -/

/-- The $n$-dimensional cube $[a,x]^n \subset \mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
def cubeSet (n : ℕ) (a x : ℝ) : Set (Fin n → ℝ) :=
  {t | ∀ i, a ≤ t i ∧ t i ≤ x}

theorem cubeSet_eq_Icc (n : ℕ) (a x : ℝ) :
    cubeSet n a x = Icc (fun _ ↦ a) (fun _ ↦ x) := by
  ext t
  simp only [cubeSet, mem_ofPred_eq, mem_Icc, Pi.le_def]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩

theorem measurableSet_cubeSet (n : ℕ) (a x : ℝ) : MeasurableSet (cubeSet n a x) := by
  rw [cubeSet_eq_Icc]
  exact measurableSet_Icc

/-- Lebesgue volume of $[a,x]^n$ for $a \le x$. -/
theorem volume_cubeSet (n : ℕ) {a x : ℝ} (hax : a ≤ x) :
    volume (cubeSet n a x) = ENNReal.ofReal ((x - a) ^ n) := by
  rw [cubeSet_eq_Icc, Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow (sub_nonneg.mpr hax)]

/-- Monotone $n$-simplex $\{t \in [a,x]^n \mid t_0 \le t_1 \le \dots \le t_{n-1}\}$. -/
@[nolint defsWithUnderscore]
def orderSimplex (n : ℕ) (a x : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, a ≤ t i ∧ t i ≤ x) ∧ Monotone t}

theorem orderSimplex_eq_inter (n : ℕ) (a x : ℝ) :
    orderSimplex n a x =
      cubeSet n a x ∩ ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {t : Fin n → ℝ | t i ≤ t j} := by
  ext t
  simp [orderSimplex, cubeSet, Monotone]

theorem measurableSet_orderSimplex (n : ℕ) (a x : ℝ) : MeasurableSet (orderSimplex n a x) := by
  rw [orderSimplex_eq_inter]
  refine (measurableSet_cubeSet n a x).inter ?_
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

/-- Antitone $n$-simplex
$\mathtt{S}_n := \{t \in [a,x]^n \mid a \le t_{n-1} \le \dots \le t_0 \le x\}$
(`TaylorLatex.tex:276`). -/
@[nolint defsWithUnderscore]
def antitoneSimplex (n : ℕ) (a x : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, a ≤ t i ∧ t i ≤ x) ∧ Antitone t}

theorem antitoneSimplex_eq_preimage_revPerm (n : ℕ) (a x : ℝ) :
    antitoneSimplex n a x =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm).symm ⁻¹'
        orderSimplex n a x := by
  ext t
  simp only [antitoneSimplex, orderSimplex, mem_preimage, MeasurableEquiv.piCongrLeft,
    mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hant⟩
    exact ⟨fun i ↦ ht (Fin.revPerm i), fun i j hij ↦ hant (Fin.rev_le_rev.mpr hij)⟩
  · rintro ⟨ht, hmon⟩
    refine ⟨fun i ↦ by simpa using ht (Fin.revPerm.symm i), fun i j hij ↦ ?_⟩
    have hrev : Fin.revPerm.symm j ≤ Fin.revPerm.symm i := by
      simpa using Fin.rev_le_rev.mpr hij
    simpa using hmon hrev

theorem measurableSet_antitoneSimplex (n : ℕ) (a x : ℝ) :
    MeasurableSet (antitoneSimplex n a x) := by
  rw [antitoneSimplex_eq_preimage_revPerm]
  exact (measurableSet_orderSimplex n a x).preimage (MeasurableEquiv.measurable _)

/-- $\mathtt{S}_n$ and the monotone simplex have identical Lebesgue volume via coordinate
reversal. -/
theorem volume_antitoneSimplex_eq_orderSimplex (n : ℕ) (a x : ℝ) :
    volume (antitoneSimplex n a x) = volume (orderSimplex n a x) := by
  rw [antitoneSimplex_eq_preimage_revPerm]
  exact (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ)
    Fin.revPerm).symm.measure_preimage (measurableSet_orderSimplex n a x).nullMeasurableSet

/-- The permutation simplex $\{t \in [a,x]^n \mid \mathrm{Monotone}(t \circ \sigma)\}$
(`TaylorLatex.tex:278-286`). -/
@[nolint defsWithUnderscore]
def permOrderSimplex (n : ℕ) (a x : ℝ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {t | (∀ i, a ≤ t i ∧ t i ≤ x) ∧ Monotone (t ∘ σ)}

theorem permOrderSimplex_eq_preimage (n : ℕ) (a x : ℝ) (σ : Equiv.Perm (Fin n)) :
    permOrderSimplex n a x σ =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm ⁻¹' orderSimplex n a x := by
  ext t
  simp only [permOrderSimplex, orderSimplex, mem_preimage, MeasurableEquiv.piCongrLeft,
    Function.comp_def, mem_ofPred_eq]
  exact and_congr_left' ⟨fun h i ↦ h (σ i), fun h i ↦ by simpa using h (σ.symm i)⟩

theorem measurableSet_permOrderSimplex (n : ℕ) (a x : ℝ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (permOrderSimplex n a x σ) := by
  rw [permOrderSimplex_eq_preimage]
  exact (measurableSet_orderSimplex n a x).preimage (MeasurableEquiv.measurable _)

/-- Every permutation simplex has the same Lebesgue volume as `orderSimplex n a x`. -/
theorem volume_permOrderSimplex_eq (n : ℕ) (a x : ℝ) (σ : Equiv.Perm (Fin n)) :
    volume (permOrderSimplex n a x σ) = volume (orderSimplex n a x) := by
  rw [permOrderSimplex_eq_preimage]
  exact (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ)
    σ).symm.measure_preimage (measurableSet_orderSimplex n a x).nullMeasurableSet

/-! ### Permutation cover of $[a,x]^n$ and null boundary intersections (`TaylorLatex.tex:278-286`)
-/

/-- The cube $[a,x]^n$ is the union of the $n!$ permutation simplices (`TaylorLatex.tex:285`). -/
theorem cubeSet_eq_iUnion_permOrderSimplex (n : ℕ) (a x : ℝ) :
    cubeSet n a x = ⋃ σ : Equiv.Perm (Fin n), permOrderSimplex n a x σ := by
  ext t
  simp only [cubeSet, permOrderSimplex, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ht ↦ ⟨Tuple.sort t, ht, Tuple.monotone_sort t⟩, fun ⟨_, ht, _⟩ ↦ ht⟩

/-- Every diagonal hyperplane $\{t \in \mathbb{R}^n \mid t_i = t_j\}$ ($i \ne j$) has Lebesgue
volume zero (`TaylorLatex.tex:286`, Footnote 1). -/
theorem volume_coordEq_hyperplane_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {t : Fin n → ℝ | t i = t j} = 0 := by
  rcases n with _ | m
  · exact Fin.elim0 i
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  let H : Set (ℝ × (Fin m → ℝ)) := {p | p.1 = p.2 k}
  have hH_meas : MeasurableSet H :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
  have hpre : e ⁻¹' H = {t : Fin (m + 1) → ℝ | t i = t j} := by
    ext t
    simp [H, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth, hk]
  rw [← hpre, hmp.measure_preimage hH_meas.nullMeasurableSet,
    MeasureTheory.Measure.prod_apply_symm hH_meas]
  simp [H]

/-- Distinct permutation simplices intersect in a set of Lebesgue measure zero
(`TaylorLatex.tex:286`, Footnote 1). -/
theorem volume_permOrderSimplex_inter_eq_zero (n : ℕ) (a x : ℝ)
    {σ τ : Equiv.Perm (Fin n)} (hστ : σ ≠ τ) :
    volume (permOrderSimplex n a x σ ∩ permOrderSimplex n a x τ) = 0 := by
  have hsub : permOrderSimplex n a x σ ∩ permOrderSimplex n a x τ ⊆
      ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {t : Fin n → ℝ | t p.1.1 = t p.1.2} := by
    intro t ⟨⟨_, hσ⟩, ⟨_, hτ⟩⟩
    have hnotinj : ¬ Function.Injective t := by
      intro hinj
      have h1 : σ = Tuple.sort t :=
        Equiv.ext fun i ↦ hinj (congrFun (Tuple.unique_monotone hσ (Tuple.monotone_sort t)) i)
      have h2 : τ = Tuple.sort t :=
        Equiv.ext fun i ↦ hinj (congrFun (Tuple.unique_monotone hτ (Tuple.monotone_sort t)) i)
      exact hστ (h1.trans h2.symm)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, htij, hij⟩ := hnotinj
    exact mem_iUnion.mpr ⟨⟨(i, j), hij⟩, htij⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  exact volume_coordEq_hyperplane_zero p.2

/-! ### Simplex volume formula (Eq. (31), `TaylorLatex.tex:289`) -/

private lemma measure_biUnion_null_inter {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (A : ι → Set α) (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hnull : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (A i ∩ A j) = 0) :
    μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      have hAi : MeasurableSet (A i) := hmeas i (Finset.mem_insert_self i s)
      have hUs : MeasurableSet (⋃ j ∈ s, A j) :=
        Finset.measurableSet_biUnion s fun j hj ↦ hmeas j (Finset.mem_insert_of_mem hj)
      have hinter : μ (A i ∩ ⋃ j ∈ s, A j) = 0 := by
        rw [inter_iUnion₂]
        refine (measure_biUnion_null_iff s.countable_toSet).mpr fun j hj ↦ ?_
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        exact hnull i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) hij
      have hadd := measure_union_add_inter (μ := μ) (A i) hUs
      rw [hinter, add_zero] at hadd
      rw [hadd, ih (fun j hj ↦ hmeas j (Finset.mem_insert_of_mem hj))
        (fun j₁ hj₁ j₂ hj₂ hne ↦ hnull j₁ (Finset.mem_insert_of_mem hj₁)
          j₂ (Finset.mem_insert_of_mem hj₂) hne)]

/-- $n! \cdot \mathrm{Vol}(\mathtt{S}_n) = (x - a)^n$ in `ℝ≥0∞` (`TaylorLatex.tex:285-289`). -/
theorem factorial_mul_volume_orderSimplex (n : ℕ) {a x : ℝ} (hax : a ≤ x) :
    (Nat.factorial n : ENNReal) * volume (orderSimplex n a x) = ENNReal.ofReal ((x - a) ^ n) := by
  have hcov : cubeSet n a x = ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      permOrderSimplex n a x σ := by
    simpa using cubeSet_eq_iUnion_permOrderSimplex n a x
  have hsum : volume (cubeSet n a x) =
      ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), volume (orderSimplex n a x) := by
    rw [hcov, measure_biUnion_null_inter volume Finset.univ (permOrderSimplex n a x)
      (fun σ _ ↦ measurableSet_permOrderSimplex n a x σ)
      (fun σ _ τ _ hστ ↦ volume_permOrderSimplex_inter_eq_zero n a x hστ)]
    refine Finset.sum_congr rfl fun σ _ ↦ volume_permOrderSimplex_eq n a x σ
  rw [volume_cubeSet n hax, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hsum.symm

/-- Volume of the monotone $n$-simplex (Eq. (31), `TaylorLatex.tex:289`):
$\mathrm{Vol}(\mathtt{S}_n) = \frac{(x-a)^n}{n!}$. -/
theorem volume_orderSimplex_toReal (n : ℕ) {a x : ℝ} (hax : a ≤ x) :
    (volume (orderSimplex n a x)).toReal = (x - a) ^ n / (Nat.factorial n) := by
  have h := congrArg ENNReal.toReal (factorial_mul_volume_orderSimplex n hax)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hax) n)] at h
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (eq_div_iff hfac).mpr (by simpa [mul_comm] using h)

/-- Volume of the antitone $n$-simplex $\mathtt{S}_n$ (Eq. (31), `TaylorLatex.tex:289`):
$\mathrm{Vol}(\mathtt{S}_n) = \frac{(x-a)^n}{n!}$. -/
theorem volume_antitoneSimplex_toReal (n : ℕ) {a x : ℝ} (hax : a ≤ x) :
    (volume (antitoneSimplex n a x)).toReal = (x - a) ^ n / (Nat.factorial n) := by
  rw [volume_antitoneSimplex_eq_orderSimplex]
  exact volume_orderSimplex_toReal n hax

/-- Three-dimensional $3! = 6$ volume specialization (`TaylorLatex.tex:278-286`). -/
theorem volume_orderSimplex_three {a x : ℝ} (hax : a ≤ x) :
    (volume (orderSimplex 3 a x)).toReal = (x - a) ^ 3 / 6 := by
  rw [volume_orderSimplex_toReal 3 hax]
  norm_num [Nat.factorial]

/-- The unit integral over $\mathtt{S}_n$ equals
$(\mathcal{I}_a^n \mathbf{1})(x) = \frac{(x-a)^n}{n!}$ (`TaylorLatex.tex:274, 289`). -/
theorem setIntegral_antitoneSimplex_one (n : ℕ) {a x : ℝ} (hax : a ≤ x) :
    (∫ _t in antitoneSimplex n a x, (1 : ℝ)) = (intOp a)^[n] oneFn x := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    volume_antitoneSimplex_toReal n hax, intOp_iterate_oneFn]

/-! ### Sliced simplex $\mathtt{S}'_N(t)$ and volume-integral remainder (`TaylorLatex.tex:292-308`)
-/

/-- The $N$-dimensional sliced simplex
$\mathtt{S}'_N(t) := \{t \le s_{N-1} \le \dots \le s_0 \le x\}$ (`TaylorLatex.tex:297`). -/
@[nolint defsWithUnderscore]
def slicedSimplex (N : ℕ) (t x : ℝ) : Set (Fin N → ℝ) :=
  antitoneSimplex N t x

/-- Hyperplane slice characterization $\mathtt{S}_{N+1}(a,x) \cap \{s_{N+1} = t\}$
(`TaylorLatex.tex:293`): for $a \le t \le x$, appending $t$ at the last coordinate maps
$\mathtt{S}'_N(t)$ bijectively onto $\{s \in \mathtt{S}_{N+1}(a,x) \mid s_N = t\}$. -/
theorem mem_antitoneSimplex_snoc_iff {N : ℕ} {a t x : ℝ} (hat : a ≤ t) (htx : t ≤ x)
    (s : Fin N → ℝ) :
    Fin.snoc s t ∈ antitoneSimplex (N + 1) a x ↔ s ∈ slicedSimplex N t x := by
  simp only [slicedSimplex, antitoneSimplex, mem_ofPred_eq]
  constructor
  · rintro ⟨hbnd, hant⟩
    refine ⟨fun i ↦ ⟨?_, by simpa using (hbnd (Fin.castSucc i)).2⟩, fun i j hij ↦ ?_⟩
    · simpa using hant (Fin.le_last (Fin.castSucc i))
    · simpa using hant (Fin.castSucc_le_castSucc_iff.mpr hij)
  · rintro ⟨hbnd, hant⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · cases i using Fin.lastCases with
      | last => simpa using ⟨hat, htx⟩
      | cast j => simpa using ⟨hat.trans (hbnd j).1, (hbnd j).2⟩
    · cases i using Fin.lastCases with
      | last =>
          cases j using Fin.lastCases with
          | last => exact le_rfl
          | cast j => exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j))
      | cast i =>
          cases j using Fin.lastCases with
          | last => simpa using (hbnd i).1
          | cast j => simpa using hant (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Volume of the $N$-dimensional cross-section simplex $\mathtt{S}'_N(t)$ for $t \le x$
(`TaylorLatex.tex:297, 304`): $\mathrm{Vol}(\mathtt{S}'_N(t)) = \frac{(x-t)^N}{N!}$. -/
theorem volume_slicedSimplex_toReal (N : ℕ) {t x : ℝ} (htx : t ≤ x) :
    (volume (slicedSimplex N t x)).toReal = (x - t) ^ N / (Nat.factorial N) :=
  volume_antitoneSimplex_toReal N htx

/-- Inner cross-section integral over $\mathtt{S}'_N(t)$ (`TaylorLatex.tex:302-304`):
$\int_{s \in \mathtt{S}'_N(t)} f^{(N+1)}(t)\,ds = f^{(N+1)}(t)\frac{(x-t)^N}{N!}$. -/
theorem setIntegral_slicedSimplex_const (N : ℕ) (f : ℝ → ℝ) {t x : ℝ} (htx : t ≤ x) :
    (∫ _s in slicedSimplex N t x, iteratedDeriv (N + 1) f t) =
      iteratedDeriv (N + 1) f t * ((x - t) ^ N / (Nat.factorial N)) := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, volume_slicedSimplex_toReal N htx, mul_comm]

/-- Volume-integral evaluation of the Taylor remainder (repaired Eq. (34),
`TaylorLatex.tex:300-308`):
$R_N(x) = \int_a^x \left(\int_{s \in \mathtt{S}'_N(t)} f^{(N+1)}(t)\,ds\right) dt =
\int_a^x f^{(N+1)}(t)\frac{(x-t)^N}{N!}\,dt$. -/
theorem taylorRemainder_eq_volume_integral (N : ℕ) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hacN : AbsolutelyContinuousOnInterval (iteratedDeriv N f) a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    taylorRemainder N f a x =
      ∫ t in a..x, ∫ _s in slicedSimplex N t x, iteratedDeriv (N + 1) f t := by
  rw [taylorRemainder_eq_integral N hab hacN hx]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx.1] at ht
  rw [setIntegral_slicedSimplex_const N f ht.2, mul_comm]

private lemma iteratedDeriv_one_cube :
    iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3) = fun t : ℝ ↦ 3 * t ^ 2 := by
  ext t
  rw [iteratedDeriv_one]
  simp [mul_comm]

private lemma hasDerivAt_three_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2) (6 * t) t := by
  convert ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)) using 1
  ring

private lemma iteratedDeriv_two_cube (t : ℝ) :
    iteratedDeriv 2 (fun u : ℝ ↦ u ^ 3) t = 6 * t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one_cube]
  exact (hasDerivAt_three_sq t).deriv

/-- Counterexample to the printed factor $(t-a)^N/N!$ in Eq. (34)
(`TaylorLatex.tex:304`, `arXiv:2211.01318v2`): for $f(t) = t^3$, $N = 1$, $a = 0$, $x = 1$,
the true remainder is $R_1(1) = 1$ whereas
$\int_0^1 f''(t)\frac{(t-0)^1}{1!}\,dt = \int_0^1 6t^2\,dt = 2$. -/
theorem lastInt_printed_counterexample :
    taylorRemainder 1 (fun t : ℝ ↦ t ^ 3) 0 1 = 1 ∧
      (∫ t in (0 : ℝ)..1,
        iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3) t * ((t - 0) ^ 1 / (Nat.factorial 1))) = 2 ∧
      taylorRemainder 1 (fun t : ℝ ↦ t ^ 3) 0 1 ≠
        ∫ t in (0 : ℝ)..1,
          iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3) t * ((t - 0) ^ 1 / (Nat.factorial 1)) := by
  have h1 : taylorRemainder 1 (fun t : ℝ ↦ t ^ 3) 0 1 = 1 := by
    have hlip : LipschitzOnWith 6 (iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), iteratedDeriv_one_cube]
      refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t _ ↦ (hasDerivAt_three_sq t).hasDerivWithinAt) fun t ht ↦ ?_
      change ‖6 * t‖ ≤ (6 : ℝ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
      have htu : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      nlinarith
    have hac1 : AbsolutelyContinuousOnInterval (iteratedDeriv 1 (fun t : ℝ ↦ t ^ 3)) 0 1 :=
      hlip.absolutelyContinuousOnInterval
    rw [taylorRemainder_eq_integral 1 zero_le_one hac1 ⟨zero_le_one, le_rfl⟩]
    simp_rw [Nat.reduceAdd, iteratedDeriv_two_cube]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    have hsub : (fun t : ℝ ↦ (1 - t) * (6 * t)) = (fun t : ℝ ↦ 6 * t - 6 * t ^ 2) := by
      ext t
      ring
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ 6 * t) volume 0 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ 6 * t ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
    rw [hsub, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  have h2 : (∫ t in (0 : ℝ)..1,
      iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3) t * ((t - 0) ^ 1 / (Nat.factorial 1))) = 2 := by
    simp_rw [iteratedDeriv_two_cube, sub_zero, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hmul : (fun t : ℝ ↦ 6 * t * t) = (fun t : ℝ ↦ 6 * t ^ 2) := by
      ext t
      ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end Papers.arxiv_2211_01318

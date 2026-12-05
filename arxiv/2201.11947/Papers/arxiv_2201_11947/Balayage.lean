module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Nitya Gadhiwala, Ritvik R.
   Radhakrishnan, "Elliptic Harnack Inequality for ${\mathbb{Z}}^d$", arXiv:2201.11947 (v3),
   https://arxiv.org/abs/2201.11947, DOI: https://doi.org/10.2140/involve.2022.15.687. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11947.Defs

/-!
# Probabilistic Dirichlet Problem and Balayage Formula on Integer Lattices

Probabilistic potential theory on $\mathbb{Z}^d$ (`Fin d → ℤ`) for simple symmetric random walk
(`arXiv:2201.11947v3`), proved under standard Lean axioms:
1. **Probabilistic Dirichlet representation (`dirichletSol`)**: expectation
   $\mathbb{E}^x[\varphi(X_{\tau_D})]$ via `ProbabilityTheory.stoppedValue` at `boxExitTime D`
   under `srwLaw d x`, measurability and integrability on finite domains without growth
   assumptions outside `extBoundary D`, exterior boundary values, nonnegativity, and discrete
   harmonicity.
2. **Discrete maximum principle and Dirichlet uniqueness**: comparison and uniqueness on
   `latticeClosure D` for finite $D \subseteq \mathbb{Z}^d$, unique solvability of the Dirichlet
   problem on $\overline{D}$ for $D \subseteq B(x_0, R)$, and disproof of uniqueness on all of
   $\overline{B(x_0, R)}$ when $\overline{D} \subsetneq \overline{B(x_0, R)}$.
3. **Balayage formula**: representation $h(x) = \sum_{y \in \partial_i A} g_B(x, y) f(y)$ on
   subsets $A$ of $B = B(x_0, R)$ with nonnegative density $f$ supported on $\partial_i A$, in
   `Finset` (`⊆` and `⊂`) and `Set` (`⊂`) forms, together with a nontrivial 2D lattice witness.

## Main declarations

- `Papers.«arxiv-2201.11947».dirichletSol`,
  `Papers.«arxiv-2201.11947».dirichletSol_def`,
  `Papers.«arxiv-2201.11947».integrable_stoppedValue_boxExitTime`,
  `Papers.«arxiv-2201.11947».dirichletSol_of_notMem`,
  `Papers.«arxiv-2201.11947».dirichletSol_eq_on_extBoundary`,
  `Papers.«arxiv-2201.11947».dirichletSol_nonneg_of_forall`,
  `Papers.«arxiv-2201.11947».dirichletSol_nonneg`,
  `Papers.«arxiv-2201.11947».isLatticeHarmonicOn_dirichletSol`
- `Papers.«arxiv-2201.11947».leOn_latticeClosure_of_isLatticeHarmonicOn`,
  `Papers.«arxiv-2201.11947».eqOn_latticeClosure_of_isLatticeHarmonicOn`,
  `Papers.«arxiv-2201.11947».dirichletSol_is_unique_solution`,
  `Papers.«arxiv-2201.11947».not_dirichlet_unique_on_ballClosure_of_ssubset`,
  `Papers.«arxiv-2201.11947».not_forall_dirichlet_unique_on_ballClosure`
- `Papers.«arxiv-2201.11947».exists_balayage_finset_of_subset`,
  `Papers.«arxiv-2201.11947».exists_balayage_finset`,
  `Papers.«arxiv-2201.11947».exists_balayage`,
  `Papers.«arxiv-2201.11947».balayage_two_witness`

## Source correspondence

- `arXiv:2201.11947v3` (`arxiv_submissionv3.tex`):
  - `\label{p:blyge}`, `\label{eq:blyge}` (lines 371–376) and `\label{sec:blyge}`,
    `\label{eq:hha}`, `\label{eq:hha1}` (lines 867–898):
    `Papers.«arxiv-2201.11947».exists_balayage_finset_of_subset`,
    `Papers.«arxiv-2201.11947».exists_balayage_finset`,
    `Papers.«arxiv-2201.11947».exists_balayage`.
  - `\label{l:dir}`, `\label{eq:dirichlet}` (lines 825–864):
    `Papers.«arxiv-2201.11947».dirichletSol`,
    `Papers.«arxiv-2201.11947».isLatticeHarmonicOn_dirichletSol`,
    `Papers.«arxiv-2201.11947».eqOn_latticeClosure_of_isLatticeHarmonicOn`,
    `Papers.«arxiv-2201.11947».dirichletSol_is_unique_solution`.

See `README.md` (`## Formalization Notes`) for details on the boundary domain and uniqueness
statement of Lemma 5.1.
-/

public section
noncomputable section

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

namespace Papers.arxiv_2201_11947

/-! ### 1. Probabilistic Dirichlet Representation and Discrete Harmonicity -/

/-- Probabilistic Dirichlet representation $h(x) = \mathbb{E}^x[\varphi(X_{\tau_D})]$ on
$D \subseteq \mathbb{Z}^d$, defined as the integral with respect to `srwLaw d x` of $\varphi$
evaluated at `stoppedValue` of the coordinate process at `boxExitTime D`. -/
def dirichletSol (d : ℕ) (D : Set (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∫ ω, φ (stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω) ∂(srwLaw d x)

/-- Definitional expansion of `Papers.«arxiv-2201.11947».dirichletSol`. -/
theorem dirichletSol_def (d : ℕ) (D : Set (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    dirichletSol d D φ x =
      ∫ ω, φ (stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω) ∂(srwLaw d x) :=
  (rfl)

private lemma boxExitTime_eq_nat_iff {V : Type*} {D : Set V} {ω : ℕ → V} {n : ℕ} :
    boxExitTime D ω = (n : ℕ∞) ↔ ω n ∉ D ∧ ∀ k < n, ω k ∈ D := by
  refine ⟨fun h ↦ ?_, fun ⟨hnD, hall⟩ ↦ le_antisymm
    ((boxExitTime_le_iff D ω n).mpr ⟨n, le_rfl, hnD⟩) ((le_boxExitTime_iff D ω n).mpr hall)⟩
  obtain ⟨k, hkn, hkD⟩ := (boxExitTime_le_iff D ω n).mp h.le
  have hge := (le_boxExitTime_iff D ω n).mp h.ge
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · exact ⟨hkD, hge⟩
  · exact (hkD (hge k hlt)).elim

private lemma stoppedValue_boxExitTime_of_notMem {V : Type*} {D : Set V} {ω : ℕ → V}
    (h0 : ω 0 ∉ D) :
    stoppedValue (fun k (η : ℕ → V) ↦ η k) (boxExitTime D) ω = ω 0 :=
  stoppedValue_of_eq (i := (0 : ℕ))
    (boxExitTime_eq_nat_iff.mpr ⟨h0, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩)

private lemma stoppedValue_boxExitTime_eq_shift {V : Type*} {D : Set V} {ω : ℕ → V}
    (h0 : ω 0 ∈ D) (hfin : boxExitTime D ω < ⊤) :
    stoppedValue (fun k (η : ℕ → V) ↦ η k) (boxExitTime D) ω =
      stoppedValue (fun k (η : ℕ → V) ↦ η k) (boxExitTime D) (shift V ω) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have hn_eq : boxExitTime D ω = (n : ℕ∞) := hn.symm
  obtain ⟨hnD, hall⟩ := boxExitTime_eq_nat_iff.mp hn_eq
  rcases n with _ | m
  · exact (hnD h0).elim
  · have hshift : boxExitTime D (shift V ω) = (m : ℕ∞) :=
      boxExitTime_eq_nat_iff.mpr ⟨by simpa only [shift_apply] using hnD,
        fun k hk ↦ by simpa only [shift_apply] using hall (k + 1) (Nat.succ_lt_succ hk)⟩
    rw [stoppedValue_of_eq hn_eq, stoppedValue_of_eq hshift, shift_apply]

private lemma stoppedValue_boxExitTime_mem_extBoundary {d : ℕ} {D : Set (Fin d → ℤ)}
    {ω : ℕ → Fin d → ℤ} (h0 : ω 0 ∈ D) (hfin : boxExitTime D ω < ⊤)
    (hadj : ∀ k : ℕ, (SimpleGraph.latticeGraph d).Adj (ω k) (ω (k + 1))) :
    stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω ∈ extBoundary D := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have hn_eq : boxExitTime D ω = (n : ℕ∞) := hn.symm
  obtain ⟨hnD, hall⟩ := boxExitTime_eq_nat_iff.mp hn_eq
  rcases n with _ | m
  · exact (hnD h0).elim
  · rw [stoppedValue_of_eq hn_eq, mem_extBoundary]
    exact ⟨hnD, ω m, hall m (Nat.lt_succ_self m), hadj m⟩

private lemma measurable_stoppedValue_boxExitTime (d : ℕ) (D : Set (Fin d → ℤ)) :
    Measurable (stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D)) :=
  @measurable_stoppedValue_of_countable (ℕ → Fin d → ℤ) ℕ (Fin d → ℤ) inferInstance inferInstance
    (fun k η ↦ η k) (boxExitTime D) inferInstance inferInstance
    (inferInstanceAs (MeasurableSpace ℕ∞)) (inferInstanceAs (MeasurableSingletonClass ℕ∞))
    (fun k ↦ measurable_pi_apply k) (measurable_boxExitTime MeasurableSet.of_discrete)

private lemma ae_apply_zero_srwLaw (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∀ᵐ ω ∂(srwLaw d x), ω 0 = x := by
  rw [srwLaw_eq_markovChainLaw]
  exact markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x

private lemma latticeWalk_eq_sum_neighborFinset (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    latticeWalk d x =
      (2 * (d : ℝ≥0∞))⁻¹ •
        ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, Measure.dirac y := by
  apply Measure.ext_iff_singleton.mpr; intro z
  simp only [smul_apply, sum_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton z)]
  rw [← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph d,
    Kernel.transitionKernelOfMatrix_apply_singleton]
  by_cases hz : z ∈ (SimpleGraph.latticeGraph d).neighborFinset x
  · have hadj : (SimpleGraph.latticeGraph d).Adj x z :=
      ((SimpleGraph.latticeGraph d).mem_neighborFinset x z).mp hz
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)); positivity
    rw [(SimpleGraph.latticeGraph d).srwMatrix_of_adj hadj, SimpleGraph.degree_latticeGraph,
      Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_inv_of_pos hd_pos,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
      Finset.sum_eq_single z
        (fun y _ hyz ↦ Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyz) _)
        (fun hnot ↦ (hnot hz).elim),
      Set.indicator_of_mem (Set.mem_singleton z) _, Pi.one_apply, mul_one]
  · have hnot : ¬ (SimpleGraph.latticeGraph d).Adj x z := by
      rwa [← (SimpleGraph.latticeGraph d).mem_neighborFinset]
    rw [(SimpleGraph.latticeGraph d).srwMatrix_of_not_adj hnot, ENNReal.ofReal_zero,
      Finset.sum_eq_zero fun y hy ↦
        Set.indicator_of_notMem (fun hzy : y ∈ ({z} : Set _) ↦ hz (hzy ▸ hy)) _, mul_zero]

private lemma ae_adj_succ_srwLaw (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∀ᵐ ω ∂(srwLaw d x), ∀ k : ℕ, (SimpleGraph.latticeGraph d).Adj (ω k) (ω (k + 1)) := by
  rw [ae_all_iff]; intro k
  rw [srwLaw_eq_markovChainLaw, ae_iff]
  let S : Set ((Fin d → ℤ) × (Fin d → ℤ)) := {p | ¬ (SimpleGraph.latticeGraph d).Adj p.1 p.2}
  have hmp : Measurable fun ω : ℕ → Fin d → ℤ ↦ (ω k, ω (k + 1)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  have hpre : {ω : ℕ → Fin d → ℤ | ¬ (SimpleGraph.latticeGraph d).Adj (ω k) (ω (k + 1))} =
      (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply hmp MeasurableSet.of_discrete,
    markovChainLaw_map_pair_succ (Measure.dirac x) (latticeWalk d) k,
    Measure.compProd_apply MeasurableSet.of_discrete]
  have hstep (y : Fin d → ℤ) : latticeWalk d y (Prod.mk y ⁻¹' S) = 0 := by
    rw [latticeWalk_eq_sum_neighborFinset d y]
    simp only [smul_apply, sum_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [Finset.sum_eq_zero fun z hz ↦ Set.indicator_of_notMem
      (fun hmem : z ∈ Prod.mk y ⁻¹' S ↦
        hmem (((SimpleGraph.latticeGraph d).mem_neighborFinset y z).mp hz)) _, mul_zero]
  simp [hstep]

private lemma ae_stoppedValue_mem_extBoundary {d : ℕ} [NeZero d] {D : Set (Fin d → ℤ)}
    (hD : D.Finite) {x : Fin d → ℤ} (hx : x ∈ D) :
    ∀ᵐ ω ∂(srwLaw d x),
      stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω ∈ extBoundary D := by
  filter_upwards [ae_apply_zero_srwLaw d x, ae_boxExitTime_lt_top_of_finite d hD x,
    ae_adj_succ_srwLaw d x] with ω h0 hfin hadj
  exact stoppedValue_boxExitTime_mem_extBoundary (h0.symm ▸ hx) hfin hadj

/-- On any finite domain $D \subseteq \mathbb{Z}^d$, $\omega \mapsto \varphi(X_{\tau_D}(\omega))$
is integrable under `srwLaw d x` for every $\varphi : \mathbb{Z}^d \to \mathbb{R}$, with no growth
restriction outside $\partial D$. -/
theorem integrable_stoppedValue_boxExitTime (d : ℕ) {D : Set (Fin d → ℤ)} (hD : D.Finite)
    (φ : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    Integrable (fun ω ↦ φ (stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω))
      (srwLaw d x) := by
  by_cases hd : d = 0
  · subst hd; rw [srwLaw_def, dite_eq_left rfl]; exact integrable_zero_measure
  · have : NeZero d := ⟨hd⟩
    have hmeas : Measurable
        (fun ω ↦ φ (stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω)) :=
      (Measurable.of_discrete (f := φ)).comp (measurable_stoppedValue_boxExitTime d D)
    by_cases hx : x ∈ D
    · let B : Finset (Fin d → ℤ) := finsetExtBoundary hD.toFinset
      have hB : (B : Set (Fin d → ℤ)) = extBoundary D := by
        rw [coe_finsetExtBoundary, hD.coe_toFinset]
      refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ z ∈ B, ‖φ z‖) ?_
      filter_upwards [ae_stoppedValue_mem_extBoundary hD hx] with ω hω
      exact Finset.single_le_sum (fun z _ ↦ norm_nonneg (φ z)) (by rwa [← Finset.mem_coe, hB])
    · have hae : (fun ω ↦
          φ (stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω)) =ᵐ[srwLaw d x]
          fun _ ↦ φ x := by
        filter_upwards [ae_apply_zero_srwLaw d x] with ω h0
        rw [stoppedValue_boxExitTime_of_notMem (h0.symm ▸ hx), h0]
      exact (integrable_const (φ x)).congr hae.symm

/-- For $d \ge 1$ and $x \notin D$, the walk exits $D$ at time $0$ almost surely under
`srwLaw d x`, so `dirichletSol d D φ x = φ x`. -/
theorem dirichletSol_of_notMem {d : ℕ} (hd : 1 ≤ d) {D : Set (Fin d → ℤ)}
    (φ : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} (hx : x ∉ D) :
    dirichletSol d D φ x = φ x := by
  have : NeZero d := ⟨by omega⟩
  rw [dirichletSol_def]
  have hae : (fun ω ↦
      φ (stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω)) =ᵐ[srwLaw d x]
      fun _ ↦ φ x := by
    filter_upwards [ae_apply_zero_srwLaw d x] with ω h0
    rw [stoppedValue_boxExitTime_of_notMem (h0.symm ▸ hx), h0]
  rw [integral_congr_ae hae, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- For $d \ge 1$, `dirichletSol d D φ` agrees with $\varphi$ at every point of `extBoundary D`. -/
theorem dirichletSol_eq_on_extBoundary {d : ℕ} (hd : 1 ≤ d) {D : Set (Fin d → ℤ)}
    (φ : (Fin d → ℤ) → ℝ) {x : Fin d → ℤ} (hx : x ∈ extBoundary D) :
    dirichletSol d D φ x = φ x := dirichletSol_of_notMem hd φ (mem_extBoundary.mp hx).1

/-- If $\varphi \ge 0$ everywhere on $\mathbb{Z}^d$, then `dirichletSol d D φ ≥ 0` everywhere. -/
theorem dirichletSol_nonneg_of_forall {d : ℕ} {D : Set (Fin d → ℤ)} {φ : (Fin d → ℤ) → ℝ}
    (hφ : ∀ z, 0 ≤ φ z) (x : Fin d → ℤ) : 0 ≤ dirichletSol d D φ x := by
  rw [dirichletSol_def]; exact integral_nonneg fun _ ↦ hφ _

/-- For $d \ge 1$ and finite $D \subseteq \mathbb{Z}^d$, if $\varphi \ge 0$ on `extBoundary D`,
then `dirichletSol d D φ x ≥ 0` for every $x \in \overline{D}$. -/
theorem dirichletSol_nonneg {d : ℕ} (hd : 1 ≤ d) {D : Set (Fin d → ℤ)} (hD : D.Finite)
    {φ : (Fin d → ℤ) → ℝ} (hφ : ∀ z ∈ extBoundary D, 0 ≤ φ z) {x : Fin d → ℤ}
    (hx : x ∈ latticeClosure D) :
    0 ≤ dirichletSol d D φ x := by
  have : NeZero d := ⟨by omega⟩
  rcases mem_latticeClosure.mp hx with hxD | hxB
  · rw [dirichletSol_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_stoppedValue_mem_extBoundary hD hxD] with ω hω
    exact hφ _ hω
  · rw [dirichletSol_eq_on_extBoundary hd φ hxB]; exact hφ x hxB

private lemma srwLaw_map_shift_eq_sum_neighborFinset (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (srwLaw d x).map (shift (Fin d → ℤ)) =
      (2 * (d : ℝ≥0∞))⁻¹ •
        ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, srwLaw d y := by
  have hshift1 : shift (Fin d → ℤ) = (shift (Fin d → ℤ))^[1] := rfl
  rw [srwLaw_eq_markovChainLaw, hshift1,
    Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) (latticeWalk d) 1,
    pow_one, Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), latticeWalk_eq_sum_neighborFinset d x,
    lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [lintegral_dirac' _ (Kernel.measurable_coe _ hs), Kernel.markovChainKernel_apply,
    srwLaw_eq_markovChainLaw]

/-- For $d \ge 1$ and finite $D \subseteq \mathbb{Z}^d$, the probabilistic Dirichlet representation
`dirichletSol d D φ` is discrete harmonic on $D$. -/
theorem isLatticeHarmonicOn_dirichletSol {d : ℕ} (hd : 1 ≤ d) {D : Set (Fin d → ℤ)}
    (hD : D.Finite) (φ : (Fin d → ℤ) → ℝ) :
    IsLatticeHarmonicOn D (dirichletSol d D φ) := by
  have : NeZero d := ⟨by omega⟩
  rw [isLatticeHarmonicOn_iff_sum_neighbors hd]
  intro x hx
  let g : (ℕ → Fin d → ℤ) → ℝ :=
    fun ω ↦ φ (stoppedValue (fun k (η : ℕ → Fin d → ℤ) ↦ η k) (boxExitTime D) ω)
  have hg_meas : Measurable g :=
    (Measurable.of_discrete (f := φ)).comp (measurable_stoppedValue_boxExitTime d D)
  have hae : g =ᵐ[srwLaw d x] fun ω ↦ g (shift (Fin d → ℤ) ω) := by
    filter_upwards [ae_apply_zero_srwLaw d x, ae_boxExitTime_lt_top_of_finite d hD x]
      with ω h0 hfin
    exact congrArg φ (stoppedValue_boxExitTime_eq_shift (h0.symm ▸ hx) hfin)
  rw [dirichletSol_def, integral_congr_ae hae,
    ← integral_map (measurable_shift (α := Fin d → ℤ)).aemeasurable hg_meas.aestronglyMeasurable,
    srwLaw_map_shift_eq_sum_neighborFinset d x, integral_smul_measure,
    integral_finsetSum_measure fun y _ ↦ integrable_stoppedValue_boxExitTime d hD φ y]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, one_div]
  rfl

/-! ### 2. Discrete Maximum Principle, Uniqueness on $\overline{D}$, and Boundary-Domain
Counterexample -/

private lemma latticeLaplacian_sub {d : ℕ} (f g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    latticeLaplacian (fun z ↦ f z - g z) x = latticeLaplacian f x - latticeLaplacian g x := by
  rw [latticeLaplacian_def, latticeLaplacian_def, latticeLaplacian_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma nonpos_on_latticeClosure_of_isLatticeHarmonicOn {d : ℕ} (hd : 1 ≤ d)
    {D : Set (Fin d → ℤ)} (hD : D.Finite) {u : (Fin d → ℤ) → ℝ}
    (hu : IsLatticeHarmonicOn D u) (hbdry : ∀ z ∈ extBoundary D, u z ≤ 0) :
    ∀ x ∈ latticeClosure D, u x ≤ 0 := by
  let C : Finset (Fin d → ℤ) := finsetClosure hD.toFinset
  have hC : (C : Set (Fin d → ℤ)) = latticeClosure D := by
    rw [coe_finsetClosure, hD.coe_toFinset]
  intro x hx
  have hxC : x ∈ C := by rwa [← Finset.mem_coe, hC]
  by_contra hpos; push Not at hpos
  obtain ⟨z₀, hz₀C, hz₀_max⟩ := Finset.exists_max_image C u ⟨x, hxC⟩
  let M : ℝ := u z₀
  have hM_pos : 0 < M := hpos.trans_le (hz₀_max x hxC)
  let S : Finset (Fin d → ℤ) := C.filter (fun z ↦ u z = M)
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨xStar, hxStarS, hxStar_coord⟩ :=
    Finset.exists_max_image S (fun z : Fin d → ℤ ↦ z i₀) ⟨z₀, Finset.mem_filter.mpr ⟨hz₀C, rfl⟩⟩
  obtain ⟨hxStarC, hxStar_eq⟩ := Finset.mem_filter.mp hxStarS
  by_cases hxStarD : xStar ∈ D
  · let yStar : Fin d → ℤ := xStar + latticeSignedBasis d (i₀, true)
    have hadj_yStar : (SimpleGraph.latticeGraph d).Adj xStar yStar := ⟨(i₀, true), rfl⟩
    have hyStar_mem : yStar ∈ (SimpleGraph.latticeGraph d).neighborFinset xStar :=
      ((SimpleGraph.latticeGraph d).mem_neighborFinset xStar yStar).mpr hadj_yStar
    have hnb_le (y : Fin d → ℤ)
        (hy : y ∈ (SimpleGraph.latticeGraph d).neighborFinset xStar) : u y ≤ M := by
      have hy_cl : y ∈ latticeClosure D := neighbor_mem_latticeClosure hxStarD
        (((SimpleGraph.latticeGraph d).mem_neighborFinset xStar y).mp hy)
      exact hz₀_max y (by rwa [← Finset.mem_coe, hC])
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
    have hmean := (isLatticeHarmonicOn_iff_sum_neighbors hd).mp hu xStar hxStarD
    have hsum_zero : ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset xStar, (M - u y) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.degree_latticeGraph, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, ← hxStar_eq,
        hmean, ← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul, sub_self]
    have hsub_le : M - u yStar ≤ 0 := by
      rw [← hsum_zero]
      exact Finset.single_le_sum (fun y hy ↦ sub_nonneg.mpr (hnb_le y hy)) hyStar_mem
    have hyStar_eq : u yStar = M := le_antisymm (hnb_le yStar hyStar_mem) (sub_nonpos.mp hsub_le)
    have hyStarC : yStar ∈ C := by
      rw [← Finset.mem_coe, hC]; exact neighbor_mem_latticeClosure hxStarD hadj_yStar
    have hcoord_le := hxStar_coord yStar (Finset.mem_filter.mpr ⟨hyStarC, hyStar_eq⟩)
    have hcoord_eq : yStar i₀ = xStar i₀ + 1 := by simp [yStar]
    omega
  · have hxStar_cl : xStar ∈ latticeClosure D := by rwa [← hC, Finset.mem_coe]
    linarith [hbdry xStar ((mem_latticeClosure.mp hxStar_cl).resolve_left hxStarD), hxStar_eq]

/-- **Discrete comparison principle on finite domains**: for $d \ge 1$ and finite
$D \subseteq \mathbb{Z}^d$, if $h_1, h_2$ are discrete harmonic on $D$ and $h_1 \le h_2$ on
`extBoundary D`, then $h_1 \le h_2$ on `latticeClosure D`. -/
theorem leOn_latticeClosure_of_isLatticeHarmonicOn {d : ℕ} (hd : 1 ≤ d)
    {D : Set (Fin d → ℤ)} (hD : D.Finite) {h₁ h₂ : (Fin d → ℤ) → ℝ}
    (hh₁ : IsLatticeHarmonicOn D h₁) (hh₂ : IsLatticeHarmonicOn D h₂)
    (hbdry : ∀ z ∈ extBoundary D, h₁ z ≤ h₂ z) :
    ∀ x ∈ latticeClosure D, h₁ x ≤ h₂ x := by
  have hdiff : IsLatticeHarmonicOn D (fun z ↦ h₁ z - h₂ z) := by
    rw [isLatticeHarmonicOn_iff] at hh₁ hh₂ ⊢
    intro z hz; rw [latticeLaplacian_sub, hh₁ z hz, hh₂ z hz, sub_zero]
  exact fun x hx ↦ sub_nonpos.mp (nonpos_on_latticeClosure_of_isLatticeHarmonicOn hd hD hdiff
    (fun z hz ↦ sub_nonpos.mpr (hbdry z hz)) x hx)

/-- **Uniqueness for the discrete Dirichlet problem on finite domains**: for $d \ge 1$ and finite
$D \subseteq \mathbb{Z}^d$, any two functions discrete harmonic on $D$ that agree on
`extBoundary D` agree everywhere on `latticeClosure D`. -/
theorem eqOn_latticeClosure_of_isLatticeHarmonicOn {d : ℕ} (hd : 1 ≤ d)
    {D : Set (Fin d → ℤ)} (hD : D.Finite) {h₁ h₂ : (Fin d → ℤ) → ℝ}
    (hh₁ : IsLatticeHarmonicOn D h₁) (hh₂ : IsLatticeHarmonicOn D h₂)
    (hbdry : ∀ z ∈ extBoundary D, h₁ z = h₂ z) :
    ∀ x ∈ latticeClosure D, h₁ x = h₂ x := fun x hx ↦
  le_antisymm
    (leOn_latticeClosure_of_isLatticeHarmonicOn hd hD hh₁ hh₂ (fun z hz ↦ (hbdry z hz).le) x hx)
    (leOn_latticeClosure_of_isLatticeHarmonicOn hd hD hh₂ hh₁ (fun z hz ↦ (hbdry z hz).ge) x hx)

/-- **Probabilistic Dirichlet existence and uniqueness on $\overline{D}$**: for $d \ge 1$,
$R \ge 1$, $D \subseteq B(x_0, R)$, and $\varphi \ge 0$ on $\partial D$, `dirichletSol d D φ` is
nonnegative on $\overline{D}$, discrete harmonic on $D$, equal to $\varphi$ on $\partial D$, and
unique on $\overline{D}$ among all discrete harmonic solutions matching $\varphi$ on $\partial D$.
-/
theorem dirichletSol_is_unique_solution {d : ℕ} (hd : 1 ≤ d) {x₀ : Fin d → ℤ} {R : ℝ}
    (hR : 1 ≤ R) {D : Set (Fin d → ℤ)} (hDB : D ⊆ (latticeBall x₀ R : Set (Fin d → ℤ)))
    {φ : (Fin d → ℤ) → ℝ} (hφ : ∀ z ∈ extBoundary D, 0 ≤ φ z) :
    (∀ x ∈ latticeClosure D, 0 ≤ dirichletSol d D φ x) ∧
      IsLatticeHarmonicOn D (dirichletSol d D φ) ∧
      (∀ z ∈ extBoundary D, dirichletSol d D φ z = φ z) ∧
      ∀ h' : (Fin d → ℤ) → ℝ, IsLatticeHarmonicOn D h' →
        (∀ z ∈ extBoundary D, h' z = φ z) →
        ∀ x ∈ latticeClosure D, h' x = dirichletSol d D φ x := by
  have hDB' : D ⊆ (intL1Ball x₀ ⌊R⌋₊ : Set (Fin d → ℤ)) := by
    rwa [latticeBall_def, ite_eq_left (zero_le_one.trans hR)] at hDB
  have hD : D.Finite := (intL1Ball x₀ ⌊R⌋₊).finite_toSet.subset hDB'
  have hh : IsLatticeHarmonicOn D (dirichletSol d D φ) := isLatticeHarmonicOn_dirichletSol hd hD φ
  have hbdry : ∀ z ∈ extBoundary D, dirichletSol d D φ z = φ z :=
    fun _ hz ↦ dirichletSol_eq_on_extBoundary hd φ hz
  exact ⟨fun _ hx ↦ dirichletSol_nonneg hd hD hφ hx, hh, hbdry,
    fun h' hh' h'bdry x hx ↦ eqOn_latticeClosure_of_isLatticeHarmonicOn hd hD hh' hh
      (fun z hz ↦ (h'bdry z hz).trans (hbdry z hz).symm) x hx⟩

/-- **Disproof of Dirichlet uniqueness on $\overline{B(x_0, R)}$ when
$\overline{D} \subsetneq \overline{B(x_0, R)}$**: whenever $d \ge 1$, $D \subseteq B(x_0, R)$, and
$\overline{D} \subsetneq \overline{B(x_0, R)}$, there exist two nonnegative functions on
$\overline{B(x_0, R)}$ that are discrete harmonic on $D$ and match $\varphi$ on $\partial D$, yet
disagree at some point of $\overline{B(x_0, R)}$. -/
theorem not_dirichlet_unique_on_ballClosure_of_ssubset {d : ℕ} (hd : 1 ≤ d)
    {x₀ : Fin d → ℤ} {R : ℝ} {D : Set (Fin d → ℤ)}
    (hDB : D ⊆ (latticeBall x₀ R : Set (Fin d → ℤ)))
    (hsub : latticeClosure D ⊂ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)))
    {φ : (Fin d → ℤ) → ℝ} (hφ : ∀ z ∈ extBoundary D, 0 ≤ φ z) :
    ¬ ∀ h₁ h₂ : (Fin d → ℤ) → ℝ,
        (∀ x ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h₁ x) →
        (∀ x ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h₂ x) →
        IsLatticeHarmonicOn D h₁ → IsLatticeHarmonicOn D h₂ →
        (∀ z ∈ extBoundary D, h₁ z = φ z) → (∀ z ∈ extBoundary D, h₂ z = φ z) →
        ∀ x ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), h₁ x = h₂ x := by
  classical
  intro hall
  have hD : D.Finite := (latticeBall x₀ R).finite_toSet.subset hDB
  let u := dirichletSol d D φ
  let h₁ : (Fin d → ℤ) → ℝ := fun x ↦ if x ∈ latticeClosure D then u x else 0
  let h₂ : (Fin d → ℤ) → ℝ := fun x ↦ if x ∈ latticeClosure D then u x else 1
  have hu_nn : ∀ x ∈ latticeClosure D, 0 ≤ u x := fun _ hx ↦ dirichletSol_nonneg hd hD hφ hx
  have hu_harm : IsLatticeHarmonicOn D u := isLatticeHarmonicOn_dirichletSol hd hD φ
  have hharm_ext (c : ℝ) :
      IsLatticeHarmonicOn D (fun x ↦ if x ∈ latticeClosure D then u x else c) := by
    rw [isLatticeHarmonicOn_iff] at hu_harm ⊢; intro x hx
    rw [latticeLaplacian_def, ← hu_harm x hx, latticeLaplacian_def]; congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hx_cl : x ∈ latticeClosure D := mem_latticeClosure.mpr (Or.inl hx)
    have hy_cl : y ∈ latticeClosure D := neighbor_mem_latticeClosure hx
      (((SimpleGraph.latticeGraph d).mem_neighborFinset x y).mp hy)
    rw [ite_eq_left hx_cl, ite_eq_left hy_cl]
  have hbdry_ext (c : ℝ) :
      ∀ z ∈ extBoundary D, (if z ∈ latticeClosure D then u z else c) = φ z := fun z hz ↦ by
    rw [ite_eq_left (mem_latticeClosure.mpr (Or.inr hz))]
    exact dirichletSol_eq_on_extBoundary hd φ hz
  obtain ⟨w, hwB, hw_notD⟩ := Set.exists_of_ssubset hsub
  have heq := hall h₁ h₂
    (fun x _ ↦ by dsimp only [h₁]; split_ifs with hx; exacts [hu_nn x hx, le_rfl])
    (fun x _ ↦ by dsimp only [h₂]; split_ifs with hx; exacts [hu_nn x hx, zero_le_one])
    (hharm_ext 0) (hharm_ext 1) (hbdry_ext 0) (hbdry_ext 1) w hwB
  dsimp only [h₁, h₂] at heq; rw [ite_eq_right hw_notD, ite_eq_right hw_notD] at heq
  exact zero_ne_one heq

/-- Concrete counterexample ($d = 1, x_0 = 0, R = 1, D = \emptyset \subsetneq B(0, 1)$) refuting
uniqueness on all of $\overline{B(x_0, R)}$ across domains $D \subsetneq B(x_0, R)$. -/
theorem not_forall_dirichlet_unique_on_ballClosure :
    ¬ ∀ (d : ℕ), 1 ≤ d → ∀ (x₀ : Fin d → ℤ) (R : ℝ), 1 ≤ R →
        ∀ D : Set (Fin d → ℤ), D ⊂ (latticeBall x₀ R : Set (Fin d → ℤ)) →
        ∀ φ : (Fin d → ℤ) → ℝ, (∀ z ∈ extBoundary D, 0 ≤ φ z) →
        ∀ h₁ h₂ : (Fin d → ℤ) → ℝ,
          (∀ x ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h₁ x) →
          (∀ x ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h₂ x) →
          IsLatticeHarmonicOn D h₁ → IsLatticeHarmonicOn D h₂ →
          (∀ z ∈ extBoundary D, h₁ z = φ z) → (∀ z ∈ extBoundary D, h₂ z = φ z) →
          ∀ x ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), h₁ x = h₂ x := by
  intro hall
  have h0_mem : (0 : Fin 1 → ℤ) ∈ (latticeBall (0 : Fin 1 → ℤ) 1 : Set (Fin 1 → ℤ)) :=
    Finset.mem_coe.mpr (self_mem_latticeBall 0 zero_le_one)
  have hcl_empty : latticeClosure (∅ : Set (Fin 1 → ℤ)) = ∅ := by
    ext y; simp [mem_latticeClosure, mem_extBoundary]
  have hsub : latticeClosure (∅ : Set (Fin 1 → ℤ)) ⊂
      latticeClosure (latticeBall (0 : Fin 1 → ℤ) 1 : Set (Fin 1 → ℤ)) := by
    rw [hcl_empty]; exact Set.empty_ssubset.mpr ⟨0, mem_latticeClosure.mpr (Or.inl h0_mem)⟩
  exact not_dirichlet_unique_on_ballClosure_of_ssubset le_rfl (Set.empty_subset _) hsub
    (φ := 0) (fun _ _ ↦ le_rfl)
    (hall 1 le_rfl 0 1 le_rfl ∅ (Set.empty_ssubset.mpr ⟨0, h0_mem⟩) 0 (fun _ _ ↦ le_rfl))

/-! ### 3. Balayage Formula on Lattice Balls -/

private lemma latticeClosure_mono {d : ℕ} {A B : Set (Fin d → ℤ)} (hAB : A ⊆ B) :
    latticeClosure A ⊆ latticeClosure B := fun _ hz ↦ by
  rcases mem_latticeClosure.mp hz with hzA | hzB
  · exact mem_latticeClosure.mpr (Or.inl (hAB hzA))
  · obtain ⟨_, _, huA, hadj⟩ := mem_extBoundary.mp hzB
    exact neighbor_mem_latticeClosure (hAB huA) hadj

private lemma killedGreen_potential_eq_of_vanish_outside {d : ℕ} (hd : 1 ≤ d)
    {B : Finset (Fin d → ℤ)} (hB : B.Nonempty) {u : (Fin d → ℤ) → ℝ} (hu_nn : ∀ z, 0 ≤ u z)
    (hu_out : ∀ z ∉ B, u z = 0) {x : Fin d → ℤ} (hx : x ∈ B) :
    u x = ∑ y ∈ B,
      killedGreen d (B : Set (Fin d → ℤ)) x y * latticeLaplacian u y := by
  classical
  have : NeZero d := ⟨by omega⟩
  let Bset : Set (Fin d → ℤ) := (B : Set (Fin d → ℤ))
  have hstep_one (y : Fin d → ℤ) (hy : y ∈ B) :
      latticeLaplacian u y = u y - ∑ z ∈ B, killedSrwProb d Bset 1 y z * u z := by
    rw [latticeLaplacian_eq_self_sub_avg hd]
    congr 1
    let N := (SimpleGraph.latticeGraph d).neighborFinset y
    have hsumB : ∑ z ∈ B, killedSrwProb d Bset 1 y z * u z =
        ∑ z ∈ B ∩ N, srwProb d 1 y z * u z := by
      rw [← Finset.sum_subset Finset.inter_subset_left]
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [killedSrwProb_one, ite_eq_left
          ⟨Finset.mem_coe.mpr hy, Finset.mem_coe.mpr (Finset.mem_inter.mp hz).1⟩]
      · intro z hzB hznot
        have hzN : z ∉ N := fun hN ↦ hznot (Finset.mem_inter.mpr ⟨hzB, hN⟩)
        have hnot_adj : ¬ (SimpleGraph.latticeGraph d).Adj y z := by
          rwa [← (SimpleGraph.latticeGraph d).mem_neighborFinset]
        rw [killedSrwProb_one, ite_eq_left ⟨Finset.mem_coe.mpr hy, Finset.mem_coe.mpr hzB⟩,
          srwProb_one, ite_eq_right hnot_adj, zero_mul]
    have hsumN : (1 / (2 * (d : ℝ))) * ∑ z ∈ N, u z =
        ∑ z ∈ B ∩ N, srwProb d 1 y z * u z := by
      rw [Finset.mul_sum, ← Finset.sum_subset Finset.inter_subset_right]
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [srwProb_one, ite_eq_left
          (((SimpleGraph.latticeGraph d).mem_neighborFinset y z).mp (Finset.mem_inter.mp hz).2)]
      · intro z hzN hznot
        rw [hu_out z (fun hB' ↦ hznot (Finset.mem_inter.mpr ⟨hB', hzN⟩)), mul_zero]
    rw [hsumB, hsumN]
  let P : ℕ → ℝ := fun k ↦ ∑ y ∈ B, killedSrwProb d Bset k x y * u y
  have hP0 : P 0 = u x := by
    dsimp only [P]
    rw [Finset.sum_eq_single x]
    · rw [killedSrwProb_zero, ite_eq_left ⟨Finset.mem_coe.mpr hx, rfl⟩, one_mul]
    · intro y _ hyx; rw [killedSrwProb_zero, ite_eq_right fun h ↦ hyx h.2.symm, zero_mul]
    · intro hnot; exact (hnot hx).elim
  have htele_step (k : ℕ) :
      ∑ y ∈ B, killedSrwProb d Bset k x y * latticeLaplacian u y = P k - P (k + 1) := by
    calc ∑ y ∈ B, killedSrwProb d Bset k x y * latticeLaplacian u y
        = ∑ y ∈ B, killedSrwProb d Bset k x y *
            (u y - ∑ z ∈ B, killedSrwProb d Bset 1 y z * u z) :=
          Finset.sum_congr rfl fun y hy ↦ by rw [hstep_one y hy]
      _ = P k - ∑ y ∈ B, ∑ z ∈ B,
            killedSrwProb d Bset k x y * (killedSrwProb d Bset 1 y z * u z) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; rfl
      _ = P k - ∑ z ∈ B,
            (∑ y ∈ B, killedSrwProb d Bset k x y * killedSrwProb d Bset 1 y z) * u z := by
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm
      _ = P k - P (k + 1) := by
          congr 1
          exact Finset.sum_congr rfl fun z _ ↦ by rw [← killedSrwProb_add_eq_sum d B k 1 x z]
  have hpartial (n : ℕ) :
      ∑ k ∈ Finset.range n, (∑ y ∈ B, killedSrwProb d Bset k x y * latticeLaplacian u y) =
        u x - P n := by
    simp_rw [htele_step]; rw [Finset.sum_range_sub', hP0]
  obtain ⟨C, _, c, hc_pos, htail⟩ := exists_geom_bound_lt_boxExitTime d B.finite_toSet
  let M : ℝ := B.sup' hB u
  obtain ⟨y₀, hy₀B⟩ := hB
  have hM_nn : 0 ≤ M := (hu_nn y₀).trans (Finset.le_sup' u hy₀B)
  have hP_nn (n : ℕ) : 0 ≤ P n :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (killedSrwProb_nonneg _ _ _ _ _) (hu_nn y)
  have hP_le (n : ℕ) : P n ≤ C * (Real.exp (-c)) ^ n * M := by
    calc P n ≤ ∑ y ∈ B, killedSrwProb d Bset n x y * M :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' u hy) (killedSrwProb_nonneg _ _ _ _ _)
      _ = (srwLaw d x).real {ω | (n : ℕ∞) < boxExitTime Bset ω} * M := by
          rw [← Finset.sum_mul, sum_killedSrwProb_eq_prob_lt_boxExitTime]
      _ ≤ (C * Real.exp (-c * (n : ℝ))) * M := mul_le_mul_of_nonneg_right (htail x n) hM_nn
      _ = C * (Real.exp (-c)) ^ n * M := by rw [← Real.exp_nat_mul]; ring_nf
  have hP_tend : Tendsto P atTop (nhds 0) := by
    have hgeom : Tendsto (fun n : ℕ ↦ C * (Real.exp (-c)) ^ n * M) atTop (nhds 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (by linarith))).const_mul C).mul_const M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom hP_nn hP_le
  have htend_lhs : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range n,
        ∑ y ∈ B, killedSrwProb d Bset k x y * latticeLaplacian u y)
      atTop (nhds (u x)) := by
    simp_rw [hpartial]; simpa only [sub_zero] using tendsto_const_nhds.sub hP_tend
  have hhas_rhs : HasSum
      (fun k : ℕ ↦ ∑ y ∈ B, killedSrwProb d Bset k x y * latticeLaplacian u y)
      (∑ y ∈ B, killedGreen d Bset x y * latticeLaplacian u y) :=
    hasSum_sum fun y _ ↦ by
      rw [killedGreen_def]
      exact (summable_killedSrwProb_of_finite d B.finite_toSet x y).hasSum.mul_right _
  exact tendsto_nhds_unique htend_lhs hhas_rhs.tendsto_sum_nat

/-- **Balayage formula (`Finset`, `⊆` version)**: for $d \ge 1$, $R \ge 1$, any finite subset
$A \subseteq B(x_0, R)$, and any function $h$ nonnegative on $\overline{B(x_0, R)}$ and discrete
harmonic on $B(x_0, R)$, there exists $f : \mathbb{Z}^d \to \mathbb{R}_+$ vanishing outside
`finsetIntBoundary A` such that $h(x) = \sum_{y \in \partial_i A} g_{B(x_0, R)}(x, y) f(y)$ for all
$x \in A$. -/
theorem exists_balayage_finset_of_subset {d : ℕ} (hd : 1 ≤ d) {x₀ : Fin d → ℤ} {R : ℝ}
    (hR : 1 ≤ R) {A : Finset (Fin d → ℤ)} (hA : A ⊆ latticeBall x₀ R)
    {h : (Fin d → ℤ) → ℝ}
    (h_nonneg : ∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h z)
    (hharm : IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h) :
    ∃ f : (Fin d → ℤ) → ℝ, (∀ y, 0 ≤ f y) ∧
      (∀ y ∉ finsetIntBoundary A, f y = 0) ∧
      ∀ x ∈ A, h x =
        ∑ y ∈ finsetIntBoundary A,
          killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x y * f y := by
  let B : Finset (Fin d → ℤ) := latticeBall x₀ R
  let Bset : Set (Fin d → ℤ) := (B : Set (Fin d → ℤ))
  let D : Finset (Fin d → ℤ) := B \ A
  let Dset : Set (Fin d → ℤ) := (D : Set (Fin d → ℤ))
  let φ : (Fin d → ℤ) → ℝ := fun z ↦ if z ∈ A then h z else 0
  let hA_fun : (Fin d → ℤ) → ℝ := dirichletSol d Dset φ
  have hφ_nn (z : Fin d → ℤ) : 0 ≤ φ z := by
    dsimp only [φ]; split_ifs with hz
    · exact h_nonneg z (mem_latticeClosure.mpr (Or.inl (Finset.mem_coe.mpr (hA hz))))
    · exact le_rfl
  have hhA_nn (z : Fin d → ℤ) : 0 ≤ hA_fun z := dirichletSol_nonneg_of_forall hφ_nn z
  have hhA_on_A {z : Fin d → ℤ} (hz : z ∈ A) : hA_fun z = h z := by
    have hz_notD : z ∉ Dset := by
      simp only [Dset, D, Finset.mem_coe, Finset.mem_sdiff, not_and, Classical.not_not]
      exact fun _ ↦ hz
    dsimp only [hA_fun]; rw [dirichletSol_of_notMem hd φ hz_notD]
    dsimp only [φ]; exact ite_eq_left hz
  have hhA_out_B {z : Fin d → ℤ} (hz : z ∉ B) : hA_fun z = 0 := by
    have hz_notA : z ∉ A := fun hzA ↦ hz (hA hzA)
    have hz_notD : z ∉ Dset := fun hzD ↦ hz (Finset.sdiff_subset (Finset.mem_coe.mp hzD))
    dsimp only [hA_fun]; rw [dirichletSol_of_notMem hd φ hz_notD]
    dsimp only [φ]; exact ite_eq_right hz_notA
  have hhA_harm : IsLatticeHarmonicOn Dset hA_fun :=
    isLatticeHarmonicOn_dirichletSol hd D.finite_toSet φ
  have hh_harm_D : IsLatticeHarmonicOn Dset h := isLatticeHarmonicOn_iff.mpr fun u hu ↦
    isLatticeHarmonicOn_iff.mp hharm u (Finset.coe_subset.mpr Finset.sdiff_subset hu)
  have hcl_sub : latticeClosure Dset ⊆ latticeClosure Bset :=
    latticeClosure_mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hhA_le_h : ∀ z ∈ latticeClosure Bset, hA_fun z ≤ h z := by
    have hle_Dcl : ∀ z ∈ latticeClosure Dset, hA_fun z ≤ h z :=
      leOn_latticeClosure_of_isLatticeHarmonicOn hd D.finite_toSet hhA_harm hh_harm_D
        (fun w hw ↦ by
          by_cases hwB : w ∈ B
          · have hwA : w ∈ A := by
              by_contra hw_notA
              exact (mem_extBoundary.mp hw).1
                (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hwB, hw_notA⟩))
            exact (hhA_on_A hwA).le
          · rw [hhA_out_B hwB]
            exact h_nonneg w (hcl_sub (mem_latticeClosure.mpr (Or.inr hw))))
    intro z hz
    by_cases hzB : z ∈ B
    · by_cases hzA : z ∈ A
      · exact (hhA_on_A hzA).le
      · exact hle_Dcl z (mem_latticeClosure.mpr (Or.inl
          (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hzB, hzA⟩))))
    · rw [hhA_out_B hzB]; exact h_nonneg z hz
  let f : (Fin d → ℤ) → ℝ := fun y ↦ if y ∈ B then latticeLaplacian hA_fun y else 0
  have hf_supp : ∀ y ∉ finsetIntBoundary A, f y = 0 := by
    intro y hy_not_int
    dsimp only [f]; split_ifs with hyB
    · by_cases hyA : y ∈ A
      · have hnb_in_A : ∀ z ∈ (SimpleGraph.latticeGraph d).neighborFinset y, z ∈ A := by
          intro z hz
          by_contra hz_notA
          exact hy_not_int (mem_finsetIntBoundary.mpr ⟨hyA, z, hz_notA,
            (((SimpleGraph.latticeGraph d).mem_neighborFinset y z).mp hz).symm⟩)
        rw [latticeLaplacian_def, ← isLatticeHarmonicOn_iff.mp hharm y (Finset.mem_coe.mpr hyB),
          latticeLaplacian_def]
        congr 1
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [hhA_on_A hyA, hhA_on_A (hnb_in_A z hz)]
      · exact isLatticeHarmonicOn_iff.mp hhA_harm y
          (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩))
    · rfl
  have hf_nn (y : Fin d → ℤ) : 0 ≤ f y := by
    by_cases hy_int : y ∈ finsetIntBoundary A
    · have hyA : y ∈ A := (mem_finsetIntBoundary.mp hy_int).1
      have hyB : y ∈ B := hA hyA
      dsimp only [f]
      rw [ite_eq_left hyB, latticeLaplacian_eq_self_sub_avg hd, hhA_on_A hyA,
        (isLatticeHarmonicOn_iff_sum_neighbors hd).mp hharm y (Finset.mem_coe.mpr hyB),
        ← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz ↦ sub_nonneg.mpr ?_)
      exact hhA_le_h z (neighbor_mem_latticeClosure (Finset.mem_coe.mpr hyB)
        (((SimpleGraph.latticeGraph d).mem_neighborFinset y z).mp hz))
    · rw [hf_supp y hy_int]
  refine ⟨f, hf_nn, hf_supp, fun x hxA ↦ ?_⟩
  have hxB : x ∈ B := hA hxA
  have hB_ne : B.Nonempty := latticeBall_nonempty x₀ (zero_le_one.trans hR)
  have hpot := killedGreen_potential_eq_of_vanish_outside hd hB_ne hhA_nn
    (fun _ hz ↦ hhA_out_B hz) hxB
  rw [← hhA_on_A hxA, hpot]
  have hsub_int : finsetIntBoundary A ⊆ B := fun y hy ↦ hA (mem_finsetIntBoundary.mp hy).1
  rw [← Finset.sum_subset hsub_int]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    dsimp only [f]; rw [ite_eq_left (hsub_int hy)]
  · intro y hyB hy_not_int
    have hf0 := hf_supp y hy_not_int
    dsimp only [f] at hf0; rw [ite_eq_left hyB] at hf0; rw [hf0, mul_zero]

/-- **Balayage formula (`Finset`, `⊂` version)**: for $d \ge 1$, $R \ge 1$,
$A \subsetneq B(x_0, R)$, and $h \ge 0$ on $\overline{B(x_0, R)}$ discrete harmonic on $B(x_0, R)$,
there exists $f$ nonnegative on `finsetIntBoundary A` and vanishing outside `finsetIntBoundary A`
such that $h(x) = \sum_{y \in \partial_i A} g_{B(x_0, R)}(x, y) f(y)$ for all $x \in A$. -/
theorem exists_balayage_finset {d : ℕ} (hd : 1 ≤ d) {x₀ : Fin d → ℤ} {R : ℝ} (hR : 1 ≤ R)
    {A : Finset (Fin d → ℤ)} (hA : A ⊂ latticeBall x₀ R) {h : (Fin d → ℤ) → ℝ}
    (h_nonneg : ∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h z)
    (hharm : IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h) :
    ∃ f : (Fin d → ℤ) → ℝ, (∀ y ∈ finsetIntBoundary A, 0 ≤ f y) ∧
      (∀ y ∉ finsetIntBoundary A, f y = 0) ∧ ∀ x ∈ A, h x =
        ∑ y ∈ finsetIntBoundary A,
          killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x y * f y := by
  obtain ⟨f, hf_nn, hf_supp, hrep⟩ :=
    exists_balayage_finset_of_subset hd hR hA.subset h_nonneg hharm
  exact ⟨f, fun y _ ↦ hf_nn y, hf_supp, hrep⟩

/-- **Balayage formula (`Set` version)**: for $d \ge 1$, $R \ge 1$, $A \subsetneq B(x_0, R)$, and
$h \ge 0$ on $\overline{B(x_0, R)}$ discrete harmonic on $B(x_0, R)$, there exists $f$ nonnegative
on `intBoundary A` and vanishing outside `intBoundary A` such that
$h(x) = \sum'_{y : \partial_i A} g_{B(x_0, R)}(x, y) f(y)$ for all $x \in A$. -/
theorem exists_balayage {d : ℕ} (hd : 1 ≤ d) {x₀ : Fin d → ℤ} {R : ℝ} (hR : 1 ≤ R)
    {A : Set (Fin d → ℤ)} (hA : A ⊂ (latticeBall x₀ R : Set (Fin d → ℤ))) {h : (Fin d → ℤ) → ℝ}
    (h_nonneg : ∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h z)
    (hharm : IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h) :
    ∃ f : (Fin d → ℤ) → ℝ, (∀ y ∈ intBoundary A, 0 ≤ f y) ∧ (∀ y ∉ intBoundary A, f y = 0) ∧
      ∀ x ∈ A, h x = ∑' y : intBoundary A,
        killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x y.1 * f y.1 := by
  have hAfin : A.Finite := (latticeBall x₀ R).finite_toSet.subset hA.subset
  let A' : Finset (Fin d → ℤ) := hAfin.toFinset
  have hA'_coe : (A' : Set (Fin d → ℤ)) = A := hAfin.coe_toFinset
  have hA'_ssub : A' ⊂ latticeBall x₀ R := by rw [← Finset.coe_ssubset, hA'_coe]; exact hA
  have hbdry_coe : (finsetIntBoundary A' : Set (Fin d → ℤ)) = intBoundary A := by
    rw [coe_finsetIntBoundary, hA'_coe]
  obtain ⟨f, hf_nn, hf_supp, hrep⟩ := exists_balayage_finset hd hR hA'_ssub h_nonneg hharm
  refine ⟨f, fun y hy ↦ hf_nn y (by rwa [← Finset.mem_coe, hbdry_coe]),
    fun y hy ↦ hf_supp y (by rwa [← Finset.mem_coe, hbdry_coe]), fun x hx ↦ ?_⟩
  have hx' : x ∈ A' := by rwa [← Finset.mem_coe, hA'_coe]
  let e : ↥(finsetIntBoundary A') ≃ ↥(intBoundary A) :=
    Equiv.subtypeEquivRight fun y ↦ by rw [← Finset.mem_coe, hbdry_coe]
  rw [hrep x hx', ← Finset.tsum_subtype (finsetIntBoundary A')
    (fun y ↦ killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x y * f y)]
  exact e.tsum_eq (fun y : intBoundary A ↦
    killedGreen d (latticeBall x₀ R : Set (Fin d → ℤ)) x y.1 * f y.1)

/-! ### 4. Intended-Domain Non-Vacuity Witness on $\mathbb{Z}^2$ -/

/-- **Two-dimensional intended-domain Balayage witness**: on $\mathbb{Z}^2$ (`Fin 2 → ℤ`) with
$x_0 = 0$, $R = 2$, $A = B(0, 1) \subsetneq B(0, 2)$, and $h(x) = x_0 + 4$, all hypotheses of the
Balayage formula hold jointly ($h \ge 0$ on $\overline{B(0, 2)}$, $\Delta h = 0$ on $B(0, 2)$,
$h(0) = 4 > 0$), yielding a strictly positive interior-boundary Balayage density on $\partial_i A$.
-/
theorem balayage_two_witness :
    let A := latticeBall (0 : Fin 2 → ℤ) 1
    let B := latticeBall (0 : Fin 2 → ℤ) 2
    let h : (Fin 2 → ℤ) → ℝ := fun x ↦ (x 0 : ℝ) + 4
    A ⊂ B ∧ (∀ z ∈ latticeClosure (B : Set (Fin 2 → ℤ)), 0 ≤ h z) ∧
      IsLatticeHarmonicOn (B : Set (Fin 2 → ℤ)) h ∧ h 0 = 4 ∧
      ∃ f : (Fin 2 → ℤ) → ℝ, (∀ y ∈ finsetIntBoundary A, 0 ≤ f y) ∧
        (∀ y ∉ finsetIntBoundary A, f y = 0) ∧ (∃ y ∈ finsetIntBoundary A, 0 < f y) ∧
        ∀ x ∈ A, h x = ∑ y ∈ finsetIntBoundary A,
          killedGreen 2 (B : Set (Fin 2 → ℤ)) x y * f y := by
  dsimp only
  let A := latticeBall (0 : Fin 2 → ℤ) 1; let B := latticeBall (0 : Fin 2 → ℤ) 2
  let h : (Fin 2 → ℤ) → ℝ := fun x ↦ (x 0 : ℝ) + 4
  have hssub : A ⊂ B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨latticeBall_mono 0 (by norm_num), fun heq ↦ ?_⟩
    let w : Fin 2 → ℤ := Pi.single 0 2
    have hw_dist : intL1Dist w 0 = 2 := by
      rw [intL1Dist_def, sub_zero, intL1Norm_def, Fin.sum_univ_two]; rfl
    have hwB : w ∈ B := by rw [mem_latticeBall, hw_dist]; norm_num
    have hwA : w ∉ A := by rw [mem_latticeBall, hw_dist]; norm_num
    exact hwA (heq ▸ hwB)
  have h_nn : ∀ z ∈ latticeClosure (B : Set (Fin 2 → ℤ)), 0 ≤ h z := by
    intro z hz
    have hdist_le : intL1Dist z 0 ≤ 3 := by
      rcases mem_latticeClosure.mp hz with hzB | hz_bdry
      · have hle2 : intL1Dist z 0 ≤ 2 := by
          exact_mod_cast mem_latticeBall.mp (Finset.mem_coe.mp hzB)
        omega
      · obtain ⟨_, u, huB, hadj⟩ := mem_extBoundary.mp hz_bdry
        have hu2 : intL1Dist u 0 ≤ 2 := by
          exact_mod_cast mem_latticeBall.mp (Finset.mem_coe.mp huB)
        have hzu : intL1Dist z u = 1 := by
          rw [← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
            ← latticeGraph_eq_intLatticeGraph]
          exact hadj.symm
        have htri := intL1Dist_triangle z u 0; omega
    have hz0_abs : (z 0).natAbs ≤ 3 := by
      rw [intL1Dist_def, sub_zero, intL1Norm_def, Fin.sum_univ_two] at hdist_le; omega
    have hz0_real : (-3 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast (by omega : (-3 : ℤ) ≤ z 0)
    dsimp only [h]; linarith
  have hharm : IsLatticeHarmonicOn (B : Set (Fin 2 → ℤ)) h := by
    rw [isLatticeHarmonicOn_iff]; intro x _
    rw [latticeLaplacian_def, SimpleGraph.neighborFinset_latticeGraph,
      Finset.sum_image fun p _ q _ hpq ↦ latticeSignedBasis_injective 2 (add_left_cancel hpq)]
    have hsum0 : ∑ p : Fin 2 × Bool, (h x - h (x + latticeSignedBasis 2 p)) = 0 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Fintype.sum_bool, latticeSignedBasis_true, latticeSignedBasis_false]; dsimp only [h]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.single_apply, Int.cast_add, Int.cast_neg,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
      split_ifs <;> ring
    rw [hsum0, mul_zero]
  have hh0 : h 0 = 4 := by dsimp only [h]; simp
  obtain ⟨f, hf_nn, hf_supp, hrep⟩ :=
    exists_balayage_finset (by omega) (by norm_num) hssub h_nn hharm
  have hex_pos : ∃ y ∈ finsetIntBoundary A, 0 < f y := by
    by_contra hall_le; push Not at hall_le
    have h0_mem : (0 : Fin 2 → ℤ) ∈ A := self_mem_latticeBall 0 zero_le_one
    have hzero_sum :
        ∑ y ∈ finsetIntBoundary A, killedGreen 2 (B : Set (Fin 2 → ℤ)) 0 y * f y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by rw [le_antisymm (hall_le y hy) (hf_nn y hy), mul_zero]
    linarith [hrep 0 h0_mem, hh0, hzero_sum]
  exact ⟨hssub, h_nn, hharm, hh0, f, hf_nn, hf_supp, hex_pos, hrep⟩

end Papers.arxiv_2201_11947
end
end

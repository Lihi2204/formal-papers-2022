module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcui Zhao, Lidong Wang, Nan Wang,
   "Devaney Chaos on a Set-valued Map and Its Inverse Limit", arXiv:2210.13719,
   https://arxiv.org/abs/2210.13719, DOI: https://doi.org/10.1016/j.chaos.2023.113454. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.SetValued.SawtoothSeparation
public import Papers.arxiv_2210_13719.Preliminaries

/-!
# Periodic Points and Transitivity on Set-Valued Maps and Their Inverse Limits

This module formalizes Section 3 (*Periodic points and transitivity*, lines 204–256) of
`arXiv:2210.13719v1`:

1. **Periodic orbits, fixed points, and minimal period (`\label{defin4}`, lines 205–209)**:
   `SetValuedMap.IsPeriodicOrbit`, `SetValuedMap.periodicPts`, `SetValuedMap.minimalPeriod`,
   fixed-point characterizations (`Papers.arxiv_2210_13719.exists_isPeriodicOrbitWith_one_iff`,
   `Papers.arxiv_2210_13719.mem_apply_of_minimalPeriod_eq_one`), and an explicit example
   confirming line 209's observation that an orbit returning to `x₀` at time `j ≥ 1` need not be a
   periodic orbit (`Papers.arxiv_2210_13719.exists_isOrbit_return_not_isPeriodicOrbit`).
2. **Lemma 3.2 (`\label{lem1}`, lines 210–212)**: sharp forward inclusion
   $P(\sigma|_{\varprojlim F}) \subseteq \varprojlim(F|_{P(F)})$
   (`Papers.arxiv_2210_13719.lem1_periodicPts_shift_subset`), exact single-valued equality when
   every fiber is a singleton
   (`Papers.arxiv_2210_13719.lem1_periodicPts_shift_eq_of_subsingleton`), and a compact-metric
   counterexample (`Papers.arxiv_2210_13719.lem1_counterexample_reverse_inclusion`) on
   `X₂ = ({0, 1} : Set ℝ)` satisfying all standing assumptions (`IsSetValuedDynamicalSystem`)
   where $\varprojlim(F|_{P(F)}) \not\subseteq P(\sigma)$.
3. **Theorem 3.3 (`\label{thmpero}`, lines 215–228)**:
   - Part (1) counterexample (`Papers.arxiv_2210_13719.thmpero_part1_counterexample`) on the
     compact metric space `X₂ = ({0, 1} : Set ℝ)` with a continuous surjective set-valued dynamical
     system `G` satisfying $\overline{P(G)} = X$ yet $\overline{P(\sigma)} \neq \varprojlim G$, plus
     the sharp single-valued Block theorem repair
     (`Papers.arxiv_2210_13719.thmpero_part1_of_singleton`).
   - Part (2) (`Papers.arxiv_2210_13719.thmpero_part2`): under $F(X) = X$, $\overline{P(\sigma)} =
     \varprojlim F$ implies $\overline{P(F)} = X$.
4. **Theorem 3.4 (`\label{thm3}`, lines 235–242)**: $\overline{P(F)} = X \iff
   \overline{P(F^{-1})} = X$ (`Papers.arxiv_2210_13719.thm3_closure_periodicPts_iff_inv` and
   `Papers.arxiv_2210_13719.thm3_dense_periodicPts_iff_inv`).
5. **Definition 3.5 & Theorem 3.6 (`\label{defin3}`, lines 244–252)**:
   surjective descent of transitivity from $\varprojlim F$ to $F$
   (`Papers.arxiv_2210_13719.thmtran`).
6. **Example (`\label{exatran}`, lines 254–256)**: analysis of the paper's map $F(0) = \{0, 1\}$,
   $F(1) = \{0\}$ on `X₂ = ({0, 1} : Set ℝ)` — proving that $F$ is indeed transitive, that the
   singleton cylinder $\mathcal{U} = \{(0, 1, 0, 1, \dots)\}$ is not open in $\varprojlim F$, and
   that $\varprojlim F$ is in fact positively topologically transitive and positively Devaney
   chaotic under $\sigma$ (`Papers.arxiv_2210_13719.exatran_paperMap_analysis`), together with the
   repaired compact-metric counterexample on `[0, 1]`
   (`Papers.arxiv_2210_13719.exatran_repaired_counterexample`) showing the converse of Theorem 3.6
   fails.

## Main declarations

- `Papers.arxiv_2210_13719.exists_isPeriodicOrbitWith_one_iff`,
  `Papers.arxiv_2210_13719.mem_apply_of_minimalPeriod_eq_one`,
  `Papers.arxiv_2210_13719.exists_isOrbit_return_not_isPeriodicOrbit`: fixed points and
  non-periodic return orbits.
- `Papers.arxiv_2210_13719.lem1_periodicPts_shift_subset`,
  `Papers.arxiv_2210_13719.lem1_periodicPts_shift_eq_of_subsingleton`,
  `Papers.arxiv_2210_13719.lem1_counterexample_reverse_inclusion`: Lemma 3.2
  repair and counterexample.
- `Papers.arxiv_2210_13719.thmpero_part1_counterexample`,
  `Papers.arxiv_2210_13719.thmpero_part1_of_singleton`,
  `Papers.arxiv_2210_13719.thmpero_part2`: Theorem 3.3.
- `Papers.arxiv_2210_13719.thm3_dense_periodicPts_iff_inv`,
  `Papers.arxiv_2210_13719.thm3_closure_periodicPts_iff_inv`: Theorem 3.4.
- `Papers.arxiv_2210_13719.thmtran`: Theorem 3.6.
- `Papers.arxiv_2210_13719.TwoPointSpace`, `Papers.arxiv_2210_13719.exatranMap`,
  `Papers.arxiv_2210_13719.exatran_paperMap_analysis`,
  `Papers.arxiv_2210_13719.exatran_repaired_counterexample`: Example `\label{exatran}` analysis
  and `[0, 1]` repair.

## Source correspondence

- `bjourdoc.tex` (Section 3, lines 204–256):
  - `\label{defin4}` (lines 205–209): `SetValuedMap.IsPeriodicOrbit`, `SetValuedMap.periodicPts`,
    `SetValuedMap.minimalPeriod`, `Papers.arxiv_2210_13719.exists_isPeriodicOrbitWith_one_iff`,
    `Papers.arxiv_2210_13719.mem_apply_of_minimalPeriod_eq_one`,
    `Papers.arxiv_2210_13719.exists_isOrbit_return_not_isPeriodicOrbit`.
  - `\label{lem1}` (lines 210–212): `Papers.arxiv_2210_13719.lem1_periodicPts_shift_subset`,
    `Papers.arxiv_2210_13719.lem1_periodicPts_shift_eq_of_subsingleton`,
    `Papers.arxiv_2210_13719.lem1_counterexample_reverse_inclusion`.
  - `\label{thmpero}` (lines 215–228): `Papers.arxiv_2210_13719.thmpero_part1_counterexample`,
    `Papers.arxiv_2210_13719.thmpero_part1_of_singleton`,
    `Papers.arxiv_2210_13719.thmpero_part2`.
  - `\label{thm3}` (lines 235–242): `Papers.arxiv_2210_13719.thm3_dense_periodicPts_iff_inv`,
    `Papers.arxiv_2210_13719.thm3_closure_periodicPts_iff_inv`.
  - `\label{defin3}` (lines 244–246): `SetValuedMap.IsTransitive`.
  - `\label{thmtran}` (lines 247–252): `Papers.arxiv_2210_13719.thmtran`.
  - `\label{exatran}` (lines 254–256): `Papers.arxiv_2210_13719.exatranMap`,
    `Papers.arxiv_2210_13719.exatran_paperMap_analysis`,
    `Papers.arxiv_2210_13719.exatran_repaired_counterexample`.

## Formalization Notes

Three statement/example discrepancies in Section 3 of `arXiv:2210.13719v1` are documented in
`README.md#formalization-notes` with standing-assumption-compliant counterexamples and sharp
repairs:
- Lemma 3.2: reverse inclusion $\varprojlim(F|_{P(F)}) \subseteq P(\sigma)$ fails
  (`lem1_counterexample_reverse_inclusion`); forward inclusion holds unconditionally
  (`lem1_periodicPts_shift_subset`).
- Theorem 3.3(1): $\overline{P(F)} = X$ does not imply
  $\overline{P(\sigma)} = \varprojlim F$ (`thmpero_part1_counterexample`); holds for single-valued
  surjective continuous maps (`thmpero_part1_of_singleton`).
- Example `\label{exatran}`: for $F(0)=\{0, 1\}, F(1)=\{0\}$ on $\{0, 1\}$, the infinite cylinder
  $\{0\}\times\{1\}\times\{0\}\times\cdots$ is not open and $\varprojlim F$ is actually transitive
  (`exatran_paperMap_analysis`); the converse of Theorem 3.6 is refuted on $[0, 1]$ by
  `exatran_repaired_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13719

open SetValuedMap Filter Topology
open Set hiding image

/-! ### Canonical two-point compact metric space `{0, 1} ⊆ ℝ` -/

/-- The compact metric space `({0, 1} : Set ℝ)` of diameter `1` used in finite examples of
`arXiv:2210.13719v1`. -/
abbrev TwoPointSpace : Type := ({(0 : ℝ), 1} : Set ℝ)

/-- Point `0` in `Papers.arxiv_2210_13719.TwoPointSpace`. -/
def twoPtZero : TwoPointSpace := ⟨0, Or.inl rfl⟩

/-- Point `1` in `Papers.arxiv_2210_13719.TwoPointSpace`. -/
def twoPtOne : TwoPointSpace := ⟨1, Or.inr rfl⟩

@[simp] lemma coe_twoPtZero : (twoPtZero : ℝ) = 0 := rfl
@[simp] lemma coe_twoPtOne : (twoPtOne : ℝ) = 1 := rfl

lemma twoPtZero_ne_twoPtOne : twoPtZero ≠ twoPtOne := by
  intro h
  have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at h01

lemma twoPointSpace_dichotomy (x : TwoPointSpace) : x = twoPtZero ∨ x = twoPtOne := by
  rcases x with ⟨v, hv⟩
  rcases hv with hv0 | hv1
  · left; ext; exact hv0
  · right; ext; exact Set.mem_singleton_iff.mp hv1

scoped instance instCompactSpaceTwoPointSpace : CompactSpace TwoPointSpace :=
  isCompact_iff_compactSpace.mp ((Set.finite_singleton (1 : ℝ)).insert 0).isCompact

scoped instance instDiscreteTopologyTwoPointSpace : DiscreteTopology TwoPointSpace := by
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  have heq : s = (⋃ x ∈ s, ({x} : Set TwoPointSpace)) := by ext y; simp
  rw [heq]
  refine isOpen_biUnion fun x _ ↦ ?_
  rcases twoPointSpace_dichotomy x with rfl | rfl
  · have hball : ({twoPtZero} : Set TwoPointSpace) = Metric.ball twoPtZero (1 / 2) := by
      ext y
      rcases twoPointSpace_dichotomy y with rfl | rfl
      · simp [Metric.mem_ball]
      · simp [Metric.mem_ball, Subtype.dist_eq, twoPtZero_ne_twoPtOne.symm]; norm_num
    rw [hball]
    exact Metric.isOpen_ball
  · have hball : ({twoPtOne} : Set TwoPointSpace) = Metric.ball twoPtOne (1 / 2) := by
      ext y
      rcases twoPointSpace_dichotomy y with rfl | rfl
      · simp [Metric.mem_ball, Subtype.dist_eq, twoPtZero_ne_twoPtOne]; norm_num
      · simp [Metric.mem_ball]
    rw [hball]
    exact Metric.isOpen_ball

lemma isSetValuedDynamicalSystem_twoPointSpace {F : TwoPointSpace → Set TwoPointSpace}
    (hne : ∀ x : TwoPointSpace, (F x).Nonempty) :
    IsSetValuedDynamicalSystem F :=
  ⟨hne, fun _ ↦ isClosed_discrete _,
    upperHemicontinuous_iff_forall_isOpen.mpr fun x _ _ hFV ↦
      Filter.eventually_of_mem ((isOpen_discrete {x}).mem_nhds rfl) fun t ht ↦ by
        rw [Set.mem_singleton_iff.mp ht]; exact hFV⟩

lemma isLowerSemicontinuous_twoPointSpace (F : TwoPointSpace → Set TwoPointSpace) :
    LowerHemicontinuous F := by
  rw [lowerHemicontinuous_iff]
  intro x
  rw [lowerHemicontinuousAt_iff]
  rintro _ _ ⟨y, hyF, hyV⟩
  exact Filter.eventually_of_mem ((isOpen_discrete {x}).mem_nhds rfl) fun t ht ↦ by
    rw [Set.mem_singleton_iff.mp ht]
    exact ⟨y, hyF, hyV⟩

/-! ### Definition 3.1: fixed points and returning non-periodic orbits -/

/-- Fixed-point characterization (`\label{defin4}`, line 206): `x ∈ F x` (`x` is a fixed point of
`F`) if and only if `x` admits a `1`-periodic orbit starting at `x`, which forces
`0 < minimalPeriod F x`. -/
theorem exists_isPeriodicOrbitWith_one_iff {X : Type*} {F : X → Set X} {x : X} :
    (∃ s : ℕ → X, s 0 = x ∧ IsPeriodicOrbitWith F 1 s) ↔ x ∈ F x := by
  constructor
  · rintro ⟨s, hs0, _, hstep, hper⟩
    have h1 : s 1 = s 0 := by simpa using hper 0
    have hmem := hstep 0
    rwa [h1, hs0] at hmem
  · intro hxx
    exact ⟨fun _ ↦ x, rfl, le_rfl, fun _ ↦ hxx, fun _ ↦ rfl⟩

/-- If `SetValuedMap.minimalPeriod F x = 1`, then `x ∈ F x`. -/
theorem mem_apply_of_minimalPeriod_eq_one {X : Type*} {F : X → Set X} {x : X}
    (h1 : minimalPeriod F x = 1) : x ∈ F x := by
  have hx : x ∈ periodicPts F := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  obtain ⟨s, hs0, hper⟩ := exists_isPeriodicOrbitWith_minimalPeriod hx
  rw [h1] at hper
  exact exists_isPeriodicOrbitWith_one_iff.mp ⟨s, hs0, hper⟩

/-- On `TwoPointSpace`, there exists a set-valued dynamical system `F` and an orbit `s` of
`twoPtZero` satisfying `s 2 = s 0 = twoPtZero` that is nevertheless not a periodic orbit. -/
theorem exists_isOrbit_return_not_isPeriodicOrbit :
    let F : TwoPointSpace → Set TwoPointSpace := fun _ ↦ Set.univ
    ∃ s : ℕ → TwoPointSpace,
      IsSetValuedDynamicalSystem F ∧
      IsOrbit F twoPtZero s ∧
      s 2 = twoPtZero ∧
      ¬ IsPeriodicOrbit F s := by
  intro F
  let s : ℕ → TwoPointSpace := fun n ↦ if n = 0 ∨ n = 2 then twoPtZero else twoPtOne
  refine ⟨s, isSetValuedDynamicalSystem_twoPointSpace fun _ ↦ ⟨twoPtZero, Set.mem_univ _⟩,
    ⟨by simp [s], fun _ ↦ Set.mem_univ _⟩, by simp [s], ?_⟩
  rintro ⟨m, hm, _, hper⟩
  have hval := hper 2
  have hnot : ¬ (2 + m = 0 ∨ 2 + m = 2) := by omega
  have hlhs : s (2 + m) = twoPtOne := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hrhs : s 2 = twoPtZero := by simp [s]
  rw [hlhs, hrhs] at hval
  exact twoPtZero_ne_twoPtOne hval.symm

/-! ### Lemma 3.2: sharp inclusion, single-valued equality, and counterexample -/

/-- Repaired forward inclusion (`\label{lem1}`, lines 210–212): for every set-valued map
`F : X → Set X`, $P(\sigma|_{\varprojlim F}) \subseteq \varprojlim(F|_{P(F)})$. -/
theorem lem1_periodicPts_shift_subset {X : Type*} (F : X → Set X) :
    InverseLimit.val '' Function.periodicPts (shift F) ⊆
      inverseLimitSet (restrictCodomain F (periodicPts F)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact periodicPts_shift_subset_inverseLimit_restrict hx

/-- Single-valued specialization: when `F(z) = {f(z)}` is single-valued, equality
holds: $P(\sigma|_{\varprojlim F}) = \varprojlim(F|_{P(F)})$. -/
theorem lem1_periodicPts_shift_eq_of_subsingleton {X : Type*} (f : X → X) :
    InverseLimit.val '' Function.periodicPts (shift (fun z ↦ {f z})) =
      inverseLimitSet (restrictCodomain (fun z ↦ {f z}) (periodicPts (fun z ↦ {f z}))) := by
  refine Set.Subset.antisymm (lem1_periodicPts_shift_subset _) fun seq hseq ↦ ?_
  have hcoh : ∀ i : ℕ, seq i = f (seq (i + 1)) := fun i ↦ Set.mem_singleton_iff.mp (hseq i).1
  have hiter_back : ∀ k i : ℕ, f^[k] (seq (i + k)) = seq i := fun k ↦ by
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [← Nat.add_assoc, Function.iterate_succ_apply, ← hcoh (i + k), ih i]
  have hper_seq : ∀ j : ℕ, seq j ∈ Function.periodicPts f := fun j ↦ by
    have hp := (hseq j).2
    rwa [periodicPts_singleton_eq] at hp
  obtain ⟨m, hm, hfp0⟩ := Function.mem_periodicPts.mp (hper_seq 0)
  have hfix0 : f^[m] (seq 0) = seq 0 := hfp0.eq
  have hseqm_eq : seq m = seq 0 := by
    obtain ⟨k₀, hk₀, hfp_m⟩ := Function.mem_periodicPts.mp (hper_seq m)
    have hk_fix : f^[k₀ * m] (seq m) = seq m := by
      rw [Nat.mul_comm]
      exact (hfp_m.const_mul m).eq
    have hstep_m : f^[m] (seq m) = seq 0 := by simpa using hiter_back m 0
    have hpow0 : ∀ r : ℕ, 1 ≤ r → f^[r * m] (seq m) = seq 0 := fun r hr ↦ by
      induction r, hr using Nat.le_induction with
      | base => simpa using hstep_m
      | succ r _ ih =>
        rw [Nat.succ_mul, Nat.add_comm _ m, Function.iterate_add_apply, ih, hfix0]
    exact hk_fix.symm.trans (hpow0 k₀ hk₀)
  have hinj_on : ∀ i : ℕ, seq (i + m) = seq i := fun i ↦ by
    obtain ⟨m₁, hm₁, hfp₁⟩ := Function.mem_periodicPts.mp (hper_seq (i + m))
    obtain ⟨m₂, hm₂, hfp₂⟩ := Function.mem_periodicPts.mp (hper_seq i)
    let M : ℕ := (i + 1) * m₁ * m₂
    have hge : i ≤ M := by
      have hpos : 1 ≤ m₁ * m₂ := Nat.mul_pos hm₁ hm₂
      calc
        i ≤ i + 1 := Nat.le_succ i
        _ ≤ (i + 1) * (m₁ * m₂) := Nat.le_mul_of_pos_right (i + 1) hpos
        _ = M := by dsimp [M]; ring
    have hfix₁ : f^[M] (seq (i + m)) = seq (i + m) := by
      have hmul : M = m₁ * ((i + 1) * m₂) := by dsimp [M]; ring
      rw [hmul, Nat.mul_comm]
      exact (hfp₁.const_mul ((i + 1) * m₂)).eq
    have hfix₂ : f^[M] (seq i) = seq i := by
      have hmul : M = m₂ * ((i + 1) * m₁) := by dsimp [M]; ring
      rw [hmul, Nat.mul_comm]
      exact (hfp₂.const_mul ((i + 1) * m₁)).eq
    calc
      seq (i + m) = f^[M] (seq (i + m)) := hfix₁.symm
      _ = f^[M - i] (f^[i] (seq (i + m))) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
      _ = f^[M - i] (seq m) := by rw [Nat.add_comm i m, hiter_back i m]
      _ = f^[M - i] (seq 0) := by rw [hseqm_eq]
      _ = f^[M - i] (f^[i] (seq i)) := by
            have hseqi : f^[i] (seq i) = seq 0 := by simpa using hiter_back i 0
            rw [hseqi]
      _ = f^[M] (seq i) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
      _ = seq i := hfix₂
  let x : InverseLimit (fun z ↦ {f z}) := ⟨seq, fun i ↦ (hseq i).1⟩
  refine ⟨x, Function.mem_periodicPts.mpr ⟨m, hm, ?_⟩, rfl⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  apply InverseLimit.ext
  intro i
  rw [shift_iterate_apply]
  exact hinj_on i

/-- Counterexample to the reverse inclusion $\varprojlim(F|_{P(F)}) \subseteq P(\sigma)$
(`\label{lem1}`, lines 210–212) on the compact metric space `TwoPointSpace = ({0, 1} : Set ℝ)`:
for $F(x) = \{0, 1\}$, `F` satisfies all standing hypotheses (`IsSetValuedDynamicalSystem F`,
continuous and surjective), yet
$(1, 0, 0, \dots) \in \varprojlim(F|_{P(F)}) \setminus P(\sigma|_{\varprojlim F})$. -/
theorem lem1_counterexample_reverse_inclusion :
    let F : TwoPointSpace → Set TwoPointSpace := fun _ ↦ Set.univ
    IsSetValuedDynamicalSystem F ∧
      LowerHemicontinuous F ∧
      image F Set.univ = Set.univ ∧
      ∃ x : InverseLimit F,
        x.val ∈ inverseLimitSet (restrictCodomain F (periodicPts F)) ∧
        x ∉ Function.periodicPts (shift F) := by
  intro F
  refine ⟨isSetValuedDynamicalSystem_twoPointSpace fun _ ↦ ⟨twoPtZero, Set.mem_univ _⟩,
    isLowerSemicontinuous_twoPointSpace F,
    Set.eq_univ_of_forall fun y ↦ mem_image_iff.mpr ⟨twoPtZero, Set.mem_univ _, Set.mem_univ y⟩,
    ?_⟩
  let seq : ℕ → TwoPointSpace := fun i ↦ if i = 0 then twoPtOne else twoPtZero
  let x : InverseLimit F := ⟨seq, fun _ ↦ Set.mem_univ _⟩
  have hper : ∀ z : TwoPointSpace, z ∈ periodicPts F := fun z ↦
    ⟨fun _ ↦ z, rfl, 1, le_rfl, fun _ ↦ Set.mem_univ _, fun _ ↦ rfl⟩
  refine ⟨x, fun i ↦ ⟨Set.mem_univ _, hper _⟩, fun hperx ↦ ?_⟩
  obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hperx
  have h0 := congrArg (fun w : InverseLimit F ↦ w 0) hfp.eq
  simp only [shift_iterate_apply, zero_add] at h0
  have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hxm : x m = twoPtZero := by simp [x, seq, hm_ne]
  have hx0 : x 0 = twoPtOne := by simp [x, seq]
  rw [hxm, hx0] at h0
  exact twoPtZero_ne_twoPtOne h0

/-! ### Theorem 3.3: Part (1) counterexample & repair, and Part (2) -/

/-- Counterexample to `\label{thmpero}`(1) (line 217) on the compact metric space
`TwoPointSpace = ({0, 1} : Set ℝ)`: $G(0) = \{0, 1\}$, $G(1) = \{1\}$ satisfies all standing
hypotheses (`IsSetValuedDynamicalSystem G`, lower semicontinuous, $G(X) = X$) and $\overline{P(G)}
= X$, yet $\overline{P(\sigma|_{\varprojlim G})} \neq \varprojlim G$. -/
theorem thmpero_part1_counterexample :
    let G : TwoPointSpace → Set TwoPointSpace :=
      fun x ↦ if x = twoPtZero then Set.univ else {twoPtOne}
    IsSetValuedDynamicalSystem G ∧
      LowerHemicontinuous G ∧
      image G Set.univ = Set.univ ∧
      closure (periodicPts G) = Set.univ ∧
      closure (Function.periodicPts (shift G)) ≠ Set.univ := by
  intro G
  have hne : ∀ x : TwoPointSpace, (G x).Nonempty := fun x ↦ by
    dsimp [G]
    split_ifs
    · exact ⟨twoPtZero, Set.mem_univ _⟩
    · exact ⟨twoPtOne, rfl⟩
  refine ⟨isSetValuedDynamicalSystem_twoPointSpace hne,
    isLowerSemicontinuous_twoPointSpace G,
    Set.eq_univ_of_forall fun y ↦ mem_image_iff.mpr ⟨twoPtZero, Set.mem_univ _, by simp [G]⟩,
    ?_, ?_⟩
  · have hall : periodicPts G = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      refine ⟨fun _ ↦ x, rfl, 1, le_rfl, fun _ ↦ ?_, fun _ ↦ rfl⟩
      rcases twoPointSpace_dichotomy x with rfl | rfl <;>
        simp [G, twoPtZero_ne_twoPtOne.symm]
    rw [hall, closure_univ]
  · intro hcl
    have hdense : Dense (Function.periodicPts (shift G)) := dense_iff_closure_eq.mpr hcl
    let U : Set (InverseLimit G) := { y : InverseLimit G | y 0 = twoPtOne ∧ y 1 = twoPtZero }
    have hUopen : IsOpen U := by
      have heq : U = (InverseLimit.proj (F := G) 0 ⁻¹' {twoPtOne}) ∩
          (InverseLimit.proj (F := G) 1 ⁻¹' {twoPtZero}) := by ext y; simp [U]
      rw [heq]
      exact ((isOpen_discrete _).preimage (InverseLimit.continuous_proj G 0)).inter
        ((isOpen_discrete _).preimage (InverseLimit.continuous_proj G 1))
    let pseq : ℕ → TwoPointSpace := fun i ↦ if i = 0 then twoPtOne else twoPtZero
    have hpcoh : ∀ i : ℕ, pseq i ∈ G (pseq (i + 1)) := fun i ↦ by
      simp [pseq, G]
    have hUne : U.Nonempty := ⟨⟨pseq, hpcoh⟩, ⟨rfl, rfl⟩⟩
    obtain ⟨y, ⟨hy0, hy1⟩, hy_per⟩ := hdense.inter_open_nonempty U hUopen hUne
    have htail : ∀ k : ℕ, 1 ≤ k → y k = twoPtZero := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => exact hy1
      | succ k _ ih =>
        have hmem := y.coherent k
        rw [ih] at hmem
        rcases twoPointSpace_dichotomy (y (k + 1)) with h0 | h1
        · exact h0
        · exfalso
          rw [h1] at hmem
          simp [G, twoPtZero_ne_twoPtOne.symm, twoPtZero_ne_twoPtOne] at hmem
    obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hy_per
    have h0 := congrArg (fun z : InverseLimit G ↦ z 0) hfp.eq
    simp only [shift_iterate_apply, zero_add] at h0
    rw [htail m hm, hy0] at h0
    exact twoPtZero_ne_twoPtOne h0

/-- Block's theorem for single-valued continuous maps (`\label{thmpero}`(1), repaired): if
`f : X → X` is continuous on `X` with `closure (Function.periodicPts f) = Set.univ`, then
`closure (Function.periodicPts (shift (fun x ↦ {f x}))) = Set.univ`. -/
theorem thmpero_part1_of_singleton {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf_cont : Continuous f)
    (hdense : closure (Function.periodicPts f) = Set.univ) :
    closure (Function.periodicPts (shift (fun x ↦ {f x}))) = Set.univ := by
  rw [← dense_iff_closure_eq] at hdense ⊢
  rw [dense_iff_inter_open]
  intro U hUo ⟨x₀, hx₀U⟩
  let F : X → Set X := fun x ↦ {f x}
  rw [(InverseLimit.isEmbedding_val F).isInducing.isOpen_iff] at hUo
  obtain ⟨W, hWo, rfl⟩ := hUo
  rw [isOpen_pi_iff] at hWo
  obtain ⟨J, V, hVo, hsubW⟩ := hWo x₀.val hx₀U
  let N : ℕ := J.sup id
  have hiter_eq : ∀ y : InverseLimit F, ∀ k ≤ N, y k = f^[N - k] (y N) := fun y k hk ↦ by
    have hstep : ∀ m j : ℕ, f^[m] (y (j + m)) = y j := fun m ↦ by
      induction m with
      | zero => intro j; simp
      | succ m ih =>
        intro j
        have hcoh : y (j + m) = f (y (j + m + 1)) := Set.mem_singleton_iff.mp (y.coherent (j + m))
        rw [← Nat.add_assoc, Function.iterate_succ_apply, ← hcoh, ih j]
    have hN : k + (N - k) = N := Nat.add_sub_cancel' hk
    simpa [hN] using (hstep (N - k) k).symm
  let W_N : Set X := ⋂ i ∈ J, (f^[N - i]) ⁻¹' V i
  have hWN_open : IsOpen W_N :=
    isOpen_biInter_finset fun i hi ↦ (hVo i hi).1.preimage (hf_cont.iterate (N - i))
  have hx₀_WN : x₀ N ∈ W_N := Set.mem_iInter₂.mpr fun i hi ↦ by
    have hiN : i ≤ N := Finset.le_sup (f := id) hi
    change f^[N - i] (x₀ N) ∈ V i
    rw [← hiter_eq x₀ i hiN]
    exact (hVo i hi).2
  obtain ⟨p, hp_WN, hp_per⟩ := hdense.inter_open_nonempty W_N hWN_open ⟨x₀ N, hx₀_WN⟩
  obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hp_per
  let cyc : ℕ → X := fun j ↦ f^[(m - (j + m - N % m) % m) % m] p
  have hcyc_coh : ∀ j : ℕ, cyc j ∈ F (cyc (j + 1)) := fun j ↦ by
    dsimp only [cyc, F]
    rw [Set.mem_singleton_iff, ← Function.iterate_succ_apply' f]
    let a : ℕ := (j + m - N % m) % m
    have ha_def : (j + m - N % m) % m = a := rfl
    have ha_lt : a < m := Nat.mod_lt _ hm
    have hsucc_mod : (j + 1 + m - N % m) % m = (a + 1) % m := by
      have hltN : N % m < m := Nat.mod_lt N hm
      have heq : j + 1 + m - N % m = (j + m - N % m) + 1 := by omega
      rw [heq, Nat.add_mod, Nat.add_mod a 1 m, ha_def, Nat.mod_eq_of_lt ha_lt]
    rw [ha_def, hsucc_mod]
    rcases Nat.eq_or_lt_of_le hm with rfl | h1m
    · simp only [Nat.mod_one, Nat.sub_zero, Function.iterate_zero, Function.iterate_one, id_eq]
      exact (by simpa using hfp.eq.symm)
    · by_cases ha0 : a = 0
      · rw [ha0]
        simp only [Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt h1m,
          Function.iterate_zero, id_eq]
        have hm1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1]
        have hidx : (m - 1) + 1 = m := by omega
        exact (hidx ▸ hfp.eq).symm
      · have hpos_a : 0 < a := Nat.pos_of_ne_zero ha0
        have hma : (m - a) % m = m - a := Nat.mod_eq_of_lt (by omega)
        rw [hma]
        by_cases halast : a + 1 = m
        · rw [halast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
          exact congrArg (fun k ↦ f^[k] p) (by omega)
        · have halt1 : a + 1 < m := by omega
          rw [Nat.mod_eq_of_lt halt1, Nat.mod_eq_of_lt (by omega : m - (a + 1) < m)]
          exact congrArg (fun k ↦ f^[k] p) (by omega)
  let y : InverseLimit F := ⟨cyc, hcyc_coh⟩
  have hyN : y N = p := by
    change f^[(m - (N + m - N % m) % m) % m] p = p
    have hltN : N % m < m := Nat.mod_lt N hm
    have hmod0 : (N + m - N % m) % m = 0 := by
      have hdiv := (Nat.div_add_mod N m).symm
      have heq : N + m - N % m = m * (N / m) + m := by
        calc
          N + m - N % m = (m * (N / m) + N % m) + m - N % m := by rw [← hdiv]
          _ = m * (N / m) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mul_mod_right]
    rw [hmod0, Nat.sub_zero, Nat.mod_self]
    rfl
  have hyU : y.val ∈ W := hsubW fun i hi ↦ by
    have hiN : i ≤ N := Finset.le_sup (f := id) hi
    have hmem := Set.mem_iInter₂.mp hp_WN i hi
    change y i ∈ V i
    rw [hiter_eq y i hiN, hyN]
    exact hmem
  have hy_per : y ∈ Function.periodicPts (shift F) := by
    refine Function.mem_periodicPts.mpr ⟨m, hm, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    apply InverseLimit.ext
    intro j
    rw [shift_iterate_apply]
    change cyc (j + m) = cyc j
    dsimp only [cyc]
    have hltN : N % m < m := Nat.mod_lt N hm
    have heq : j + m + m - N % m = (j + m - N % m) + m := by omega
    rw [heq, Nat.add_mod_right]
  exact ⟨y, hyU, hy_per⟩

/-- Surjective periodic-density descent (`\label{thmpero}`(2), lines 219–220): if $F(X) = X$ and
$\overline{P(\sigma|_{\varprojlim F})} = \varprojlim F$, then $\overline{P(F)} = X$. -/
theorem thmpero_part2 {X : Type*} [TopologicalSpace X] {F : X → Set X}
    (hsurj : image F Set.univ = Set.univ)
    (hdense : closure (Function.periodicPts (shift F)) = Set.univ) :
    closure (periodicPts F) = Set.univ := by
  rw [← dense_iff_closure_eq] at hdense ⊢
  exact dense_periodicPts_of_dense_periodicPts_shift hsurj hdense

/-! ### Theorem 3.4: periodic points of `F` and `F⁻¹` -/

/-- Closure equivalence of periodic points of `F` and `F⁻¹` (`\label{thm3}`, lines 235–237):
$\overline{P(F)} = X \iff \overline{P(F^{-1})} = X$. -/
theorem thm3_closure_periodicPts_iff_inv {X : Type*} [TopologicalSpace X] (F : X → Set X) :
    closure (periodicPts F) = Set.univ ↔ closure (periodicPts (inv F)) = Set.univ := by
  rw [closure_periodicPts_inv]

/-- Density equivalence of periodic points of `F` and `F⁻¹` (`\label{thm3}`, lines 235–237):
`Dense (periodicPts F) ↔ Dense (periodicPts (inv F))`. -/
theorem thm3_dense_periodicPts_iff_inv {X : Type*} [TopologicalSpace X] (F : X → Set X) :
    Dense (periodicPts F) ↔ Dense (periodicPts (inv F)) :=
  dense_periodicPts_inv_iff F

/-! ### Theorem 3.6 and Example `\label{exatran}` -/

/-- Surjective transitivity descent (`\label{thmtran}`, lines 247–252): for any set-valued
dynamical system $(X, F)$ with $F(X) = X$, if $\varprojlim F$ is positively topologically
transitive via $\sigma$, then $F$ is transitive. -/
theorem thmtran {X : Type*} [TopologicalSpace X] {F : X → Set X}
    (hF : IsSetValuedDynamicalSystem F)
    (hsurj : image F Set.univ = Set.univ)
    (hshift : Dynamics.IsPositivelyTransitive (shift F)) :
    IsTransitive F :=
  isTransitive_of_isPositivelyTransitive_shift hF.nonempty_apply hsurj hshift

/-- The map $F : \{0, 1\} \to 2^{\{0, 1\}}$ from Example `\label{exatran}` (lines 254–256) and
Section 5's final example (lines 434–440): $F(0) = \{0, 1\}$ and $F(1) = \{0\}$. -/
noncomputable def exatranMap (x : TwoPointSpace) : Set TwoPointSpace :=
  if x = twoPtZero then Set.univ else {twoPtZero}

@[simp]
lemma exatranMap_zero : exatranMap twoPtZero = Set.univ := by
  simp [exatranMap]

@[simp]
lemma exatranMap_one : exatranMap twoPtOne = {twoPtZero} := by
  simp [exatranMap, twoPtZero_ne_twoPtOne.symm]

/-- Analysis of the paper's finite map `Papers.arxiv_2210_13719.exatranMap` in Example
`\label{exatran}` (lines 254–256) and the final example of Section 5 (lines 434–440):
1. `exatranMap` is a continuous surjective set-valued dynamical system on `TwoPointSpace`, is
   transitive, and has `periodicPts exatranMap = Set.univ`.
2. The alternating sequence $u = (0, 1, 0, 1, \dots) \in \varprojlim F$ has non-open singleton
   $\mathcal{U} = \{u\}$ in $\varprojlim F$.
3. Contrary to lines 255–256 and 438, $\sigma : \varprojlim F \to \varprojlim F$ **is** positively
   topologically transitive and positively Devaney chaotic on $\varprojlim F$. -/
theorem exatran_paperMap_analysis :
    IsSetValuedDynamicalSystem exatranMap ∧
      LowerHemicontinuous exatranMap ∧
      image exatranMap Set.univ = Set.univ ∧
      IsTransitive exatranMap ∧
      periodicPts exatranMap = Set.univ ∧
      (∃ u : InverseLimit exatranMap,
        (∀ i : ℕ, u i = if Even i then twoPtZero else twoPtOne) ∧
        ¬ IsOpen ({u} : Set (InverseLimit exatranMap))) ∧
      Dynamics.IsPositivelyTransitive (shift exatranMap) ∧
      Dynamics.IsPositivelyDevaneyChaotic (shift exatranMap) := by
  have hne : ∀ x : TwoPointSpace, (exatranMap x).Nonempty := fun x ↦ by
    rcases twoPointSpace_dichotomy x with rfl | rfl <;> simp
  have hsys : IsSetValuedDynamicalSystem exatranMap := isSetValuedDynamicalSystem_twoPointSpace hne
  have hlsc := isLowerSemicontinuous_twoPointSpace exatranMap
  have hsurj : image exatranMap Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ mem_image_iff.mpr ⟨twoPtZero, Set.mem_univ _, by simp⟩
  have htr_F : IsTransitive exatranMap := by
    intro U V _ ⟨u, hu⟩ _ ⟨v, hv⟩
    rcases twoPointSpace_dichotomy u with rfl | rfl
    · refine ⟨1, le_rfl, twoPtZero, hu,
        fun i ↦ if i = 0 then twoPtZero else if i = 1 then v else twoPtZero,
        ⟨rfl, fun i ↦ ?_⟩, by simp [hv]⟩
      rcases i with _ | _ | i
      · simp
      · dsimp only
        rcases twoPointSpace_dichotomy v with rfl | rfl <;> simp
      · simp
    · refine ⟨2, by decide, twoPtOne, hu,
        fun i ↦ if i = 0 then twoPtOne else if i = 1 then twoPtZero
          else if i = 2 then v else twoPtZero,
        ⟨rfl, fun i ↦ ?_⟩, by simp [hv]⟩
      rcases i with _ | _ | _ | i
      · simp
      · simp
      · dsimp only
        rcases twoPointSpace_dichotomy v with rfl | rfl <;> simp
      · simp
  have hper_F : periodicPts exatranMap = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    rcases twoPointSpace_dichotomy x with rfl | rfl
    · exact ⟨fun _ ↦ twoPtZero, rfl, 1, le_rfl, fun _ ↦ by simp, fun _ ↦ rfl⟩
    · refine ⟨fun i ↦ if Even i then twoPtOne else twoPtZero, by simp, 2, by decide,
        fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        by_cases he : Even i
        · have hne1 : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using he
          simp [he, hne1]
        · have he1 : Even (i + 1) := by rwa [Nat.even_add_one]
          simp [he, he1]
      · dsimp only
        have hpar : Even (i + 2) ↔ Even i := by simp [Nat.even_add]
        by_cases he : Even i <;> simp [he, hpar.mpr, hpar]
  have hu_alt : ∃ u : InverseLimit exatranMap,
      (∀ i : ℕ, u i = if Even i then twoPtZero else twoPtOne) ∧
      ¬ IsOpen ({u} : Set (InverseLimit exatranMap)) := by
    let useq : ℕ → TwoPointSpace := fun i ↦ if Even i then twoPtZero else twoPtOne
    have hucoh : ∀ i : ℕ, useq i ∈ exatranMap (useq (i + 1)) := fun i ↦ by
      dsimp only [useq]
      by_cases he : Even i
      · have hne1 : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using he
        simp [he, hne1]
      · have he1 : Even (i + 1) := by rwa [Nat.even_add_one]
        simp [he, he1]
    let u : InverseLimit exatranMap := ⟨useq, hucoh⟩
    refine ⟨u, fun _ ↦ rfl, fun hopen ↦ ?_⟩
    rw [(InverseLimit.isEmbedding_val exatranMap).isInducing.isOpen_iff] at hopen
    obtain ⟨W, hWo, hW_pre⟩ := hopen
    have huW : u.val ∈ W := by
      have : u ∈ InverseLimit.val ⁻¹' W := by rw [hW_pre]; rfl
      exact this
    rw [isOpen_pi_iff] at hWo
    obtain ⟨J, V, hVo, hsubW⟩ := hWo u.val huW
    let N : ℕ := 2 * (J.sup id + 1)
    let wseq : ℕ → TwoPointSpace := fun i ↦ if i < N then useq i else twoPtZero
    have hwcoh : ∀ i : ℕ, wseq i ∈ exatranMap (wseq (i + 1)) := fun i ↦ by
      by_cases hi1 : i + 1 < N
      · have hi : i < N := Nat.lt_of_succ_lt hi1
        dsimp only [wseq]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h)]
        exact hucoh i
      · by_cases hi : i < N
        · dsimp only [wseq]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hi1), exatranMap_zero]
          exact Set.mem_univ _
        · dsimp only [wseq]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hi1), exatranMap_zero]
          exact Set.mem_univ _
    let w : InverseLimit exatranMap := ⟨wseq, hwcoh⟩
    have hwW : w.val ∈ W := hsubW fun i hi ↦ by
      have hiN : i < N := by
        have hle : i ≤ J.sup id := Finset.le_sup (f := id) hi
        dsimp only [N]
        omega
      change wseq i ∈ V i
      dsimp only [wseq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiN h)]
      exact (hVo i hi).2
    have hwu : w = u := by
      have hmem : w ∈ ({u} : Set (InverseLimit exatranMap)) := by rw [← hW_pre]; exact hwW
      exact Set.mem_singleton_iff.mp hmem
    have hval := congrArg (fun z : InverseLimit exatranMap ↦ z (N + 1)) hwu
    have hodd : ¬ Even (N + 1) := by
      rw [Nat.even_add_one, not_not]
      exact ⟨J.sup id + 1, by dsimp only [N]; ring⟩
    have hwl : w (N + 1) = twoPtZero := by
      change wseq (N + 1) = twoPtZero
      dsimp only [wseq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hur : u (N + 1) = twoPtOne := by
      change useq (N + 1) = twoPtOne
      simp [useq, hodd]
    rw [hwl, hur] at hval
    exact twoPtZero_ne_twoPtOne hval
  have hcoh_iff : ∀ s : ℕ → TwoPointSpace,
      (∀ i : ℕ, s i ∈ exatranMap (s (i + 1))) ↔
        ∀ i : ℕ, s (i + 1) = twoPtOne → s i = twoPtZero := fun s ↦ by
    constructor
    · intro hs i h1
      have hmem := hs i
      rw [h1, exatranMap_one, Set.mem_singleton_iff] at hmem
      exact hmem
    · intro hs i
      rcases twoPointSpace_dichotomy (s (i + 1)) with h0 | h1
      · rw [h0, exatranMap_zero]; exact Set.mem_univ _
      · rw [h1, exatranMap_one, Set.mem_singleton_iff]; exact hs i h1
  have htr_shift : Dynamics.IsPositivelyTransitive (shift exatranMap) := by
    intro U V hUo ⟨x₀, hx₀U⟩ hVo ⟨y₀, hy₀V⟩
    rw [(InverseLimit.isEmbedding_val exatranMap).isInducing.isOpen_iff] at hUo hVo
    obtain ⟨WU, hWUo, rfl⟩ := hUo
    obtain ⟨WV, hWVo, rfl⟩ := hVo
    rw [isOpen_pi_iff] at hWUo hWVo
    obtain ⟨JU, VU, hVUo, hsubU⟩ := hWUo x₀.val hx₀U
    obtain ⟨JV, VV, hVVo, hsubV⟩ := hWVo y₀.val hy₀V
    let N : ℕ := JU.sup id + 2
    have hN_pos : 1 ≤ N := by dsimp only [N]; omega
    let zseq : ℕ → TwoPointSpace := fun i ↦
      if i ≤ JU.sup id then x₀ i else if i = JU.sup id + 1 then twoPtZero else y₀ (i - N)
    have hzcoh : ∀ i : ℕ, zseq i ∈ exatranMap (zseq (i + 1)) := by
      rw [hcoh_iff]
      intro i h1
      by_cases hi1 : i + 1 ≤ JU.sup id
      · have hi : i ≤ JU.sup id := Nat.le_of_succ_le hi1
        dsimp only [zseq] at h1 ⊢
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h)] at h1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
        exact (hcoh_iff x₀.val).mp x₀.coherent i h1
      · by_cases hi_eq : i + 1 = JU.sup id + 1
        · exfalso
          dsimp only [zseq] at h1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
            ite_eq_left_iff.mpr (fun h ↦ absurd hi_eq h)] at h1
          exact twoPtZero_ne_twoPtOne h1
        · by_cases hi_prev : i = JU.sup id + 1
          · dsimp only [zseq]
            have hnot : ¬ (i ≤ JU.sup id) := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
              ite_eq_left_iff.mpr (fun h ↦ absurd hi_prev h)]
          · have hi_gt : JU.sup id + 1 < i := by omega
            have hnot0 : ¬ (i ≤ JU.sup id) := by omega
            have hnot1 : ¬ (i + 1 ≤ JU.sup id) := by omega
            have hneq1 : i + 1 ≠ JU.sup id + 1 := by omega
            dsimp only [zseq] at h1 ⊢
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hneq1),
              show i + 1 - N = (i - N) + 1 by dsimp only [N]; omega] at h1
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hi_prev)]
            exact (hcoh_iff y₀.val).mp y₀.coherent (i - N) h1
    let z : InverseLimit exatranMap := ⟨zseq, hzcoh⟩
    have hzU : z.val ∈ WU := hsubU fun i hi ↦ by
      have hle : i ≤ JU.sup id := Finset.le_sup (f := id) hi
      change zseq i ∈ VU i
      dsimp only [zseq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
      exact (hVUo i hi).2
    have hshiftV : ((shift exatranMap)^[N] z).val ∈ WV := hsubV fun j hj ↦ by
      change (shift exatranMap)^[N] z j ∈ VV j
      rw [shift_iterate_apply]
      change zseq (j + N) ∈ VV j
      have hnot0 : ¬ (j + N ≤ JU.sup id) := by dsimp only [N]; omega
      have hneq1 : j + N ≠ JU.sup id + 1 := by dsimp only [N]; omega
      dsimp only [zseq]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hneq1), Nat.add_sub_cancel]
      exact (hVVo j hj).2
    exact ⟨N, hN_pos, (shift exatranMap)^[N] z, ⟨z, hzU, rfl⟩, hshiftV⟩
  have hdense_shift : Dense (Function.periodicPts (shift exatranMap)) := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x₀, hx₀U⟩
    rw [(InverseLimit.isEmbedding_val exatranMap).isInducing.isOpen_iff] at hUo
    obtain ⟨WU, hWUo, rfl⟩ := hUo
    rw [isOpen_pi_iff] at hWUo
    obtain ⟨JU, VU, hVUo, hsubU⟩ := hWUo x₀.val hx₀U
    let P : ℕ := JU.sup id + 3
    have hP_pos : 1 ≤ P := by dsimp only [P]; omega
    let pseq : ℕ → TwoPointSpace := fun i ↦
      if i % P ≤ JU.sup id then x₀ (i % P) else twoPtZero
    have hpcoh : ∀ i : ℕ, pseq i ∈ exatranMap (pseq (i + 1)) := by
      rw [hcoh_iff]
      intro i h1
      dsimp only [pseq] at h1 ⊢
      by_cases hle1 : (i + 1) % P ≤ JU.sup id
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle1 h)] at h1
        have hltP : i % P < P := Nat.mod_lt i hP_pos
        by_cases hlast : i % P + 1 = P
        · have hnot_le : ¬ (i % P ≤ JU.sup id) := by
            have hP_def : P = JU.sup id + 3 := rfl
            omega
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le
        · have hmod_succ : (i + 1) % P = i % P + 1 := by
            have hone : 1 % P = 1 := Nat.mod_eq_of_lt (by dsimp only [P]; omega)
            rw [Nat.add_mod, hone, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_succ] at hle1 h1
          have hle0 : i % P ≤ JU.sup id := Nat.le_of_succ_le hle1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle0 h)]
          exact (hcoh_iff x₀.val).mp x₀.coherent (i % P) h1
      · exfalso
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle1)] at h1
        exact twoPtZero_ne_twoPtOne h1
    let p : InverseLimit exatranMap := ⟨pseq, hpcoh⟩
    have hpU : p.val ∈ WU := hsubU fun j hj ↦ by
      have hj_le : j ≤ JU.sup id := Finset.le_sup (f := id) hj
      have hj_lt : j < P := by dsimp only [P]; omega
      change pseq j ∈ VU j
      dsimp only [pseq]
      rw [Nat.mod_eq_of_lt hj_lt, ite_eq_left_iff.mpr (fun h ↦ absurd hj_le h)]
      exact (hVUo j hj).2
    have hp_per : p ∈ Function.periodicPts (shift exatranMap) := by
      refine Function.mem_periodicPts.mpr ⟨P, hP_pos, ?_⟩
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      apply InverseLimit.ext
      intro i
      rw [shift_iterate_apply]
      change pseq (i + P) = pseq i
      dsimp only [pseq]
      rw [Nat.add_mod_right]
    exact ⟨p, hpU, hp_per⟩
  have hinf_inv : Infinite (InverseLimit exatranMap) := by
    let eseq : ℕ → ℕ → TwoPointSpace := fun k i ↦
      if i = 2 * k + 1 then twoPtOne else twoPtZero
    have hecoh : ∀ k i : ℕ, eseq k i ∈ exatranMap (eseq k (i + 1)) := fun k ↦ by
      rw [hcoh_iff]
      intro i h1
      dsimp only [eseq] at h1 ⊢
      by_cases heq : i + 1 = 2 * k + 1
      · have hne_i : i ≠ 2 * k + 1 := by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_i
      · exfalso
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)] at h1
        exact twoPtZero_ne_twoPtOne h1
    let e : ℕ → InverseLimit exatranMap := fun k ↦ ⟨eseq k, hecoh k⟩
    refine Infinite.of_injective e fun k₁ k₂ hk ↦ ?_
    have hval := congrArg (fun z : InverseLimit exatranMap ↦ z (2 * k₁ + 1)) hk
    dsimp only [e, eseq] at hval
    simp only [↓reduceIte] at hval
    by_contra hne_k
    have hne2 : 2 * k₁ + 1 ≠ 2 * k₂ + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)] at hval
    exact twoPtZero_ne_twoPtOne hval.symm
  have hsens_shift : Dynamics.IsSensitive (shift exatranMap) :=
    Dynamics.isSensitive_of_isPositivelyTransitive (continuous_shift exatranMap) htr_shift
      hdense_shift
  exact ⟨hsys, hlsc, hsurj, htr_F, hper_F, hu_alt, htr_shift,
    ⟨htr_shift, hdense_shift, hsens_shift⟩⟩

/-- Repaired counterexample to the converse of `\label{thmtran}` and the final
example of Section 5 (lines 434–440) on the compact metric space `Set.Icc (0 : ℝ) 1`:
`SetValuedMap.sawtoothPairIcc` satisfies all standing assumptions (`IsSetValuedDynamicalSystem`),
is lower hemicontinuous, satisfies $F([0, 1]) = [0, 1]$, and is both transitive and Devaney
chaotic, yet $\varprojlim F$ is neither positively topologically transitive nor positively Devaney
chaotic via $\sigma$. -/
theorem exatran_repaired_counterexample :
    IsSetValuedDynamicalSystem sawtoothPairIcc ∧
      LowerHemicontinuous sawtoothPairIcc ∧
      image sawtoothPairIcc Set.univ = Set.univ ∧
      IsTransitive sawtoothPairIcc ∧
      IsDevaneyChaotic sawtoothPairIcc ∧
      ¬ Dynamics.IsPositivelyTransitive (shift sawtoothPairIcc) ∧
      ¬ Dynamics.IsPositivelyDevaneyChaotic (shift sawtoothPairIcc) :=
  ⟨⟨nonempty_sawtoothPairIcc, isClosed_sawtoothPairIcc, upperHemicontinuous_sawtoothPairIcc⟩,
    lowerHemicontinuous_sawtoothPairIcc,
    image_sawtoothPairIcc_univ,
    isTransitive_sawtoothPairIcc,
    isDevaneyChaotic_sawtoothPairIcc,
    not_isPositivelyTransitive_shift_sawtoothPairIcc,
    not_isPositivelyDevaneyChaotic_shift_sawtoothPairIcc⟩

end Papers.arxiv_2210_13719

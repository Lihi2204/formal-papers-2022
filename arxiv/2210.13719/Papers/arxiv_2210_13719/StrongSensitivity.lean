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

public import PaperLib.Dynamics.Interval.UnimodalMap
public import Papers.arxiv_2210_13719.PeriodicAndTransitivity

/-!
# Strong Sensitivity and Strong Devaney Chaos

This module formalizes Section 4 (*Strong sensitivity and Devaney chaos*, lines 257–356) of
`arXiv:2210.13719v1`:

1. **Definitions (`\label{defin6}` and unlabelled definition, lines 259–271)**:
   `SetValuedMap.IsStronglySensitive` (together with its explicit infimum-over-iterates equivalence
   `Papers.arxiv_2210_13719.isStronglySensitive_iff_forall_mem_iterate`) and
   `SetValuedMap.IsStronglyDevaneyChaotic`.
2. **Proposition 4.3 (`\label{prop2}`, lines 273–278)**: if $F(x) = X$ for some $x \in X$, then $F$
   is not strongly sensitive (`Papers.arxiv_2210_13719.prop2_not_isStronglySensitive`).
3. **Example and Remark (lines 280–289)**: on `TwoPointSpace = ({0, 1} : Set ℝ)`,
   the constant map $F(x) = \{0, 1\}$ has both $\varprojlim F$ and $\varprojlim F^{-1}$
   sensitive and positively Devaney chaotic via $\sigma$, yet $F$ is neither strongly sensitive nor
   strongly Devaney chaotic (`Papers.arxiv_2210_13719.exa2_and_remark`).
4. **Example (`\label{exa3}`, lines 296–335)**: for $F : [0, 1] \to 2^{[0, 1]}$ given by
   $F(x) = \{T(x), 0\}$ where $T$ is the tent map `Dynamics.tentMapIcc`:
   - (1) $T$ is positively exact and $F$ is strongly sensitive with constant $\delta = 1/8$
     (`Papers.arxiv_2210_13719.exa3_part1_tentMapIcc_exact_and_strongSensitivity`).
   - (2) $F^{-1}(0) = [0, 1]$ and $F^{-1}(x) = \{x/2, 1 - x/2\}$ for $0 < x \le 1$, so $F^{-1}$ is
     not strongly sensitive
     (`Papers.arxiv_2210_13719.exa3_part2_inv_formula_and_not_stronglySensitive`).
   - (3) Proof-step analysis and true conclusion: the zero sequence $x^{(0)} = (0, 0, \dots) \in
     \varprojlim F^{-1}$ is **not** isolated at scale $1/3$ and in fact exhibits sensitivity at
     distance $1$ (`Papers.arxiv_2210_13719.exa3_part3_zero_thread_not_isolated`), whereas the
     isolated tail thread $(1/2, 0, 0, \dots) \in \varprojlim F^{-1}$ has open ball of radius $1/10$
     equal to a singleton, proving that $\varprojlim F^{-1}$ is indeed not sensitive via $\sigma$
     (`Papers.arxiv_2210_13719.exa3_part3_not_isSensitive_shift_inv`).
   - (4) $F$ is strongly Devaney chaotic, while $\varprojlim F^{-1}$ is not positively Devaney
     chaotic via $\sigma$
     (`Papers.arxiv_2210_13719.exa3_part4_stronglyDevaneyChaotic_and_not_inv`).
5. **Examples (`\label{exa4}`, lines 337–356)**: both `exatranMap` on $\{0, 1\}$
   and the constant map $F(x) = [0, 1]$ on $[0, 1]$ are transitive with $\overline{P(F)} = X$, yet
   fail strong sensitivity (`Papers.arxiv_2210_13719.exa4_transitive_dense_not_stronglySensitive`
   and `Papers.arxiv_2210_13719.exa8_unitInterval_univ_not_stronglySensitive`).

## Main declarations

- `Papers.arxiv_2210_13719.isStronglySensitive_iff_forall_mem_iterate`: pointwise
  $\inf_{x_n \in F^n(x)}$ characterization on compact-metric set-valued dynamical systems.
- `Papers.arxiv_2210_13719.prop2_not_isStronglySensitive`: Proposition 4.3.
- `Papers.arxiv_2210_13719.exa2_and_remark`: Example `\label{exa2}` and accompanying Remark.
- `Papers.arxiv_2210_13719.tentZeroMap`,
  `Papers.arxiv_2210_13719.exa3_part1_tentMapIcc_exact_and_strongSensitivity`,
  `Papers.arxiv_2210_13719.exa3_part2_inv_formula_and_not_stronglySensitive`,
  `Papers.arxiv_2210_13719.exa3_part3_zero_thread_not_isolated`,
  `Papers.arxiv_2210_13719.exa3_part3_not_isSensitive_shift_inv`,
  `Papers.arxiv_2210_13719.exa3_part4_stronglyDevaneyChaotic_and_not_inv`: Example `\label{exa3}`
  (1)–(4).
- `Papers.arxiv_2210_13719.exa4_transitive_dense_not_stronglySensitive`,
  `Papers.arxiv_2210_13719.exa8_unitInterval_univ_not_stronglySensitive`: Examples `\label{exa4}`
  and `\label{exa8}`.

## Source correspondence

- `bjourdoc.tex` (Section 4, lines 257–356):
  - `\label{defin6}` & strong Devaney chaos (lines 259–271): `SetValuedMap.IsStronglySensitive`,
    `SetValuedMap.IsStronglyDevaneyChaotic`,
    `Papers.arxiv_2210_13719.isStronglySensitive_iff_forall_mem_iterate`.
  - `\label{prop2}` (lines 273–278): `Papers.arxiv_2210_13719.prop2_not_isStronglySensitive`.
  - `\label{exa2}` & Remark (lines 280–289): `Papers.arxiv_2210_13719.exa2_and_remark`.
  - `\label{exa3}` (lines 296–335): `Papers.arxiv_2210_13719.tentZeroMap`,
    `Papers.arxiv_2210_13719.exa3_part1_tentMapIcc_exact_and_strongSensitivity`,
    `Papers.arxiv_2210_13719.exa3_part2_inv_formula_and_not_stronglySensitive`,
    `Papers.arxiv_2210_13719.exa3_part3_zero_thread_not_isolated`,
    `Papers.arxiv_2210_13719.exa3_part3_not_isSensitive_shift_inv`,
    `Papers.arxiv_2210_13719.exa3_part4_stronglyDevaneyChaotic_and_not_inv`.
  - `\label{exa4}` (lines 337–339):
    `Papers.arxiv_2210_13719.exa4_transitive_dense_not_stronglySensitive`.
  - `\label{exa8}` (lines 347–356):
    `Papers.arxiv_2210_13719.exa8_unitInterval_univ_not_stronglySensitive`.

## Formalization Notes

In Example `\label{exa3}`(3) (line 331 of `arXiv:2210.13719v1`), the conclusion that
$\varprojlim F^{-1}$ is not sensitive via $\sigma$ is true (`exa3_part3_not_isSensitive_shift_inv`),
but the proof's claim that $\rho((0, 0, \dots), y) < 1/3 \implies y = (0, 0, \dots)$ is false:
threads $(2^{-k}, 2^{1-k}, \dots, 1, 0, 0, \dots) \in \varprojlim F^{-1}$ converge to
$(0, 0, \dots)$ and separate to distance $\ge 1$ at time $k$
(`exa3_part3_zero_thread_not_isolated`). Replacing the base point $(0, 0, \dots)$ by
$(1/2, 0, 0, \dots)$ makes the isolation argument valid at radius $\varepsilon = 1/10$.
-/

@[expose] public section

namespace Papers.arxiv_2210_13719

open SetValuedMap Filter Topology
open Set hiding image

/-! ### Definition 4.1 & Proposition 4.3 -/

/-- For a set-valued dynamical system on a compact metric space `X`, strong sensitivity
(`SetValuedMap.IsStronglySensitive`) is equivalent to uniform separation from
every point $x_n \in F^n(x)$ at time $n \ge 1$. -/
theorem isStronglySensitive_iff_forall_mem_iterate {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : X → Set X} (hF : IsSetValuedDynamicalSystem F) :
    IsStronglySensitive F ↔
      ∃ δ > (0 : ℝ), ∀ x : X, ∀ ε > (0 : ℝ),
        ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → X, IsOrbit F y t ∧
          ∃ n : ℕ, 1 ≤ n ∧ ∀ x_n ∈ iterate F n x, δ < dist x_n (t n) := by
  simp only [isStronglySensitive_iff]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ forall_congr' fun ε ↦ forall_congr' fun _ ↦
      exists_congr fun y ↦ and_congr_right fun _ ↦
        exists_congr fun t ↦ and_congr_right fun _ ↦
          exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  have hcomp : IsCompact (iterate F n x) :=
    isCompact_iterate_of_upperHemicontinuous hF.upperSemicontinuous hF.isCompact_apply n x
  have hne : (iterate F n x).Nonempty := nonempty_iterate hF.nonempty_apply n x
  rw [lt_infDist_iterate_iff hcomp hne]
  exact forall_congr' fun x_n ↦ forall_congr' fun _ ↦ by rw [dist_comm]

/-- If $F : X \to \mathcal{P}(X)$ on a pseudometric space satisfies $F(x) = X$ for some $x \in X$
(holding in particular for any set-valued dynamical system $(X, F)$), then $F$ is not strongly
sensitive. -/
theorem prop2_not_isStronglySensitive {X : Type*} [PseudoMetricSpace X] {F : X → Set X} {x : X}
    (hx : F x = Set.univ) :
    ¬ IsStronglySensitive F :=
  not_isStronglySensitive_of_apply_eq_univ hx

/-! ### Example `\label{exa2}` and Remark (lines 280–289) -/

/-- **Example `\label{exa2}` and Remark (lines 280–289)**: for the constant map $F(x) = \{0, 1\}$
on `TwoPointSpace = ({0, 1} : Set ℝ)`, $F^{-1} = F$, both $\varprojlim F$ and
$\varprojlim F^{-1}$ are sensitive and positively Devaney chaotic via $\sigma$, yet $F$
is neither strongly sensitive nor strongly Devaney chaotic. -/
theorem exa2_and_remark :
    let F : TwoPointSpace → Set TwoPointSpace := fun _ ↦ Set.univ
    IsSetValuedDynamicalSystem F ∧
      inv F = F ∧
      Dynamics.IsSensitive (shift F) ∧
      Dynamics.IsSensitive (shift (inv F)) ∧
      Dynamics.IsPositivelyDevaneyChaotic (shift F) ∧
      Dynamics.IsPositivelyDevaneyChaotic (shift (inv F)) ∧
      ¬ IsStronglySensitive F ∧
      ¬ IsStronglyDevaneyChaotic F := by
  intro F
  have hsys : IsSetValuedDynamicalSystem F :=
    isSetValuedDynamicalSystem_twoPointSpace fun _ ↦ ⟨twoPtZero, Set.mem_univ _⟩
  have hinv : inv F = F := by ext x y; simp [F]
  have htr : Dynamics.IsPositivelyTransitive (shift F) := by
    intro U V hUo ⟨x₀, hx₀U⟩ hVo ⟨y₀, hy₀V⟩
    rw [(InverseLimit.isEmbedding_val F).isInducing.isOpen_iff] at hUo hVo
    obtain ⟨WU, hWUo, rfl⟩ := hUo
    obtain ⟨WV, hWVo, rfl⟩ := hVo
    rw [isOpen_pi_iff] at hWUo hWVo
    obtain ⟨JU, VU, hVUo, hsubU⟩ := hWUo x₀.val hx₀U
    obtain ⟨JV, VV, hVVo, hsubV⟩ := hWVo y₀.val hy₀V
    let N : ℕ := JU.sup id + 1
    have hN_pos : 1 ≤ N := Nat.succ_pos _
    let z : InverseLimit F :=
      ⟨fun i ↦ if i < N then x₀ i else y₀ (i - N), fun _ ↦ Set.mem_univ _⟩
    have hzU : z.val ∈ WU := hsubU fun i hi ↦ by
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      change (if i < N then x₀ i else y₀ (i - N)) ∈ VU i
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiN h)]
      exact (hVUo i hi).2
    have hzV : ((shift F)^[N] z).val ∈ WV := hsubV fun j hj ↦ by
      change (shift F)^[N] z j ∈ VV j
      rw [shift_iterate_apply]
      change (if j + N < N then x₀ (j + N) else y₀ (j + N - N)) ∈ VV j
      have hnot : ¬ (j + N < N) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Nat.add_sub_cancel]
      exact (hVVo j hj).2
    exact ⟨N, hN_pos, (shift F)^[N] z, ⟨z, hzU, rfl⟩, hzV⟩
  have hdense : Dense (Function.periodicPts (shift F)) := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨x₀, hx₀U⟩
    rw [(InverseLimit.isEmbedding_val F).isInducing.isOpen_iff] at hUo
    obtain ⟨WU, hWUo, rfl⟩ := hUo
    rw [isOpen_pi_iff] at hWUo
    obtain ⟨JU, VU, hVUo, hsubU⟩ := hWUo x₀.val hx₀U
    let P : ℕ := JU.sup id + 1
    have hP_pos : 1 ≤ P := Nat.succ_pos _
    let p : InverseLimit F := ⟨fun i ↦ x₀ (i % P), fun _ ↦ Set.mem_univ _⟩
    have hpU : p.val ∈ WU := hsubU fun j hj ↦ by
      have hj_lt : j < P := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
      change x₀ (j % P) ∈ VU j
      rw [Nat.mod_eq_of_lt hj_lt]
      exact (hVUo j hj).2
    have hp_per : p ∈ Function.periodicPts (shift F) := by
      refine Function.mem_periodicPts.mpr ⟨P, hP_pos, ?_⟩
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      apply InverseLimit.ext
      intro i
      rw [shift_iterate_apply]
      change x₀ ((i + P) % P) = x₀ (i % P)
      rw [Nat.add_mod_right]
    exact ⟨p, hpU, hp_per⟩
  have hinf : Infinite (InverseLimit F) := by
    let e : ℕ → InverseLimit F := fun k ↦
      ⟨fun i ↦ if i = k then twoPtOne else twoPtZero, fun _ ↦ Set.mem_univ _⟩
    refine Infinite.of_injective e fun k₁ k₂ hk ↦ ?_
    have hval := congrArg (fun z : InverseLimit F ↦ z k₁) hk
    dsimp only [e] at hval
    simp only [↓reduceIte] at hval
    by_contra hne_k
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_k)] at hval
    exact twoPtZero_ne_twoPtOne hval.symm
  have hsens : Dynamics.IsSensitive (shift F) :=
    Dynamics.isSensitive_of_isPositivelyTransitive (continuous_shift F) htr hdense
  have hdev : Dynamics.IsPositivelyDevaneyChaotic (shift F) := ⟨htr, hdense, hsens⟩
  have hnot_strong : ¬ IsStronglySensitive F :=
    prop2_not_isStronglySensitive (x := twoPtZero) rfl
  refine ⟨hsys, hinv, hsens, hinv.symm ▸ hsens, hdev, hinv.symm ▸ hdev, hnot_strong,
    fun h ↦ hnot_strong h.2.2⟩

/-! ### Example `\label{exa3}` (lines 296–335): $F(x) = \{T(x), 0\}$ on $[0, 1]$ -/

/-- Zero element `⟨0, ...⟩` of `Set.Icc (0 : ℝ) 1`. -/
def unitZero : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

@[simp] lemma coe_unitZero : (unitZero : ℝ) = 0 := rfl

/-- The set-valued map $F : [0, 1] \to 2^{[0, 1]}$ from Example `\label{exa3}` (lines 297–302):
$F(x) = \{T(x), 0\}$ where $T$ is the tent map `Dynamics.tentMapIcc` ($2x$ on $[0, 1/2]$ and
$2 - 2x$ on $(1/2, 1]$). -/
def tentZeroMap (x : Icc (0 : ℝ) 1) : Set (Icc (0 : ℝ) 1) :=
  {Dynamics.tentMapIcc x, unitZero}

/-- Pointwise piecewise formula matching lines 298–301 of `arXiv:2210.13719v1`. -/
theorem tentZeroMap_piecewise (x : Icc (0 : ℝ) 1) :
    Subtype.val '' tentZeroMap x =
      if x.1 ≤ 1 / 2 then {2 * x.1, 0} else {2 - 2 * x.1, 0} := by
  have hcont : Dynamics.tentMap x.1 = if x.1 ≤ 1 / 2 then 2 * x.1 else 2 - 2 * x.1 := by
    split_ifs with hx
    · exact Dynamics.tentMap_of_le_half hx
    · rw [Dynamics.tentMap_of_half_le (le_of_not_ge hx)]
      ring
  ext r
  simp only [tentZeroMap, Set.image_insert_eq, Set.image_singleton, Dynamics.coe_tentMapIcc,
    coe_unitZero, hcont]
  split_ifs <;> rfl

private lemma continuous_tentMapIcc : Continuous Dynamics.tentMapIcc :=
  Continuous.subtype_mk (Dynamics.continuous_tentMap.comp continuous_subtype_val) _

theorem isSetValuedDynamicalSystem_tentZeroMap :
    IsSetValuedDynamicalSystem tentZeroMap :=
  ⟨fun x ↦ ⟨Dynamics.tentMapIcc x, Or.inl rfl⟩,
    fun _ ↦ ((Set.finite_singleton _).insert _).isClosed,
    upperHemicontinuous_pair continuous_tentMapIcc continuous_const⟩

theorem isLowerSemicontinuous_tentZeroMap :
    LowerHemicontinuous tentZeroMap :=
  lowerHemicontinuous_pair continuous_tentMapIcc continuous_const

/-- Exact iterate computation for `tentZeroMap`: for every `n ≥ 1` and `x ∈ [0, 1]`,
`iterate tentZeroMap n x = {Dynamics.tentMapIcc^[n] x, unitZero}`. -/
lemma iterate_tentZeroMap_eq {n : ℕ} (hn : 1 ≤ n) (x : Icc (0 : ℝ) 1) :
    iterate tentZeroMap n x = {Dynamics.tentMapIcc^[n] x, unitZero} := by
  have h0 : tentZeroMap unitZero = {unitZero} := by
    ext y
    simp only [tentZeroMap, Set.mem_insert_iff, Set.mem_singleton_iff]
    have ht0 : Dynamics.tentMapIcc unitZero = unitZero := by
      ext
      exact Dynamics.tentMap_zero
    rw [ht0, or_self]
  induction n, hn using Nat.le_induction with
  | base => simp [tentZeroMap]
  | succ k _ ih =>
    rw [iterate_succ, ih]
    ext z
    simp only [mem_image_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl | rfl, hzw⟩
      · rcases hzw with rfl | h0z
        · left
          rw [Function.iterate_succ_apply']
        · right
          exact Set.mem_singleton_iff.mp h0z
      · rw [h0, Set.mem_singleton_iff] at hzw
        exact Or.inr hzw
    · rintro (rfl | rfl)
      · exact ⟨Dynamics.tentMapIcc^[k] x, Or.inl rfl,
          by rw [Function.iterate_succ_apply']; exact Or.inl rfl⟩
      · exact ⟨unitZero, Or.inr rfl, by rw [h0]; rfl⟩

/-- **Example `\label{exa3}`(1) (lines 304–320)**: `Dynamics.tentMapIcc` is positively exact on
`[0, 1]`, and `Papers.arxiv_2210_13719.tentZeroMap` is strongly sensitive with strongly sensitive
constant $\delta = 1/8$. -/
theorem exa3_part1_tentMapIcc_exact_and_strongSensitivity :
    IsPositivelyExact Dynamics.tentMapIcc ∧
      (∀ x : Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
        ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → Icc (0 : ℝ) 1, IsOrbit tentZeroMap y t ∧
          ∃ n : ℕ, 1 ≤ n ∧ (1 / 8 : ℝ) < Metric.infDist (t n) (iterate tentZeroMap n x)) ∧
      IsStronglySensitive tentZeroMap := by
  have hexact_top : Dynamics.IsTopologicallyExact Dynamics.tentMapIcc := by
    intro U hUo hUne
    obtain ⟨N, hN⟩ := Dynamics.exists_tentMapIcc_iterate_image_eq_univ hUo hUne
    exact ⟨N, hN N le_rfl⟩
  have hnt : Nontrivial (Icc (0 : ℝ) 1) :=
    ⟨unitZero, ⟨1, zero_le_one, le_rfl⟩, fun h ↦ by
      have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h
      norm_num at h01⟩
  have hexact : IsPositivelyExact Dynamics.tentMapIcc :=
    isPositivelyExact_iff_isTopologicallyExact.mpr hexact_top
  have hdelta : ∀ x : Icc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
      ∃ y ∈ Metric.ball x ε, ∃ t : ℕ → Icc (0 : ℝ) 1, IsOrbit tentZeroMap y t ∧
        ∃ n : ℕ, 1 ≤ n ∧ (1 / 8 : ℝ) < Metric.infDist (t n) (iterate tentZeroMap n x) := by
    intro x ε hε
    obtain ⟨n, hn, huniv⟩ := hexact (Metric.ball x ε) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hε⟩
    let fx : ℝ := (Dynamics.tentMapIcc^[n] x).1
    have hfx0 : 0 ≤ fx := (Dynamics.tentMapIcc^[n] x).2.1
    have hfx1 : fx ≤ 1 := (Dynamics.tentMapIcc^[n] x).2.2
    let target : Icc (0 : ℝ) 1 :=
      if hcase : 1 ≤ fx + 1 / 8 then ⟨fx - 3 / 16, by linarith, by linarith⟩
      else ⟨(fx + 1 + 1 / 8) / 2, by linarith, by linarith⟩
    have hmem_univ : target ∈ Dynamics.tentMapIcc^[n] '' Metric.ball x ε := by
      rw [huniv]
      exact Set.mem_univ target
    obtain ⟨y, hy_ball, hfy⟩ := hmem_univ
    let t : ℕ → Icc (0 : ℝ) 1 := fun k ↦ Dynamics.tentMapIcc^[k] y
    have ht_orb : IsOrbit tentZeroMap y t := by
      refine ⟨rfl, fun i ↦ ?_⟩
      dsimp only [t, tentZeroMap]
      rw [Function.iterate_succ_apply']
      exact Or.inl rfl
    have hcomp : IsCompact (iterate tentZeroMap n x) :=
      isCompact_iterate_of_upperHemicontinuous
        isSetValuedDynamicalSystem_tentZeroMap.upperSemicontinuous
        isSetValuedDynamicalSystem_tentZeroMap.isCompact_apply n x
    have hne_it : (iterate tentZeroMap n x).Nonempty :=
      nonempty_iterate isSetValuedDynamicalSystem_tentZeroMap.nonempty_apply n x
    refine ⟨y, hy_ball, t, ht_orb, n, hn, (lt_infDist_iterate_iff hcomp hne_it).mpr ?_⟩
    rw [iterate_tentZeroMap_eq hn]
    intro w hw
    have htn : t n = target := hfy
    rw [htn]
    rcases hw with rfl | hw0
    · rw [Subtype.dist_eq, Real.dist_eq]
      change 1 / 8 < |target.1 - fx|
      dsimp only [target]
      split_ifs with hcase
      · rw [show fx - 3 / 16 - fx = -(3 / 16 : ℝ) by ring, abs_neg]
        norm_num
      · have hpos : 0 < (fx + 1 + 1 / 8) / 2 - fx := by linarith
        rw [abs_of_pos hpos]
        linarith
    · rw [Set.mem_singleton_iff.mp hw0, Subtype.dist_eq, Real.dist_eq, coe_unitZero, sub_zero]
      dsimp only [target]
      split_ifs with hcase
      · rw [abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
  exact ⟨hexact, hdelta, ⟨1 / 8, by norm_num, hdelta⟩⟩

/-- **Example `\label{exa3}`(2) (lines 323–329)**: exact piecewise formula for $F^{-1}$ on `[0, 1]`
($F^{-1}(0) = [0, 1]$ and $F^{-1}(x) = \{x/2, 1 - x/2\}$ for $0 < x \le 1$) and proof that $F^{-1}$
is a set-valued dynamical system that is not strongly sensitive. -/
theorem exa3_part2_inv_formula_and_not_stronglySensitive :
    IsSetValuedDynamicalSystem (inv tentZeroMap) ∧
      inv tentZeroMap unitZero = Set.univ ∧
      (∀ x : Icc (0 : ℝ) 1, 0 < x.1 →
        Subtype.val '' inv tentZeroMap x = {x.1 / 2, 1 - x.1 / 2}) ∧
      ¬ IsStronglySensitive (inv tentZeroMap) := by
  have hsurj : image tentZeroMap Set.univ = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    refine mem_image_iff.mpr ⟨⟨y.1 / 2, by linarith [y.2.1], by linarith [y.2.2]⟩,
      Set.mem_univ _, Or.inl ?_⟩
    ext
    simp only [Dynamics.coe_tentMapIcc]
    rw [Dynamics.tentMap_of_le_half (by linarith [y.2.2])]
    ring
  have hsys_inv : IsSetValuedDynamicalSystem (inv tentZeroMap) :=
    isSetValuedDynamicalSystem_tentZeroMap.inv_of_surjective hsurj
  have hinv0 : inv tentZeroMap unitZero = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ by simp [tentZeroMap]
  have hinv_pos : ∀ x : Icc (0 : ℝ) 1, 0 < x.1 →
      Subtype.val '' inv tentZeroMap x = {x.1 / 2, 1 - x.1 / 2} := fun x hx_pos ↦ by
    have hx_ne0 : x ≠ unitZero := fun h ↦ by
      have h0 : x.1 = 0 := congrArg Subtype.val h
      linarith
    ext r
    simp only [Set.mem_image, mem_inv_iff, tentZeroMap, Set.mem_insert_iff, Set.mem_singleton_iff,
      hx_ne0, or_false]
    constructor
    · rintro ⟨y, hty, rfl⟩
      have hval : x.1 = Dynamics.tentMap y.1 := congrArg Subtype.val hty
      rcases le_total y.1 (1 / 2) with hle | hge
      · rw [Dynamics.tentMap_of_le_half hle] at hval
        exact Or.inl (by linarith)
      · rw [Dynamics.tentMap_of_half_le hge] at hval
        exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · refine ⟨⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩, ?_, rfl⟩
        ext
        simp only [Dynamics.coe_tentMapIcc]
        rw [Dynamics.tentMap_of_le_half (by linarith [x.2.2])]
        ring
      · refine ⟨⟨1 - x.1 / 2, by linarith [x.2.2], by linarith [x.2.1]⟩, ?_, rfl⟩
        ext
        simp only [Dynamics.coe_tentMapIcc]
        rw [Dynamics.tentMap_of_half_le (by linarith [x.2.2])]
        ring
  exact ⟨hsys_inv, hinv0, hinv_pos, prop2_not_isStronglySensitive hinv0⟩

/-- Proof-step counterexample in Example `\label{exa3}`(3) (line 331): the constant-zero thread
$x^{(0)} = (0, 0, \dots) \in \varprojlim F^{-1}$ is **not** isolated at radius $\varepsilon = 1/3$;
moreover, for every $\varepsilon > 0$ there exist $y \in \varprojlim F^{-1}$ with
$\rho(x^{(0)}, y) < \varepsilon$ and $k \ge 1$ such that
$\rho(\sigma^k(x^{(0)}), \sigma^k(y)) \ge 1$. -/
theorem exa3_part3_zero_thread_not_isolated :
    let zeroThread : InverseLimit (inv tentZeroMap) :=
      ⟨fun _ ↦ unitZero, fun _ ↦ Or.inr rfl⟩
    ∀ ε > (0 : ℝ), ∃ y : InverseLimit (inv tentZeroMap),
      dist zeroThread y < ε ∧ y 0 ≠ unitZero ∧
      ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ dist ((shift (inv tentZeroMap))^[k] zeroThread)
        ((shift (inv tentZeroMap))^[k] y) := by
  intro zeroThread ε hε
  have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [one_div_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    exact hsum.congr fun k ↦ (add_div (k : ℝ) 1 ((2 : ℝ) ^ k)).symm
  obtain ⟨K, hK⟩ := (mem_atTop_sets.mp (htend.eventually (gt_mem_nhds hε)))
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hk_lt : ((k : ℝ) + 1) / (2 : ℝ) ^ k < ε := hK k (le_max_left K 1)
  let yseq : ℕ → Icc (0 : ℝ) 1 := fun i ↦
    if i ≤ k then ⟨1 / (2 : ℝ) ^ (k - i), by positivity,
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))⟩
    else unitZero
  have hycoh : ∀ i : ℕ, yseq i ∈ inv tentZeroMap (yseq (i + 1)) := fun i ↦ by
    rw [mem_inv_iff]
    by_cases hi1 : i + 1 ≤ k
    · have hi0 : i ≤ k := Nat.le_of_succ_le hi1
      dsimp only [yseq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h)]
      refine Or.inl ?_
      ext
      simp only [Dynamics.coe_tentMapIcc]
      have hsub : k - i = (k - (i + 1)) + 1 := by omega
      have hle_half : 1 / (2 : ℝ) ^ (k - i) ≤ 1 / 2 := by
        rw [hsub, pow_succ']
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - (i + 1)) := one_le_pow₀ (by norm_num)
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      rw [Dynamics.tentMap_of_le_half hle_half, hsub, pow_succ']
      field_simp
    · by_cases hi0 : i ≤ k
      · dsimp only [yseq]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)]
        exact Or.inr rfl
      · dsimp only [yseq]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)]
        exact Or.inr rfl
  let y : InverseLimit (inv tentZeroMap) := ⟨yseq, hycoh⟩
  have hdist_lt : dist zeroThread y < ε := by
    rw [inverseLimit_dist_def]
    have hsplit := (summable_discountedDist zeroThread.val y.val).sum_add_tsum_nat_add (k + 1)
    have htail0 : (∑' i : ℕ, dist (zeroThread (i + (k + 1))) (y (i + (k + 1))) /
        (2 : ℝ) ^ (i + (k + 1))) = 0 := by
      have hfun0 : (fun i : ℕ ↦ dist (zeroThread (i + (k + 1))) (y (i + (k + 1))) /
          (2 : ℝ) ^ (i + (k + 1))) = fun _ ↦ 0 := by
        funext i
        have hnot : ¬ (i + (k + 1) ≤ k) := by omega
        have hy_zero : y (i + (k + 1)) = unitZero := by
          change yseq (i + (k + 1)) = unitZero
          dsimp only [yseq]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        simp [zeroThread, hy_zero]
      rw [hfun0, tsum_zero]
    rw [← hsplit, htail0, add_zero]
    have hsum_eq : (∑ i ∈ Finset.range (k + 1), dist (zeroThread i) (y i) / (2 : ℝ) ^ i) =
        ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
      have hterm : ∀ i ∈ Finset.range (k + 1),
          dist (zeroThread i) (y i) / (2 : ℝ) ^ i = 1 / (2 : ℝ) ^ k := fun i hi ↦ by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hy_i : (y i).1 = 1 / (2 : ℝ) ^ (k - i) := by
          change (yseq i).1 = _
          dsimp only [yseq]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h)]
        rw [Subtype.dist_eq, Real.dist_eq, show (zeroThread i).1 = 0 from rfl, hy_i, zero_sub,
          abs_neg, abs_of_pos (by positivity), div_div, ← pow_add, Nat.sub_add_cancel hik]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rwa [hsum_eq]
  have hy0_ne : y 0 ≠ unitZero := by
    intro h0
    have hv : (y 0).1 = 0 := congrArg Subtype.val h0
    have hy0_val : (y 0).1 = 1 / (2 : ℝ) ^ k := by
      change (yseq 0).1 = _
      dsimp only [yseq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le k) h), Nat.sub_zero]
    rw [hy0_val] at hv
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
    linarith
  have hsep : 1 ≤ dist ((shift (inv tentZeroMap))^[k] zeroThread)
      ((shift (inv tentZeroMap))^[k] y) := by
    have hcoord := dist_proj_le_mul_pow
      ((shift (inv tentZeroMap))^[k] zeroThread) ((shift (inv tentZeroMap))^[k] y) 0
    simp only [pow_zero, one_mul, shift_iterate_apply, zero_add] at hcoord
    have hyk : (y k).1 = 1 := by
      have hyk_sub : y k = yseq k := rfl
      rw [hyk_sub]
      dsimp only [yseq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      change (1 : ℝ) / (2 : ℝ) ^ (k - k) = 1
      rw [Nat.sub_self, pow_zero, div_one]
    have hd1 : dist (zeroThread k) (y k) = 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, show (zeroThread k).1 = 0 from rfl, hyk]
      norm_num
    linarith
  exact ⟨y, hdist_lt, hy0_ne, k, hk1, hsep⟩

/-- **Example `\label{exa3}`(3), repaired proof of the true conclusion (line 331)**:
$\varprojlim F^{-1}$ is not sensitive via $\sigma$
(`¬ Dynamics.IsSensitive (shift (inv tentZeroMap))`), witnessed by the tail-zero point
$x^* = (1/2, 0, 0, \dots) \in \varprojlim F^{-1}$: any $y \in \varprojlim F^{-1}$ with
$\rho(x^*, y) < 1/10$ is forced to satisfy $y_k = 0$ for all $k \ge 1$, so
$\rho(\sigma^n(x^*), \sigma^n(y)) = 0$ for every $n \ge 1$. -/
theorem exa3_part3_not_isSensitive_shift_inv :
    ¬ Dynamics.IsSensitive (shift (inv tentZeroMap)) := by
  intro h
  obtain ⟨δ, hδ, hsens⟩ := Dynamics.isSensitive_iff_exists_ge_one.mp h
  let halfPt : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let xstar_seq : ℕ → Icc (0 : ℝ) 1 := fun i ↦ if i = 0 then halfPt else unitZero
  have hxstar_coh : ∀ i : ℕ, xstar_seq i ∈ inv tentZeroMap (xstar_seq (i + 1)) := fun i ↦ by
    rw [mem_inv_iff]
    dsimp only [xstar_seq]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero i))]
    exact Or.inr rfl
  let xstar : InverseLimit (inv tentZeroMap) := ⟨xstar_seq, hxstar_coh⟩
  obtain ⟨y, hy_ball, n, hn, hdist⟩ := hsens xstar (1 / 10) (by norm_num)
  have hd0 : dist (y 0) (xstar 0) < 1 / 10 := by
    have hle := dist_proj_le_mul_pow y xstar 0
    rw [pow_zero, one_mul] at hle
    exact hle.trans_lt (Metric.mem_ball.mp hy_ball)
  have hd1 : dist (y 1) (xstar 1) < 1 / 5 := by
    have hle := dist_proj_le_mul_pow y xstar 1
    rw [pow_one] at hle
    have hlt : dist y xstar < 1 / 10 := Metric.mem_ball.mp hy_ball
    linarith
  have hy1_zero : y 1 = unitZero := by
    have hy1_lt : (y 1).1 < 1 / 5 := by
      rw [Subtype.dist_eq, Real.dist_eq] at hd1
      have hx1 : (xstar 1).1 = 0 := rfl
      rw [hx1, sub_zero, abs_of_nonneg (y 1).2.1] at hd1
      exact hd1
    have hcoh0 : y 1 ∈ tentZeroMap (y 0) := mem_inv_iff.mp (y.coherent 0)
    rcases hcoh0 with htent | hzero
    · exfalso
      have hval : (y 1).1 = Dynamics.tentMap (y 0).1 := congrArg Subtype.val htent
      rw [Subtype.dist_eq, Real.dist_eq] at hd0
      have hx0 : (xstar 0).1 = 1 / 2 := rfl
      rw [hx0] at hd0
      have h0_gt : (2 / 5 : ℝ) < (y 0).1 := by linarith [(abs_lt.mp hd0).1]
      have h0_lt : (y 0).1 < 3 / 5 := by linarith [(abs_lt.mp hd0).2]
      rcases le_total (y 0).1 (1 / 2) with hle | hge
      · rw [Dynamics.tentMap_of_le_half hle] at hval
        linarith
      · rw [Dynamics.tentMap_of_half_le hge] at hval
        linarith
    · exact Set.mem_singleton_iff.mp hzero
  have hy_tail : ∀ k : ℕ, 1 ≤ k → y k = unitZero := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact hy1_zero
    | succ k _ ih =>
      have hmem : y (k + 1) ∈ tentZeroMap (y k) := mem_inv_iff.mp (y.coherent k)
      rw [ih] at hmem
      rcases hmem with htent | hzero
      · rw [htent]
        ext
        exact Dynamics.tentMap_zero
      · exact Set.mem_singleton_iff.mp hzero
  have hshift_eq : (shift (inv tentZeroMap))^[n] xstar = (shift (inv tentZeroMap))^[n] y := by
    apply InverseLimit.ext
    intro i
    rw [shift_iterate_apply, shift_iterate_apply]
    have hin : 1 ≤ i + n := by omega
    have hx_in : xstar (i + n) = unitZero := by
      change xstar_seq (i + n) = unitZero
      dsimp only [xstar_seq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hx_in, hy_tail (i + n) hin]
  rw [hshift_eq, dist_self] at hdist
  linarith

/-- **Example `\label{exa3}`(4) (lines 333–334)**: `Papers.arxiv_2210_13719.tentZeroMap` is
strongly Devaney chaotic on `[0, 1]`, while $\varprojlim F^{-1}$ is not positively Devaney
chaotic via $\sigma$. -/
theorem exa3_part4_stronglyDevaneyChaotic_and_not_inv :
    IsStronglyDevaneyChaotic tentZeroMap ∧
      ¬ Dynamics.IsPositivelyDevaneyChaotic (shift (inv tentZeroMap)) := by
  obtain ⟨hexact, _, hstrong⟩ := exa3_part1_tentMapIcc_exact_and_strongSensitivity
  have htr : IsTransitive tentZeroMap := by
    intro U V hUo hUne hVo hVne
    obtain ⟨n, hn, z, ⟨x₀, hx₀, hzx⟩, hzV⟩ :=
      hexact.isPositivelyTransitive U V hUo hUne hVo hVne
    refine ⟨n, hn, x₀, hx₀, fun k ↦ Dynamics.tentMapIcc^[k] x₀, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
    · dsimp only [tentZeroMap]
      rw [Function.iterate_succ_apply']
      exact Or.inl rfl
    · dsimp only
      rwa [hzx]
  have hdense_tent : Dense (Function.periodicPts Dynamics.tentMapIcc) := by
    refine Dynamics.dense_periodicPts_tentMap_Icc.mono fun x hx ↦ ?_
    obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hx
    refine Function.mem_periodicPts.mpr ⟨m, hm, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    ext
    rw [Dynamics.coe_tentMapIcc_iterate]
    exact hfp.eq
  have hdense : Dense (periodicPts tentZeroMap) := by
    refine hdense_tent.mono fun x hx ↦ ?_
    obtain ⟨m, hm, hfp⟩ := Function.mem_periodicPts.mp hx
    refine mem_periodicPts_iff.mpr ⟨fun i ↦ Dynamics.tentMapIcc^[i] x, rfl, m, hm,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [tentZeroMap]
      rw [Function.iterate_succ_apply']
      exact Or.inl rfl
    · dsimp only
      rw [Function.iterate_add_apply, hfp.eq]
  exact ⟨⟨htr, hdense, hstrong⟩,
    fun hdev ↦ exa3_part3_not_isSensitive_shift_inv hdev.isSensitive⟩

/-! ### Examples `\label{exa4}` and `\label{exa8}` (lines 337–356) -/

/-- **Example `\label{exa4}` (lines 337–339)**: `Papers.arxiv_2210_13719.exatranMap`
($F(0) = \{0, 1\}$, $F(1) = \{0\}$ on `TwoPointSpace`) is transitive and satisfies
$\overline{P(F)} = X$, yet is not strongly sensitive. -/
theorem exa4_transitive_dense_not_stronglySensitive :
    IsSetValuedDynamicalSystem exatranMap ∧
      IsTransitive exatranMap ∧
      closure (periodicPts exatranMap) = Set.univ ∧
      ¬ IsStronglySensitive exatranMap := by
  obtain ⟨hsys, _, _, htr, hper, _⟩ := exatran_paperMap_analysis
  refine ⟨hsys, htr, by rw [hper, closure_univ], ?_⟩
  exact prop2_not_isStronglySensitive exatranMap_zero

/-- **Example `\label{exa8}` (lines 347–356)**: the constant map $F(x) = [0, 1]$ on
`Set.Icc (0 : ℝ) 1` is a set-valued dynamical system that is transitive and satisfies
$\overline{P(F)} = [0, 1]$, yet is not strongly sensitive. -/
theorem exa8_unitInterval_univ_not_stronglySensitive :
    let F : Icc (0 : ℝ) 1 → Set (Icc (0 : ℝ) 1) := fun _ ↦ Set.univ
    IsSetValuedDynamicalSystem F ∧
      IsTransitive F ∧
      closure (periodicPts F) = Set.univ ∧
      ¬ IsStronglySensitive F := by
  intro F
  have hsys : IsSetValuedDynamicalSystem F :=
    ⟨fun _ ↦ ⟨unitZero, Set.mem_univ _⟩, fun _ ↦ isClosed_univ,
      upperHemicontinuous_const Set.univ⟩
  have htr : IsTransitive F := by
    intro U V _ ⟨u, hu⟩ _ ⟨v, hv⟩
    exact ⟨1, le_rfl, u, hu, fun i ↦ if i = 0 then u else v,
      ⟨rfl, fun _ ↦ Set.mem_univ _⟩, by simp [hv]⟩
  have hper : periodicPts F = Set.univ := Set.eq_univ_of_forall fun x ↦
    ⟨fun _ ↦ x, rfl, 1, le_rfl, fun _ ↦ Set.mem_univ _, fun _ ↦ rfl⟩
  exact ⟨hsys, htr, by rw [hper, closure_univ],
    prop2_not_isStronglySensitive (x := unitZero) rfl⟩

end Papers.arxiv_2210_13719


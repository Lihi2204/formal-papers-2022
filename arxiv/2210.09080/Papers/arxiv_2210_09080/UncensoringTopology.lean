module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Generalized Network Edge Topologies, Borel Hierarchy, and Continuous Monotone Uncensoring

This module formalizes Section 8.6.7 ("Considerations for Generalized Networks",
`network_comparison/technical_details.tex:671–841`) of `arXiv:2210.09080v1`:

* `F_σ` sets (`IsFσ`) and De Morgan duality with `IsGδ`;
* locally compact Polish generalized edge spaces (`[S] × [S]`, `ℕ × ℕ`, and `[0, 1] × [0, 1]`),
  Polish compact-open topology on `C(E, ℝ)` with continuous evaluation and exponential currying,
  and perfect normality / `σ`-compactness of locally compact Polish spaces and their open subsets;
* characterizations of subsets whose `[0, 1]`-valued indicator functions are monotone or antitone
  pointwise limits of continuous functions (`isOpen_and_isFσ_of_monotone_tendsto_indicator`,
  `isClosed_and_isGδ_of_antitone_tendsto_indicator`), equivalence of `IsSigmaCompact` and `IsFσ`
  in `σ`-compact Hausdorff spaces (`isSigmaCompact_iff_isFσ`), Urysohn monotone approximation of
  open indicators from below (`isOpen_iff_exists_monotone_continuous_tendsto_indicator`), and
  strong compact exhaustions `K_n ⊆ interior (K_{n+1})` of open subsets;
* continuous monotone uncensoring families (`IsMonotoneUncensoring`), explicit dyadic
  piecewise-linear uncensoring (`dyadicUncensoring`), necessity of `IsOpen U ∧ IsFσ U` on arbitrary
  topological spaces, and equivalence `(∃ ξ, IsMonotoneUncensoring U ξ) ↔ IsOpen U` on Polish and
  locally compact Polish spaces.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09080».IsFσ`, `Papers.«arxiv-2210.09080».isFσ_def`,
  `Papers.«arxiv-2210.09080».isFσ_compl_iff_isGδ`, `Papers.«arxiv-2210.09080».isGδ_compl_iff_isFσ`,
  `Papers.«arxiv-2210.09080».finite_prod_locallyCompact_polish`,
  `Papers.«arxiv-2210.09080».nat_prod_locallyCompact_polish`,
  `Papers.«arxiv-2210.09080».unitSquare_locallyCompact_polish`,
  `Papers.«arxiv-2210.09080».continuousMap_real_polishSpace`
* `Papers.«arxiv-2210.09080».polishSpace_normal_and_open_isFσ`,
  `Papers.«arxiv-2210.09080».locallyCompact_polish_sigmaCompactSpace`,
  `Papers.«arxiv-2210.09080».isOpen_isSigmaCompact_of_locallyCompact_polish`,
  `Papers.«arxiv-2210.09080».isOpen_and_isFσ_of_monotone_tendsto_indicator`,
  `Papers.«arxiv-2210.09080».preimage_singleton_one_iUnion_counterexample`,
  `Papers.«arxiv-2210.09080».isClosed_and_isGδ_of_antitone_tendsto_indicator`,
  `Papers.«arxiv-2210.09080».isSigmaCompact_iff_isFσ`
* `Papers.«arxiv-2210.09080».exists_strict_monotone_continuous_tendsto_indicator`,
  `Papers.«arxiv-2210.09080».isOpen_iff_exists_monotone_continuous_tendsto_indicator`,
  `Papers.«arxiv-2210.09080».isOpen_iff_exists_monotone_continuous_tendsto_indicator_of_polish`,
  `Papers.«arxiv-2210.09080».exists_strong_compact_exhaustion_of_isOpen`,
  `Papers.«arxiv-2210.09080».IsMonotoneUncensoring`, `Papers.«arxiv-2210.09080».dyadicStep`,
  `Papers.«arxiv-2210.09080».dyadicUncensoring`,
  `Papers.«arxiv-2210.09080».isMonotoneUncensoring_dyadicUncensoring`,
  `Papers.«arxiv-2210.09080».isOpen_and_isFσ_of_exists_isMonotoneUncensoring`,
  `Papers.«arxiv-2210.09080».exists_isMonotoneUncensoring_iff_isOpen`

## Source correspondence

* `network_comparison/technical_details.tex:676–698`: `finite_prod_locallyCompact_polish`,
  `nat_prod_locallyCompact_polish`, `unitSquare_locallyCompact_polish`,
  `continuousMap_real_polishSpace`, `continuousMap_exponential_curry`
* `network_comparison/technical_details.tex:701–758` (`\label{lem:1}`, `\label{eq:Y_is_f_sigma}`,
  `\label{eq:Y_is_open}`, `\label{cor:2}`, `\label{lem:sigma-compact}`): `IsFσ`, `isFσ_def`,
  `isFσ_compl_iff_isGδ`, `isOpen_and_isFσ_of_monotone_tendsto_indicator`,
  `preimage_singleton_one_iUnion_counterexample`,
  `isClosed_and_isGδ_of_antitone_tendsto_indicator`, `isSigmaCompact_iff_isFσ`,
  `polishSpace_normal_and_open_isFσ`, `locallyCompact_polish_sigmaCompactSpace`,
  `isOpen_isSigmaCompact_of_locallyCompact_polish`
* `network_comparison/technical_details.tex:760–841` (`\label{lem:monotone_limit}` & Monotone
  Uncensorings): `exists_strict_monotone_continuous_tendsto_indicator`,
  `isOpen_iff_exists_monotone_continuous_tendsto_indicator`,
  `isOpen_iff_exists_monotone_continuous_tendsto_indicator_of_polish`,
  `exists_strong_compact_exhaustion_of_isOpen`, `IsMonotoneUncensoring`, `dyadicStep`,
  `dyadicUncensoring`, `isMonotoneUncensoring_dyadicUncensoring`,
  `isOpen_and_isFσ_of_exists_isMonotoneUncensoring`,
  `exists_isMonotoneUncensoring_iff_isOpen`

## Formalization notes

* In `network_comparison/technical_details.tex:712–714` (`\label{eq:Y_is_f_sigma}` inside the
  proof of Lemma 8.7 `\label{lem:1}`) of `arXiv:2210.09080v1`, the intermediate set identity
  `Y = ⋃_{n=1}^∞ f_n⁻¹({1})` need not hold when `f_n` converges monotonically to `1` strictly from
  below (`preimage_singleton_one_iUnion_counterexample` exhibits `f_n(x) = 1 - 2^{-(n+1)}` on
  `X = ℝ`, `Y = ℝ`, where `⋃_n f_n⁻¹({1}) = ∅ ≠ Y`). Replacing `{1}` with `[1/2, 1]` yields the
  closed-preimage identity `Y = ⋃_n f_n⁻¹([1/2, 1])`, so Lemma 8.7 itself holds in full
  generality (`isOpen_and_isFσ_of_monotone_tendsto_indicator`).
* In `network_comparison/technical_details.tex:802` of `arXiv:2210.09080v1`, writing that `ξ_0`
  is identically `1` in the dyadic construction `t_n = 2^{-n}` omits the subscript `t` in
  `ξ_{t_0} = ξ_1 = 1` (`t_0 = 2^0 = 1`), whereas as `t → 0⁺` the family approaches `Uᶜ.indicator 1`
  as stated at `:812` and `:828`.
-/

public section

namespace Papers.arxiv_2210_09080

open Filter Set Topology TopologicalSpace

noncomputable section

/-! ### `F_σ` Subsets and Generalized Edge Spaces -/

section GeneralizedEdgeSpaces

/-- A subset `s` of a topological space is `F_σ` if it is a countable union of closed subsets. -/
def IsFσ {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n
theorem isFσ_def {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsFσ s ↔ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n := Iff.rfl

/-- Every closed set is `F_σ`. -/
theorem isFσ_of_isClosed {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s) :
    IsFσ s := ⟨fun _ ↦ s, fun _ ↦ hs, (iUnion_const s).symm⟩
@[simp] theorem isFσ_empty {X : Type*} [TopologicalSpace X] : IsFσ (∅ : Set X) :=
  isFσ_of_isClosed isClosed_empty
@[simp] theorem isFσ_univ {X : Type*} [TopologicalSpace X] : IsFσ (univ : Set X) :=
  isFσ_of_isClosed isClosed_univ

/-- De Morgan duality: the complement of `s` is `F_σ` if and only if `s` is `G_δ`. -/
@[simp, grind =] theorem isFσ_compl_iff_isGδ {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsFσ sᶜ ↔ IsGδ s := by
  rw [isFσ_def, isGδ_iff_eq_iInter_nat]
  refine ⟨fun ⟨F, hF, hs⟩ ↦ ⟨fun n ↦ (F n)ᶜ, fun n ↦ (hF n).isOpen_compl, ?_⟩,
    fun ⟨U, hU, hs⟩ ↦ ⟨fun n ↦ (U n)ᶜ, fun n ↦ (hU n).isClosed_compl, ?_⟩⟩
  · rw [← compl_iUnion, ← hs, compl_compl]
  · rw [hs, compl_iInter]

/-- De Morgan duality: the complement of `s` is `G_δ` if and only if `s` is `F_σ`. -/
theorem isGδ_compl_iff_isFσ {X : Type*} [TopologicalSpace X] {s : Set X} :
    IsGδ sᶜ ↔ IsFσ s := by rw [← isFσ_compl_iff_isGδ, compl_compl]

/-- Finite discrete node sets give locally compact Polish edge spaces `ι × ι`. -/
theorem finite_prod_locallyCompact_polish (ι : Type*) [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] : LocallyCompactSpace (ι × ι) ∧ PolishSpace (ι × ι) :=
  ⟨inferInstance, inferInstance⟩

/-- The countably infinite discrete edge space `ℕ × ℕ` is locally compact Polish. -/
theorem nat_prod_locallyCompact_polish :
    LocallyCompactSpace (ℕ × ℕ) ∧ PolishSpace (ℕ × ℕ) := ⟨inferInstance, inferInstance⟩

/-- The graphon domain `[0, 1] × [0, 1]` with the Euclidean subspace topology is locally compact
Polish. -/
theorem unitSquare_locallyCompact_polish :
    LocallyCompactSpace (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ∧
      PolishSpace (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := by
  have _ : PolishSpace (Icc (0 : ℝ) 1) := isClosed_Icc.polishSpace
  exact ⟨inferInstance, inferInstance⟩

/-- On a discrete edge space `E`, every real-valued function `E → ℝ` is continuous. -/
theorem continuous_of_discreteEdgeSpace {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    (A : E → ℝ) : Continuous A := continuous_of_discreteTopology

/-- On a locally compact edge space `E`, `C(E, ℝ)` has continuous evaluation and satisfies the
exponential currying homeomorphism `C(T × E, ℝ) ≃ₜ C(T, C(E, ℝ))` for locally compact `T`. -/
theorem continuousMap_exponential_curry (T E : Type*) [TopologicalSpace T] [TopologicalSpace E]
    [LocallyCompactSpace T] [LocallyCompactSpace E] :
    Continuous (fun p : C(E, ℝ) × E ↦ p.1 p.2) ∧ Nonempty (C(T × E, ℝ) ≃ₜ C(T, C(E, ℝ))) :=
  ⟨continuous_eval, ⟨Homeomorph.curry⟩⟩

/-- If `E` is locally compact Polish, then `C(E, ℝ)` equipped with the compact-open topology is a
Polish space. -/
theorem continuousMap_real_polishSpace (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [PolishSpace E] : PolishSpace C(E, ℝ) := by
  let K : CompactExhaustion E := CompactExhaustion.choice E
  have _ : ∀ n, CompactSpace (K n) := fun n ↦ isCompact_iff_compactSpace.mp (K.isCompact n)
  have _ : ∀ n, IsCompletelyMetrizableSpace C(K n, ℝ) := fun n ↦
    (ContinuousMap.isometryEquivBoundedOfCompact (K n) ℝ).toHomeomorph
      |>.isClosedEmbedding.IsCompletelyMetrizableSpace
  let Φ : C(E, ℝ) → ∀ n : ℕ, C(K n, ℝ) := fun f n ↦ f.restrict (K n)
  have hcont : Continuous Φ := continuous_pi fun n ↦ ContinuousMap.continuous_restrict (K n)
  have hind : IsInducing Φ := by
    refine ⟨le_antisymm hcont.le_induced ?_⟩
    rw [ContinuousMap.compactOpen_eq_iInf_induced]
    refine le_iInf₂ fun S hS ↦ ?_
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hS
    let incl : C(S, K n) := ⟨fun y ↦ ⟨y.1, hn y.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hcomp_cont : Continuous (fun g : ∀ k : ℕ, C(K k, ℝ) ↦ (g n).comp incl) :=
      (ContinuousMap.continuous_precomp incl).comp (continuous_apply n)
    have hle := induced_mono (g := Φ) hcomp_cont.le_induced
    rwa [induced_compose] at hle
  have hinj : Function.Injective Φ := fun f g hfg ↦ by
    ext x; obtain ⟨n, hn⟩ := K.exists_mem x
    exact congr_arg (fun h : C(K n, ℝ) ↦ h ⟨x, hn⟩) (congr_fun hfg n)
  have hclosed : IsClosed (range Φ) := by
    have hrange : range Φ = ⋂ (n : ℕ) (x : K n),
        {g : ∀ k : ℕ, C(K k, ℝ) | g n x = g (n + 1) ⟨x.1, K.subset_succ n x.2⟩} := by
      ext g; simp only [mem_range, mem_iInter, mem_ofPred_eq]
      refine ⟨fun ⟨_, h⟩ _ _ ↦ h ▸ rfl, fun hcompat ↦ ?_⟩
      have hle : ∀ {m n : ℕ} (hmn : m ≤ n) (x : E) (hm : x ∈ K m),
          g m ⟨x, hm⟩ = g n ⟨x, K.subset hmn hm⟩ := fun {m n} hmn ↦ by
        induction hmn with
        | refl => exact fun _ _ ↦ rfl
        | @step k hmk ih => exact fun x hm ↦ (ih x hm).trans (hcompat k ⟨x, K.subset hmk hm⟩)
      let fFun : E → ℝ := fun x ↦ g (K.find x) ⟨x, K.mem_find x⟩
      have hf_eq : ∀ n (x : E) (hx : x ∈ K n), fFun x = g n ⟨x, hx⟩ := fun n x hx ↦
        hle (K.mem_iff_find_le.mp hx) x (K.mem_find x)
      have hf_cont : Continuous fFun := continuous_iff_continuousAt.mpr fun x ↦ by
        let n := K.find x + 1
        have hmem : K n ∈ 𝓝 x := mem_of_superset
          (isOpen_interior.mem_nhds (K.subset_interior_succ _ (K.mem_find x))) interior_subset
        have hcontOn : ContinuousOn fFun (K n) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heq : (K n).domRestrict fFun = g n := funext fun y ↦ hf_eq n y.1 y.2
          exact heq ▸ (g n).continuous
        exact hcontOn.continuousAt hmem
      exact ⟨⟨fFun, hf_cont⟩, funext fun n ↦ ContinuousMap.ext fun x ↦ hf_eq n x.1 x.2⟩
    rw [hrange]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun x ↦ isClosed_eq
      ((continuous_eval_const x).comp (continuous_apply n))
      ((continuous_eval_const (⟨x.1, K.subset_succ n x.2⟩ : K (n + 1))).comp
        (continuous_apply (n + 1)))
  have hce : IsClosedEmbedding Φ :=
    { toIsInducing := hind, injective := hinj, isClosed_range := hclosed }
  have _ : IsCompletelyMetrizableSpace C(E, ℝ) := hce.IsCompletelyMetrizableSpace
  exact inferInstance

/-- Every Polish space is perfectly normal (hence normal), and every open subset of a Polish
space is `F_σ`. -/
theorem polishSpace_normal_and_open_isFσ (E : Type*) [TopologicalSpace E] [PolishSpace E] :
    NormalSpace E ∧ PerfectlyNormalSpace E ∧ ∀ U : Set E, IsOpen U → IsFσ U :=
  ⟨inferInstance, inferInstance, fun _ hU ↦ isGδ_compl_iff_isFσ.mp hU.isClosed_compl.isGδ⟩

/-- Every locally compact Polish space is `σ`-compact. -/
theorem locallyCompact_polish_sigmaCompactSpace (E : Type*) [TopologicalSpace E]
    [LocallyCompactSpace E] [PolishSpace E] : SigmaCompactSpace E := inferInstance

end GeneralizedEdgeSpaces

/-! ### Pointwise Monotone Limits of Continuous Functions and `σ`-Compactness -/

section IndicatorsAndSigmaCompact

private lemma apply_eq_zero_of_monotone_tendsto_indicator {X : Type*} {Y : Set X}
    {f : ℕ → X → ℝ} (hf_mem : ∀ n x, f n x ∈ Icc (0 : ℝ) 1) (hf_mono : Monotone f)
    (hf_lim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (Y.indicator 1 x))) {x : X}
    (hx : x ∉ Y) (n : ℕ) : f n x = 0 := by
  have hlim0 : Tendsto (fun k ↦ f k x) atTop (𝓝 0) := by
    simpa [Set.indicator_of_notMem hx] using hf_lim x
  exact le_antisymm (ge_of_tendsto hlim0 (eventually_atTop.mpr ⟨n, fun _ hnk ↦ hf_mono hnk x⟩))
    (hf_mem n x).1

/-- If `f_n : X → [0, 1]` is a monotone non-decreasing sequence of continuous functions on a
topological space `X` converging pointwise to `Y.indicator 1`, then `Y = ⋃ n, f_n ⁻¹' (0, 1]`
and `Y = ⋃ n, f_n ⁻¹' [1/2, 1]`, so `Y` is both open and `F_σ`. -/
theorem isOpen_and_isFσ_of_monotone_tendsto_indicator {X : Type*} [TopologicalSpace X]
    {Y : Set X} {f : ℕ → X → ℝ} (hf_cont : ∀ n, Continuous (f n))
    (hf_mem : ∀ n x, f n x ∈ Icc (0 : ℝ) 1) (hf_mono : Monotone f)
    (hf_lim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (Y.indicator 1 x))) :
    IsOpen Y ∧ IsFσ Y := by
  have hY_open_eq : Y = ⋃ n, f n ⁻¹' Ioc (0 : ℝ) 1 := by
    ext x; simp only [mem_iUnion, mem_preimage, mem_Ioc]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hpos, _⟩ ↦ by
      by_contra hx
      linarith [apply_eq_zero_of_monotone_tendsto_indicator hf_mem hf_mono hf_lim hx n]⟩
    have hlim1 : Tendsto (fun k ↦ f k x) atTop (𝓝 1) := by
      simpa [Set.indicator_of_mem hx] using hf_lim x
    obtain ⟨n, hn⟩ := (hlim1.eventually (Ioi_mem_nhds zero_lt_one)).exists
    exact ⟨n, hn, (hf_mem n x).2⟩
  have hY_fσ_eq : Y = ⋃ n, f n ⁻¹' Icc (1 / 2 : ℝ) 1 := by
    ext x; simp only [mem_iUnion, mem_preimage, mem_Icc]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hge, _⟩ ↦ by
      by_contra hx
      linarith [apply_eq_zero_of_monotone_tendsto_indicator hf_mem hf_mono hf_lim hx n]⟩
    have hlim1 : Tendsto (fun k ↦ f k x) atTop (𝓝 1) := by
      simpa [Set.indicator_of_mem hx] using hf_lim x
    obtain ⟨n, hn⟩ := (hlim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    exact ⟨n, le_of_lt hn, (hf_mem n x).2⟩
  refine ⟨hY_open_eq ▸ isOpen_iUnion fun n ↦ ?_,
    ⟨fun n ↦ f n ⁻¹' Icc (1 / 2 : ℝ) 1, fun n ↦ isClosed_Icc.preimage (hf_cont n), hY_fσ_eq⟩⟩
  have hpre : f n ⁻¹' Ioc (0 : ℝ) 1 = f n ⁻¹' Ioi (0 : ℝ) :=
    Set.ext fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hf_mem n x).2⟩⟩
  exact hpre ▸ isOpen_Ioi.preimage (hf_cont n)

/-- Counterexample showing that the intermediate identity `Y = ⋃ n, f_n ⁻¹' {1}` need not hold
under the hypotheses of `isOpen_and_isFσ_of_monotone_tendsto_indicator` when `f_n` approaches `1`
strictly from below: for `X = ℝ`, `Y = univ`, and `f_n(x) = 1 - (1 / 2) ^ (n + 1)`, every `f_n`
is continuous, `[0, 1]`-valued, monotone in `n`, and converges pointwise to `Y.indicator 1`, yet
`⋃ n, f_n ⁻¹' {1} = ∅ ≠ Y`. -/
theorem preimage_singleton_one_iUnion_counterexample :
    let Y : Set ℝ := univ
    let f : ℕ → ℝ → ℝ := fun n _ ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)
    (∀ n, Continuous (f n)) ∧ (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧ Monotone f ∧
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (Y.indicator 1 x))) ∧
      (⋃ n, f n ⁻¹' ({1} : Set ℝ)) = ∅ ∧ (⋃ n, f n ⁻¹' ({1} : Set ℝ)) ≠ Y := by
  dsimp only
  set f : ℕ → ℝ → ℝ := fun n _ ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)
  have hpow_pos : ∀ n : ℕ, 0 < (1 / 2 : ℝ) ^ (n + 1) := fun _ ↦ by positivity
  have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := fun _ ↦
    pow_le_one₀ (by norm_num) (by norm_num)
  have hempty : (⋃ n, f n ⁻¹' ({1} : Set ℝ)) = ∅ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_exists]
    intro n
    have hlt : f n x < 1 := by dsimp only [f]; linarith [hpow_pos n]
    exact hlt.ne
  refine ⟨fun _ ↦ continuous_const, fun n _ ↦ ⟨by linarith [hpow_le n], by linarith [hpow_pos n]⟩,
    fun m n hmn _ ↦ ?_, fun x ↦ ?_, hempty, ?_⟩
  · have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hmn 1)
    dsimp only [f]; linarith
  · simp only [indicator_univ, Pi.one_apply]
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa [f] using tendsto_const_nhds.sub h0
  · rw [hempty]; exact empty_ne_univ

/-- If `g_n : X → [0, 1]` is a monotone non-increasing sequence of continuous functions on a
topological space `X` converging pointwise to `Z.indicator 1`, then `Z` is both closed and
`G_δ`. -/
theorem isClosed_and_isGδ_of_antitone_tendsto_indicator {X : Type*} [TopologicalSpace X]
    {Z : Set X} {g : ℕ → X → ℝ} (hg_cont : ∀ n, Continuous (g n))
    (hg_mem : ∀ n x, g n x ∈ Icc (0 : ℝ) 1) (hg_anti : Antitone g)
    (hg_lim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (Z.indicator 1 x))) :
    IsClosed Z ∧ IsGδ Z := by
  let f : ℕ → X → ℝ := fun n x ↦ 1 - g n x
  have hf_lim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (Zᶜ.indicator 1 x)) := fun x ↦ by
    have h1 : 1 - Z.indicator (1 : X → ℝ) x = Zᶜ.indicator (1 : X → ℝ) x := by
      by_cases hx : x ∈ Z <;> simp [hx]
    exact h1 ▸ tendsto_const_nhds.sub (hg_lim x)
  obtain ⟨hopen, hfσ⟩ := isOpen_and_isFσ_of_monotone_tendsto_indicator
    (fun n ↦ continuous_const.sub (hg_cont n))
    (fun n x ↦ ⟨sub_nonneg.mpr (hg_mem n x).2, sub_le_self 1 (hg_mem n x).1⟩)
    (fun _ _ hmn x ↦ sub_le_sub_left (hg_anti hmn x) 1) hf_lim
  exact ⟨isOpen_compl_iff.mp hopen, isFσ_compl_iff_isGδ.mp hfσ⟩

/-- In a `σ`-compact Hausdorff space `X`, a subset `Y ⊆ X` is `σ`-compact if and only if `Y` is
`F_σ`. -/
theorem isSigmaCompact_iff_isFσ {X : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    [T2Space X] {Y : Set X} : IsSigmaCompact Y ↔ IsFσ Y :=
  ⟨fun ⟨K, hK, hY⟩ ↦ ⟨K, fun n ↦ (hK n).isClosed, hY.symm⟩,
   fun ⟨F, hF, hY⟩ ↦ hY ▸ isSigmaCompact_iUnion F fun n ↦
     isSigmaCompact_univ.of_isClosed_subset (hF n) (subset_univ _)⟩

/-- Every open subset of a locally compact Polish space is `σ`-compact. -/
theorem isOpen_isSigmaCompact_of_locallyCompact_polish {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [PolishSpace E] {U : Set E} (hU : IsOpen U) : IsSigmaCompact U :=
  isSigmaCompact_iff_isFσ.mpr ((polishSpace_normal_and_open_isFσ E).2.2 U hU)

end IndicatorsAndSigmaCompact

/-! ### Approximating Open Indicators from Below and Strong Compact Exhaustions -/

section MonotoneApproximation

/-- A normal topological space in which every open set is `F_σ` is perfectly normal. -/
theorem perfectlyNormalSpace_of_normal_of_open_isFσ {E : Type*} [TopologicalSpace E]
    [NormalSpace E] (hopen : ∀ V : Set E, IsOpen V → IsFσ V) : PerfectlyNormalSpace E where
  closed_gdelta _ hs := isFσ_compl_iff_isGδ.mp (hopen _ hs.isOpen_compl)

private lemma exists_strict_urysohn_of_perfectlyNormal {E : Type*} [TopologicalSpace E]
    [PerfectlyNormalSpace E] {U F : Set E} (hU : IsOpen U) (hF : IsClosed F) (hFU : F ⊆ U) :
    ∃ g : C(E, ℝ), (∀ e, g e ∈ Icc (0 : ℝ) 1) ∧ (∀ e ∈ Uᶜ, g e = 0) ∧
      (∀ e ∈ F, g e = 1) ∧ ∀ e ∈ U \ F, g e ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨u, hu0, hu_mem⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance Uᶜ hU.isClosed_compl
  obtain ⟨v, hv0, hv_mem⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance F hF
  have hu_pos_of_mem : ∀ {e : E}, e ∈ U → 0 < u e := fun {e} heU ↦
    lt_of_le_of_ne (hu_mem e).1 (fun h0 ↦ (show e ∈ Uᶜ from hu0.symm ▸ h0.symm) heU)
  have hv_pos_of_notMem : ∀ {e : E}, e ∉ F → 0 < v e := fun {e} heF ↦
    lt_of_le_of_ne (hv_mem e).1 (fun h0 ↦ heF (show e ∈ F from hv0.symm ▸ h0.symm))
  have hsum_pos : ∀ e : E, 0 < u e + v e := fun e ↦ by
    by_cases heU : e ∈ U
    · linarith [hu_pos_of_mem heU, (hv_mem e).1]
    · linarith [hv_pos_of_notMem (fun h ↦ heU (hFU h)), (hu_mem e).1]
  let g : C(E, ℝ) := ⟨fun e ↦ u e / (u e + v e),
    u.continuous.div (u.continuous.add v.continuous) fun e ↦ (hsum_pos e).ne'⟩
  refine ⟨g, fun e ↦ ⟨div_nonneg (hu_mem e).1 (hsum_pos e).le,
    (div_le_one (hsum_pos e)).mpr (le_add_of_nonneg_right (hv_mem e).1)⟩,
    fun e heUc ↦ ?_, fun e heF ↦ ?_, fun e heUF ↦ ?_⟩
  · have hu_eq : u e = 0 := show e ∈ u ⁻¹' {0} from hu0 ▸ heUc
    simp [g, hu_eq]
  · have hv_eq : v e = 0 := show e ∈ v ⁻¹' {0} from hv0 ▸ heF
    have hpos : 0 < u e := by simpa [hv_eq] using hsum_pos e
    simp [g, hv_eq, div_self hpos.ne']
  · exact ⟨div_pos (hu_pos_of_mem heUF.1) (hsum_pos e),
      (div_lt_one (hsum_pos e)).mpr (by linarith [hv_pos_of_notMem heUF.2])⟩

/-- On a normal space where every open set is `F_σ`, every open set `U` admits an increasing
sequence of closed subsets `F_n` with `⋃ n, F_n = U` and a monotone sequence `f : ℕ → C(E, ℝ)`
valued in `[0, 1]` that vanishes on `Uᶜ`, equals `1` on `F_n`, lies strictly in `(0, 1)` on
`U \ F_n`, and converges pointwise to `U.indicator 1`. -/
theorem exists_strict_monotone_continuous_tendsto_indicator {E : Type*} [TopologicalSpace E]
    [NormalSpace E] (hopen : ∀ V : Set E, IsOpen V → IsFσ V) {U : Set E} (hU : IsOpen U) :
    ∃ (F : ℕ → Set E) (f : ℕ → C(E, ℝ)),
      Monotone F ∧ (∀ n, IsClosed (F n)) ∧ (⋃ n, F n) = U ∧
      (∀ n e, f n e ∈ Icc (0 : ℝ) 1) ∧ Monotone f ∧
      (∀ n, ∀ e ∈ Uᶜ, f n e = 0) ∧ (∀ n, ∀ e ∈ F n, f n e = 1) ∧
      (∀ n, ∀ e ∈ U \ F n, f n e ∈ Ioo (0 : ℝ) 1) ∧
      ∀ e, Tendsto (fun n ↦ f n e) atTop (𝓝 (U.indicator 1 e)) := by
  let _ : PerfectlyNormalSpace E := perfectlyNormalSpace_of_normal_of_open_isFσ hopen
  obtain ⟨F₀, hF₀_closed, hF₀_union⟩ := hopen U hU
  let F : ℕ → Set E := fun n ↦ ⋃ k ≤ n, F₀ k
  have hF_mono : Monotone F := fun _ _ hmn _ he ↦ by
    simp only [F, mem_iUnion] at he ⊢; rcases he with ⟨k, hkm, hk⟩; exact ⟨k, hkm.trans hmn, hk⟩
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦
    (finite_le_nat n).isClosed_biUnion fun k _ ↦ hF₀_closed k
  have hF_union : (⋃ n, F n) = U := by
    ext e; simp only [F, mem_iUnion]
    exact ⟨fun ⟨_, k, _, he⟩ ↦ hF₀_union ▸ mem_iUnion.mpr ⟨k, he⟩,
      fun he ↦ by obtain ⟨k, hk⟩ := mem_iUnion.mp (hF₀_union ▸ he); exact ⟨k, k, le_rfl, hk⟩⟩
  choose g hg_mem hg_Uc hg_Fn hg_diff using fun n ↦
    exists_strict_urysohn_of_perfectlyNormal hU (hF_closed n) (hF_union ▸ subset_iUnion F n)
  let f : ℕ → C(E, ℝ) := Nat.rec (g 0) fun n fn ↦ fn ⊔ g (n + 1)
  have hf_succ : ∀ n e, f (n + 1) e = max (f n e) (g (n + 1) e) := fun _ _ ↦ rfl
  have hf_props : ∀ n, (∀ e, f n e ∈ Icc (0 : ℝ) 1) ∧ (∀ e ∈ Uᶜ, f n e = 0) ∧
      (∀ e ∈ F n, f n e = 1) ∧ ∀ e ∈ U \ F n, f n e ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    induction n with
    | zero => exact ⟨hg_mem 0, hg_Uc 0, hg_Fn 0, hg_diff 0⟩
    | succ n ih =>
      rcases ih with ⟨hmem, hUc, _, hdiff⟩
      refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩ <;> rw [hf_succ]
      · exact ⟨le_max_of_le_left (hmem e).1, max_le (hmem e).2 (hg_mem (n + 1) e).2⟩
      · rw [hUc e he, hg_Uc (n + 1) e he, max_self]
      · rw [hg_Fn (n + 1) e he, max_eq_right (hmem e).2]
      · have he_prev : e ∈ U \ F n := ⟨he.1, fun h ↦ he.2 (hF_mono (Nat.le_succ n) h)⟩
        exact ⟨lt_max_of_lt_left (hdiff e he_prev).1,
          max_lt (hdiff e he_prev).2 (hg_diff (n + 1) e he).2⟩
  have hf_mono : Monotone f :=
    monotone_nat_of_le_succ fun n ↦ ContinuousMap.le_def.mpr fun e ↦ le_max_left _ _
  refine ⟨F, f, hF_mono, hF_closed, hF_union, fun n e ↦ (hf_props n).1 e, hf_mono,
    fun n e he ↦ (hf_props n).2.1 e he, fun n e he ↦ (hf_props n).2.2.1 e he,
    fun n e he ↦ (hf_props n).2.2.2 e he, fun e ↦ ?_⟩
  by_cases he : e ∈ U
  · obtain ⟨N, hN⟩ := mem_iUnion.mp (hF_union.symm ▸ he)
    rw [indicator_of_mem he, Pi.one_apply]
    exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
      (hf_props n).2.2.1 e (hF_mono hn hN)
  · rw [indicator_of_notMem he]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ((hf_props n).2.1 e he).symm)

/-- On a normal space where every open subset is `F_σ`, a subset `U` is open if and only if
`U.indicator 1` is the monotone pointwise limit of a sequence of `[0, 1]`-valued continuous
functions. -/
theorem isOpen_iff_exists_monotone_continuous_tendsto_indicator {E : Type*} [TopologicalSpace E]
    [NormalSpace E] (hopen : ∀ V : Set E, IsOpen V → IsFσ V) {U : Set E} :
    IsOpen U ↔ ∃ f : ℕ → C(E, ℝ), (∀ n e, f n e ∈ Icc (0 : ℝ) 1) ∧ Monotone f ∧
      ∀ e, Tendsto (fun n ↦ f n e) atTop (𝓝 (U.indicator 1 e)) :=
  ⟨fun hU ↦ by
    obtain ⟨_, f, _, _, _, hf_mem, hf_mono, _, _, _, hf_lim⟩ :=
      exists_strict_monotone_continuous_tendsto_indicator hopen hU
    exact ⟨f, hf_mem, hf_mono, hf_lim⟩,
   fun ⟨f, hf_mem, hf_mono, hf_lim⟩ ↦
    (isOpen_and_isFσ_of_monotone_tendsto_indicator (fun n ↦ (f n).continuous) hf_mem
      hf_mono hf_lim).1⟩

/-- On any Polish space `E`, a subset `U` is open if and only if `U.indicator 1` is the monotone
pointwise limit of a sequence of `[0, 1]`-valued continuous functions. -/
theorem isOpen_iff_exists_monotone_continuous_tendsto_indicator_of_polish {E : Type*}
    [TopologicalSpace E] [PolishSpace E] {U : Set E} :
    IsOpen U ↔ ∃ f : ℕ → C(E, ℝ), (∀ n e, f n e ∈ Icc (0 : ℝ) 1) ∧ Monotone f ∧
      ∀ e, Tendsto (fun n ↦ f n e) atTop (𝓝 (U.indicator 1 e)) :=
  isOpen_iff_exists_monotone_continuous_tendsto_indicator (polishSpace_normal_and_open_isFσ E).2.2

/-- Every open subset `U` of a locally compact Polish space `E` admits a strong compact
exhaustion `K : ℕ → Set E` with each `K n` compact, `K n ⊆ interior (K (n + 1))`, and
`⋃ n, K n = U` (where the interior in `U` and in `E` coincide). -/
theorem exists_strong_compact_exhaustion_of_isOpen {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [PolishSpace E] {U : Set E} (hU : IsOpen U) :
    ∃ K : ℕ → Set E, Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧
      (∀ n, K n ⊆ interior (K (n + 1))) ∧ (⋃ n, K n) = U := by
  have _ : LocallyCompactSpace U := hU.locallyCompactSpace
  have _ : PolishSpace U := hU.polishSpace
  let K' : CompactExhaustion U := CompactExhaustion.choice U
  let K : ℕ → Set E := fun n ↦ Subtype.val '' (K' n)
  refine ⟨K, fun _ _ hmn ↦ image_mono (K'.subset hmn),
    fun n ↦ (K'.isCompact n).image continuous_subtype_val,
    fun n ↦ Subtype.coe_image_subset U (K' n), fun n ↦ ?_, ?_⟩
  · exact (image_mono (K'.subset_interior_succ n)).trans (interior_maximal
      (image_mono interior_subset) (hU.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior))
  · dsimp only [K]; rw [← image_iUnion, K'.iUnion_eq, Subtype.coe_image_univ]

end MonotoneApproximation

/-! ### Continuous Monotone Uncensoring Families -/

section MonotoneUncensoring

/-- A continuous monotone uncensoring of a subset `U ⊆ E` is a family `ξ : ℝ → E → ℝ` indexed by
`t ∈ [0, 1]` that is continuous in `E` for every `t ∈ (0, 1]`, jointly continuous on
`(0, 1] × E`, valued in `[0, 1]`, monotonically non-decreasing in `t` on `[0, 1]`, equal to and
right-continuous at `t = 0` with value `Uᶜ.indicator 1`, and equal to and left-continuous at
`t = 1` with value `1`. -/
def IsMonotoneUncensoring {E : Type*} [TopologicalSpace E] (U : Set E) (ξ : ℝ → E → ℝ) : Prop :=
  (∀ ⦃t : ℝ⦄, t ∈ Ioc 0 1 → Continuous (ξ t)) ∧
    ContinuousOn (fun p : ℝ × E ↦ ξ p.1 p.2) (Ioc 0 1 ×ˢ univ) ∧
    (∀ ⦃t : ℝ⦄, t ∈ Icc 0 1 → ∀ e : E, ξ t e ∈ Icc 0 1) ∧
    ξ 0 = Uᶜ.indicator 1 ∧
    (∀ e : E, Tendsto (fun t ↦ ξ t e) (𝓝[>] 0) (𝓝 (Uᶜ.indicator 1 e))) ∧
    ξ 1 = 1 ∧
    (∀ e : E, Tendsto (fun t ↦ ξ t e) (𝓝[<] 1) (𝓝 1)) ∧
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Icc 0 1 → t₂ ∈ Icc 0 1 → t₁ ≤ t₂ → ∀ e : E, ξ t₁ e ≤ ξ t₂ e

theorem isMonotoneUncensoring_def {E : Type*} [TopologicalSpace E] (U : Set E) (ξ : ℝ → E → ℝ) :
    IsMonotoneUncensoring U ξ ↔
      (∀ ⦃t : ℝ⦄, t ∈ Ioc 0 1 → Continuous (ξ t)) ∧
        ContinuousOn (fun p : ℝ × E ↦ ξ p.1 p.2) (Ioc 0 1 ×ˢ univ) ∧
        (∀ ⦃t : ℝ⦄, t ∈ Icc 0 1 → ∀ e : E, ξ t e ∈ Icc 0 1) ∧
        ξ 0 = Uᶜ.indicator 1 ∧
        (∀ e : E, Tendsto (fun t ↦ ξ t e) (𝓝[>] 0) (𝓝 (Uᶜ.indicator 1 e))) ∧
        ξ 1 = 1 ∧
        (∀ e : E, Tendsto (fun t ↦ ξ t e) (𝓝[<] 1) (𝓝 1)) ∧
        ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Icc 0 1 → t₂ ∈ Icc 0 1 → t₁ ≤ t₂ → ∀ e : E, ξ t₁ e ≤ ξ t₂ e :=
  Iff.rfl

/-- Dyadic time step `t_n = 2^{-n} = (1 / 2) ^ n` on `(0, 1]`. -/
def dyadicStep (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
theorem dyadicStep_def (n : ℕ) : dyadicStep n = (1 / 2 : ℝ) ^ n := (rfl)
@[simp, grind =] theorem dyadicStep_zero : dyadicStep 0 = 1 := by simp [dyadicStep]
theorem dyadicStep_eq_zpow (n : ℕ) : dyadicStep n = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [dyadicStep_def, one_div, inv_pow, zpow_neg, zpow_natCast]

private lemma dyadicStep_pos (n : ℕ) : 0 < dyadicStep n := by rw [dyadicStep_def]; positivity
private lemma dyadicStep_le_one (n : ℕ) : dyadicStep n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
private lemma dyadicStep_succ (n : ℕ) : dyadicStep (n + 1) = dyadicStep n / 2 := by
  rw [dyadicStep_def, pow_succ, dyadicStep_def]; ring
private lemma dyadicStep_sub_succ (n : ℕ) :
    dyadicStep n - dyadicStep (n + 1) = dyadicStep (n + 1) := by rw [dyadicStep_succ]; ring
private lemma dyadicStep_anti : StrictAnti dyadicStep :=
  strictAnti_nat_of_succ_lt fun n ↦ by rw [dyadicStep_succ]; linarith [dyadicStep_pos n]
private lemma tendsto_dyadicStep : Tendsto dyadicStep atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
private lemma exists_dyadicStep_succ_le {t : ℝ} (ht : 0 < t) :
    ∃ m : ℕ, dyadicStep (m + 1) ≤ t := by
  obtain ⟨m, hm⟩ := ((tendsto_dyadicStep.comp (tendsto_add_atTop_nat 1)).eventually
    (Iio_mem_nhds ht)).exists
  exact ⟨m, le_of_lt hm⟩

private def uncensorNode {E : Type*} (f : ℕ → E → ℝ) : ℕ → E → ℝ
  | 0 => 1 | m + 1 => fun e ↦ 1 - f m e

private def uncensorPiece {E : Type*} (f : ℕ → E → ℝ) (m : ℕ) (t : ℝ) (e : E) : ℝ :=
  ((dyadicStep (m + 1) - t) / (dyadicStep (m + 1) - dyadicStep m)) * uncensorNode f m e +
    (((dyadicStep (m + 1) - dyadicStep m) - (dyadicStep (m + 1) - t)) /
      (dyadicStep (m + 1) - dyadicStep m)) * uncensorNode f (m + 1) e

private lemma uncensorPiece_eq_linear {E : Type*} (f : ℕ → E → ℝ) (m : ℕ) (t : ℝ) (e : E) :
    uncensorPiece f m t e =
      ((t - dyadicStep (m + 1)) / dyadicStep (m + 1)) * uncensorNode f m e +
        ((dyadicStep m - t) / dyadicStep (m + 1)) * uncensorNode f (m + 1) e := by
  have hden : dyadicStep (m + 1) - dyadicStep m = -dyadicStep (m + 1) := by
    linarith [dyadicStep_sub_succ m]
  have hm2 : dyadicStep m = 2 * dyadicStep (m + 1) := by linarith [dyadicStep_sub_succ m]
  have hpos : dyadicStep (m + 1) ≠ 0 := (dyadicStep_pos (m + 1)).ne'
  dsimp only [uncensorPiece]; rw [hden, hm2]; field_simp [hpos]; ring

private lemma uncensorPiece_left {E : Type*} (f : ℕ → E → ℝ) (m : ℕ) (e : E) :
    uncensorPiece f m (dyadicStep (m + 1)) e = uncensorNode f (m + 1) e := by
  rw [uncensorPiece_eq_linear, sub_self, zero_div, zero_mul, zero_add, dyadicStep_sub_succ,
    div_self (dyadicStep_pos (m + 1)).ne', one_mul]
private lemma uncensorPiece_right {E : Type*} (f : ℕ → E → ℝ) (m : ℕ) (e : E) :
    uncensorPiece f m (dyadicStep m) e = uncensorNode f m e := by
  rw [uncensorPiece_eq_linear, dyadicStep_sub_succ, div_self (dyadicStep_pos (m + 1)).ne',
    one_mul, sub_self, zero_div, zero_mul, add_zero]

/-- Explicit dyadic piecewise-linear uncensoring `ξ : ℝ → E → ℝ` constructed from a sequence
`f : ℕ → E → ℝ` approximating `U.indicator 1` from below: `ξ_0 = Uᶜ.indicator 1`, `ξ_1 = 1`,
`ξ_{2^{-(m+1)}} = 1 - f_m`, and `ξ_t` interpolates linearly on each dyadic interval
`[2^{-(m+1)}, 2^{-m}]` (clamped outside `[0, 1]`). -/
def dyadicUncensoring {E : Type*} (U : Set E) (f : ℕ → E → ℝ) (t : ℝ) (e : E) : ℝ := by
  classical
  exact if ht0 : t ≤ 0 then Uᶜ.indicator 1 e
    else if 1 ≤ t then 1
    else uncensorPiece f (Nat.find (exists_dyadicStep_succ_le (not_le.mp ht0))) t e

private lemma dyadicUncensoring_eq_piece {E : Type*} (U : Set E) (f : ℕ → E → ℝ) (m : ℕ)
    {t : ℝ} (ht : t ∈ Icc (dyadicStep (m + 1)) (dyadicStep m)) (e : E) :
    dyadicUncensoring U f t e = uncensorPiece f m t e := by
  classical
  have ht_pos : 0 < t := (dyadicStep_pos (m + 1)).trans_le ht.1
  have ht_not_le0 : ¬ t ≤ 0 := not_le.mpr ht_pos
  by_cases ht1 : 1 ≤ t
  · have hm0 : m = 0 := by
      by_contra hm; have h12 : dyadicStep 1 = 1 / 2 := by simp [dyadicStep]
      linarith [ht.2, dyadicStep_anti.antitone (Nat.one_le_iff_ne_zero.mpr hm)]
    subst hm0; obtain rfl : t = 1 := le_antisymm (ht.2.trans_eq dyadicStep_zero) ht1
    have hr : uncensorPiece f 0 1 e = 1 := by simpa [uncensorNode] using uncensorPiece_right f 0 e
    rw [hr]; simp [dyadicUncensoring, ht_not_le0]
  · simp only [dyadicUncensoring, ht_not_le0, ↓reduceDIte, ht1, ↓reduceIte]
    set k := Nat.find (exists_dyadicStep_succ_le ht_pos)
    have hk_le : dyadicStep (k + 1) ≤ t := Nat.find_spec (exists_dyadicStep_succ_le ht_pos)
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · congr 1; refine le_antisymm (Nat.find_min' _ ht.1) ?_
      by_contra hlt_km; linarith [dyadicStep_anti.antitone (Nat.succ_le_of_lt (not_le.mp hlt_km))]
    · cases m with
      | zero => exact (ht1 dyadicStep_zero.ge).elim
      | succ n =>
        have hkn : k = n := le_antisymm (Nat.find_min' _ le_rfl) (by
          by_contra hlt_kn; linarith [dyadicStep_anti (Nat.succ_lt_succ (not_le.mp hlt_kn))])
        rw [hkn, uncensorPiece_left, uncensorPiece_right]

@[simp] theorem dyadicUncensoring_zero {E : Type*} (U : Set E) (f : ℕ → E → ℝ) :
    dyadicUncensoring U f 0 = Uᶜ.indicator 1 := by classical ext e; simp [dyadicUncensoring]
@[simp] theorem dyadicUncensoring_one {E : Type*} (U : Set E) (f : ℕ → E → ℝ) :
    dyadicUncensoring U f 1 = 1 := by classical ext e; simp [dyadicUncensoring]
@[simp] theorem dyadicUncensoring_dyadicStep_succ {E : Type*} (U : Set E) (f : ℕ → E → ℝ) (m : ℕ)
    (e : E) : dyadicUncensoring U f (dyadicStep (m + 1)) e = 1 - f m e := by
  rw [dyadicUncensoring_eq_piece U f m ⟨le_rfl, (dyadicStep_anti (Nat.lt_succ_self m)).le⟩ e,
    uncensorPiece_left]; rfl

/-- For any monotone sequence `f : ℕ → E → ℝ` of continuous `[0, 1]`-valued functions converging
pointwise to `U.indicator 1`, `dyadicUncensoring U f` is a continuous monotone uncensoring of
`U`. -/
theorem isMonotoneUncensoring_dyadicUncensoring {E : Type*} [TopologicalSpace E] {U : Set E}
    {f : ℕ → E → ℝ} (hf_cont : ∀ n, Continuous (f n)) (hf_mem : ∀ n e, f n e ∈ Icc (0 : ℝ) 1)
    (hf_mono : Monotone f)
    (hf_lim : ∀ e, Tendsto (fun n ↦ f n e) atTop (𝓝 (U.indicator 1 e))) :
    IsMonotoneUncensoring U (dyadicUncensoring U f) := by
  have hnode_cont : ∀ m, Continuous (uncensorNode f m) := fun
    | 0 => continuous_const | m + 1 => continuous_const.sub (hf_cont m)
  have hnode_mem : ∀ m e, uncensorNode f m e ∈ Icc (0 : ℝ) 1 := fun
    | 0, _ => ⟨zero_le_one, le_rfl⟩
    | m + 1, e => ⟨sub_nonneg.mpr (hf_mem m e).2, sub_le_self 1 (hf_mem m e).1⟩
  have hnode_anti : ∀ e, Antitone (fun m ↦ uncensorNode f m e) := fun e ↦
    antitone_nat_of_succ_le fun
      | 0 => sub_le_self 1 (hf_mem 0 e).1
      | m + 1 => sub_le_sub_left (hf_mono (Nat.le_succ m) e) 1
  have hnode_ge_ind : ∀ m e, Uᶜ.indicator 1 e ≤ uncensorNode f m e := fun m e ↦ by
    by_cases he : e ∈ U
    · rw [indicator_of_notMem (fun h : e ∈ Uᶜ ↦ h he)]; exact (hnode_mem m e).1
    · rw [indicator_of_mem (mem_compl he) (1 : E → ℝ)]
      cases m with
      | zero => exact le_rfl
      | succ m =>
        have h0 := apply_eq_zero_of_monotone_tendsto_indicator hf_mem hf_mono hf_lim he m
        change (1 : ℝ) ≤ 1 - f m e; linarith
  have hpiece_cont : ∀ m, Continuous (fun p : ℝ × E ↦ uncensorPiece f m p.1 p.2) := fun m ↦ by
    simp only [uncensorPiece_eq_linear]
    exact (((continuous_fst.sub continuous_const).div_const _).mul
      ((hnode_cont m).comp continuous_snd)).add
      (((continuous_const.sub continuous_fst).div_const _).mul
        ((hnode_cont (m + 1)).comp continuous_snd))
  have hcover :
      ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → ∃ m, t ∈ Icc (dyadicStep (m + 1)) (dyadicStep m) := by
    intro t ht; classical
    refine ⟨Nat.find (exists_dyadicStep_succ_le ht.1),
      Nat.find_spec (exists_dyadicStep_succ_le ht.1), ?_⟩
    cases hm : Nat.find (exists_dyadicStep_succ_le ht.1) with
    | zero => simpa using ht.2
    | succ k =>
      have hklt : k < Nat.find (exists_dyadicStep_succ_le ht.1) := hm ▸ Nat.lt_succ_self k
      exact le_of_lt (not_le.mp (Nat.find_min (exists_dyadicStep_succ_le ht.1) hklt))
  have hpiece_mono : ∀ m ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → ∀ e,
      uncensorPiece f m t₁ e ≤ uncensorPiece f m t₂ e := fun m t₁ t₂ hle e ↦ by
    have hd : 0 < dyadicStep (m + 1) := dyadicStep_pos (m + 1)
    have hdiff : 0 ≤ uncensorNode f m e - uncensorNode f (m + 1) e :=
      sub_nonneg.mpr (hnode_anti e (Nat.le_succ m))
    have hlin : ∀ t, uncensorPiece f m t e = uncensorNode f (m + 1) e +
        ((t - dyadicStep (m + 1)) / dyadicStep (m + 1)) *
          (uncensorNode f m e - uncensorNode f (m + 1) e) := fun t ↦ by
      rw [uncensorPiece_eq_linear]
      have hpos : dyadicStep (m + 1) ≠ 0 := hd.ne'
      have hstep : dyadicStep m = 2 * dyadicStep (m + 1) := by linarith [dyadicStep_sub_succ m]
      rw [hstep]; field_simp [hpos]; ring
    rw [hlin t₁, hlin t₂]; gcongr
  have hmono_all : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 → t₁ ≤ t₂ →
      ∀ e, dyadicUncensoring U f t₁ e ≤ dyadicUncensoring U f t₂ e := fun t₁ t₂ ht₁ ht₂ hle e ↦ by
    rcases ht₁.1.eq_or_lt with rfl | ht₁_pos
    · rcases ht₂.1.eq_or_lt with rfl | ht₂_pos
      · exact le_rfl
      · obtain ⟨m₂, hm₂⟩ := hcover ⟨ht₂_pos, ht₂.2⟩
        rw [dyadicUncensoring_zero, dyadicUncensoring_eq_piece U f m₂ hm₂]
        exact (hnode_ge_ind (m₂ + 1) e).trans
          ((uncensorPiece_left f m₂ e).symm.trans_le (hpiece_mono m₂ hm₂.1 e))
    · obtain ⟨m₁, hm₁⟩ := hcover ⟨ht₁_pos, ht₁.2⟩
      obtain ⟨m₂, hm₂⟩ := hcover ⟨ht₁_pos.trans_le hle, ht₂.2⟩
      rw [dyadicUncensoring_eq_piece U f m₁ hm₁, dyadicUncensoring_eq_piece U f m₂ hm₂]
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · have hle_step := dyadicStep_anti.antitone (Nat.succ_le_of_lt hlt)
        have hteq : t₁ = t₂ := le_antisymm hle (hm₂.2.trans (hle_step.trans hm₁.1))
        subst hteq
        rw [← dyadicUncensoring_eq_piece U f m₁ hm₁, ← dyadicUncensoring_eq_piece U f m₂ hm₂]
      · exact hpiece_mono m₁ hle e
      · exact (hpiece_mono m₁ hm₁.2 e).trans <| (uncensorPiece_right f m₁ e).trans_le <|
          (hnode_anti e (Nat.succ_le_of_lt hgt)).trans <|
            (uncensorPiece_left f m₂ e).symm.trans_le (hpiece_mono m₂ hm₂.1 e)
  have hcontOn_fin : ∀ N : ℕ, ContinuousOn (fun p : ℝ × E ↦ dyadicUncensoring U f p.1 p.2)
      (Icc (dyadicStep (N + 1)) 1 ×ˢ univ) := fun N ↦ by
    induction N with
    | zero =>
      rw [show (1 : ℝ) = dyadicStep 0 from dyadicStep_zero.symm]
      exact (hpiece_cont 0).continuousOn.congr fun ⟨t, e⟩ ⟨ht, _⟩ ↦
        dyadicUncensoring_eq_piece U f 0 ht e
    | succ N ih =>
      have hunion : Icc (dyadicStep (N + 2)) 1 ×ˢ (univ : Set E) =
          (Icc (dyadicStep (N + 1)) 1 ×ˢ univ) ∪
            (Icc (dyadicStep (N + 2)) (dyadicStep (N + 1)) ×ˢ univ) := by
        rw [← union_prod, union_comm]; congr 1
        exact (Icc_union_Icc_eq_Icc (dyadicStep_anti (Nat.lt_succ_self (N + 1))).le
          (dyadicStep_le_one (N + 1))).symm
      rw [hunion]
      exact ContinuousOn.union_of_isClosed ih
        ((hpiece_cont (N + 1)).continuousOn.congr fun ⟨t, e⟩ ⟨ht, _⟩ ↦
          dyadicUncensoring_eq_piece U f (N + 1) ht e)
        (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
  refine ⟨fun t ht ↦ ?_, fun p hp ↦ ?_, fun t ht e ↦ ?_, dyadicUncensoring_zero U f,
    fun e ↦ ?_, dyadicUncensoring_one U f, fun e ↦ ?_, hmono_all⟩
  · obtain ⟨m, hm⟩ := hcover ht
    rw [funext (dyadicUncensoring_eq_piece U f m hm)]
    exact (hpiece_cont m).comp (continuous_const.prodMk continuous_id)
  · obtain ⟨m, hm⟩ := exists_dyadicStep_succ_le hp.1.1
    have hlt : dyadicStep (m + 2) < p.1 :=
      (dyadicStep_anti (Nat.lt_succ_self (m + 1))).trans_le hm
    have hmem_nhds : Icc (dyadicStep (m + 2)) 1 ×ˢ (univ : Set E) ∈
        𝓝[Ioc (0 : ℝ) 1 ×ˢ univ] p := mem_nhdsWithin.mpr
      ⟨Ioi (dyadicStep (m + 2)) ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hlt, trivial⟩,
        fun ⟨_, _⟩ ⟨⟨ht_gt, _⟩, ⟨_, ht_le1⟩, _⟩ ↦ ⟨⟨le_of_lt ht_gt, ht_le1⟩, trivial⟩⟩
    exact ((hcontOn_fin (m + 1)) p ⟨⟨le_of_lt hlt, hp.1.2⟩, trivial⟩).mono_of_mem_nhdsWithin
      hmem_nhds
  · refine ⟨?_, by simpa using hmono_all ht ⟨zero_le_one, le_rfl⟩ ht.2 e⟩
    have h0 := hmono_all ⟨le_rfl, zero_le_one⟩ ht ht.1 e
    rw [dyadicUncensoring_zero] at h0
    exact (indicator_nonneg (fun _ _ ↦ zero_le_one) e).trans h0
  · have hlim_node : Tendsto (fun m : ℕ ↦ dyadicUncensoring U f (dyadicStep (m + 1)) e) atTop
        (𝓝 (Uᶜ.indicator 1 e)) := by
      simp only [dyadicUncensoring_dyadicStep_succ]
      have h1 : 1 - U.indicator (1 : E → ℝ) e = Uᶜ.indicator (1 : E → ℝ) e := by
        by_cases he : e ∈ U <;> simp [he]
      exact h1 ▸ tendsto_const_nhds.sub (hf_lim e)
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨M, hMZ⟩ := Metric.tendsto_atTop.mp hlim_node ε hε
    have hM := hMZ M le_rfl
    refine ⟨dyadicStep (M + 1), dyadicStep_pos (M + 1), fun t ht_pos ht_dist ↦ ?_⟩
    have ht_lt : t < dyadicStep (M + 1) := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_lt ht_pos, ht_lt.le.trans (dyadicStep_le_one (M + 1))⟩
    have hlo : Uᶜ.indicator 1 e ≤ dyadicUncensoring U f t e := by
      simpa using hmono_all ⟨le_rfl, zero_le_one⟩ ht_Icc ht_Icc.1 e
    have hhi : dyadicUncensoring U f t e ≤ dyadicUncensoring U f (dyadicStep (M + 1)) e :=
      hmono_all ht_Icc ⟨(dyadicStep_pos (M + 1)).le, dyadicStep_le_one (M + 1)⟩ ht_lt.le e
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlo.trans hhi))] at hM; linarith
  · have hcont_t : Continuous (fun t ↦ uncensorPiece f 0 t e) :=
      (hpiece_cont 0).comp (continuous_id.prodMk continuous_const)
    have hval : uncensorPiece f 0 1 e = 1 := by
      simpa [uncensorNode] using uncensorPiece_right f 0 e
    have htend : Tendsto (fun t ↦ uncensorPiece f 0 t e) (𝓝 1) (𝓝 (uncensorPiece f 0 1 e)) :=
      hcont_t.continuousAt.tendsto
    rw [hval] at htend
    refine (htend.mono_left nhdsWithin_le_nhds).congr' ?_
    have hmem : Ioc (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := mem_nhdsWithin.mpr
      ⟨Ioi (1 / 2 : ℝ), isOpen_Ioi, by norm_num, fun _ ht ↦ ⟨ht.1, le_of_lt ht.2⟩⟩
    filter_upwards [hmem] with t ht
    have hstep1 : dyadicStep 1 = 1 / 2 := by simp [dyadicStep]
    exact (dyadicUncensoring_eq_piece U f 0 ⟨hstep1 ▸ ht.1.le, dyadicStep_zero ▸ ht.2⟩ e).symm

/-- On any topological space `E`, if `U ⊆ E` admits a continuous monotone uncensoring `ξ`, then
`U` must be both open and `F_σ`. -/
theorem isOpen_and_isFσ_of_exists_isMonotoneUncensoring {E : Type*} [TopologicalSpace E]
    {U : Set E} (h : ∃ ξ, IsMonotoneUncensoring U ξ) : IsOpen U ∧ IsFσ U := by
  rcases h with ⟨ξ, hcont, _, hmem, _, hlim0, _, _, hmono⟩
  let g : ℕ → E → ℝ := fun n e ↦ ξ (dyadicStep (n + 1)) e
  have hg_Ioc : ∀ n, dyadicStep (n + 1) ∈ Ioc (0 : ℝ) 1 := fun n ↦
    ⟨dyadicStep_pos (n + 1), dyadicStep_le_one (n + 1)⟩
  have hg_Icc : ∀ n, dyadicStep (n + 1) ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨(hg_Ioc n).1.le, (hg_Ioc n).2⟩
  obtain ⟨hUc_closed, hUc_gδ⟩ := isClosed_and_isGδ_of_antitone_tendsto_indicator
    (g := g) (fun n ↦ hcont (hg_Ioc n)) (fun n e ↦ hmem (hg_Icc n) e)
    (fun _ _ hmn e ↦
      hmono (hg_Icc _) (hg_Icc _) (dyadicStep_anti.antitone (Nat.add_le_add_right hmn 1)) e)
    fun e ↦ (hlim0 e).comp <| tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_dyadicStep.comp (tendsto_add_atTop_nat 1),
        Eventually.of_forall fun n ↦ dyadicStep_pos (n + 1)⟩
  exact ⟨isClosed_compl_iff.mp hUc_closed, isGδ_compl_iff_isFσ.mp hUc_gδ⟩

/-- On any Polish space `E` (and in particular on any locally compact Polish generalized edge
space), a subset `U ⊆ E` admits a continuous monotone uncensoring if and only if `U` is open. -/
theorem exists_isMonotoneUncensoring_iff_isOpen {E : Type*} [TopologicalSpace E]
    [PolishSpace E] {U : Set E} :
    (∃ ξ, IsMonotoneUncensoring U ξ) ↔ IsOpen U := by
  refine ⟨fun h ↦ (isOpen_and_isFσ_of_exists_isMonotoneUncensoring h).1, fun hU ↦ ?_⟩
  obtain ⟨f, hf_mem, hf_mono, hf_lim⟩ :=
    isOpen_iff_exists_monotone_continuous_tendsto_indicator_of_polish.mp hU
  exact ⟨dyadicUncensoring U fun n e ↦ f n e,
    isMonotoneUncensoring_dyadicUncensoring (fun n ↦ (f n).continuous) hf_mem hf_mono hf_lim⟩

end MonotoneUncensoring

end

end Papers.arxiv_2210_09080

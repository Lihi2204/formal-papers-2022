module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, Z. Naghdi,
   "Subspace-hypercyclic conditional type operators on $L^p$-spaces", arXiv:2211.07939,
   https://arxiv.org/abs/2211.07939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# $\sigma$-Finite Conditional Expectation on $L^p$-Spaces

This module constructs the genuine conditional expectation operator $E^{\mathcal{A}}$ for
functions that are locally integrable on a $\sigma$-finite sub-$\sigma$-algebra
$\mathcal{A} = m \le m_0$ (with $\sigma$-finite restricted measure $\mu|_{\mathcal{A}}$) on
possibly infinite $\sigma$-finite measure spaces $(X, \Sigma, \mu)$, where Mathlib's global
`MeasureTheory.condExp` defaults to $0$ on non-integrable functions in $L^p(\Sigma)$
($1 < p \le \infty$).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_07939.IsLocallyIntegrableOnSubalgebra`: Local $\mu$-integrability on all
  $\mathcal{A}$-measurable sets of finite measure.
- `Papers.arxiv_2211_07939.sigmaCondExp`: Conditional expectation $E^{\mathcal{A}}(f)$ defined
  via disjoint finite-measure $\mathcal{A}$-shells exhausting $X$.
- `Papers.arxiv_2211_07939.sigmaCondExp_mul_of_aestronglyMeasurable_right`: Pull-out property
  $E^{\mathcal{A}}(u g) = E^{\mathcal{A}}(u) g$ for $\mathcal{A}$-measurable $g$.
- `Papers.arxiv_2211_07939.eLpNorm_sigmaCondExp_le_eLpNorm`: $L^p$-contractivity
  $\|E^{\mathcal{A}}(f)\|_p \le \|f\|_p$ for $1 \le p \le \infty$.
- `Papers.arxiv_2211_07939.sigmaCondExpCLM`: Continuous linear contractive projection
  $E^{\mathcal{A}} : L^p(\Sigma) \to L^p(\Sigma)$ onto $L^p(\mathcal{A})$ for $1 \le p \le \infty$.
-/

public section

namespace Papers.arxiv_2211_07939

open MeasureTheory Filter Topology Set
open scoped ENNReal

section SigmaFiniteCondExp

variable {X : Type*} {m m₀ : MeasurableSpace X}

/-! ## Local Integrability on a Sub-$\sigma$-Algebra -/

/-- A function $f : X \to \mathbb{R}$ is locally integrable on a sub-$\sigma$-algebra $m \le m_0$
with respect to $\mu$ if $f$ is $\mu$-integrable on every $m$-measurable set $s$ with
$\mu(s) < \infty$. -/
def IsLocallyIntegrableOnSubalgebra (hm : m ≤ m₀) (μ : @Measure X m₀) (f : X → ℝ) : Prop :=
  let _ := hm
  ∀ s : Set X, MeasurableSet[m] s → μ s < ⊤ → IntegrableOn f s μ

@[simp]
lemma isLocallyIntegrableOnSubalgebra_iff {hm : m ≤ m₀} {μ : @Measure X m₀} {f : X → ℝ} :
    IsLocallyIntegrableOnSubalgebra hm μ f ↔
      ∀ s : Set X, MeasurableSet[m] s → μ s < ⊤ → IntegrableOn f s μ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

lemma isLocallyIntegrableOnSubalgebra_def (hm : m ≤ m₀) (μ : @Measure X m₀) (f : X → ℝ) :
    IsLocallyIntegrableOnSubalgebra hm μ f =
      (∀ s : Set X, MeasurableSet[m] s → μ s < ⊤ → IntegrableOn f s μ) :=
  propext isLocallyIntegrableOnSubalgebra_iff

lemma IsLocallyIntegrableOnSubalgebra.of_memLp {hm : m ≤ m₀} {μ : @Measure X m₀} {f : X → ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) : IsLocallyIntegrableOnSubalgebra hm μ f := by
  intro s _ hμs
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rw [Measure.restrict_apply_univ]; exact hμs⟩
  exact (hf.restrict s).integrable hp

lemma IsLocallyIntegrableOnSubalgebra.of_integrable {hm : m ≤ m₀} {μ : @Measure X m₀}
    {f : X → ℝ} (hf : Integrable f μ) : IsLocallyIntegrableOnSubalgebra hm μ f :=
  fun _ _ _ ↦ hf.integrableOn

lemma IsLocallyIntegrableOnSubalgebra.const {hm : m ≤ m₀} {μ : @Measure X m₀} (c : ℝ) :
    IsLocallyIntegrableOnSubalgebra hm μ (fun _ ↦ c) :=
  fun _ _ hμs ↦ integrableOn_const hμs.ne

lemma IsLocallyIntegrableOnSubalgebra.add {hm : m ≤ m₀} {μ : @Measure X m₀} {f g : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f)
    (hg : IsLocallyIntegrableOnSubalgebra hm μ g) : IsLocallyIntegrableOnSubalgebra hm μ (f + g) :=
  fun s hs hμs ↦ (hf s hs hμs).add (hg s hs hμs)

lemma IsLocallyIntegrableOnSubalgebra.sub {hm : m ≤ m₀} {μ : @Measure X m₀} {f g : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f)
    (hg : IsLocallyIntegrableOnSubalgebra hm μ g) : IsLocallyIntegrableOnSubalgebra hm μ (f - g) :=
  fun s hs hμs ↦ (hf s hs hμs).sub (hg s hs hμs)

lemma IsLocallyIntegrableOnSubalgebra.smul {hm : m ≤ m₀} {μ : @Measure X m₀} {f : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f) (c : ℝ) :
    IsLocallyIntegrableOnSubalgebra hm μ (c • f) :=
  fun s hs hμs ↦ (hf s hs hμs).smul c

lemma IsLocallyIntegrableOnSubalgebra.neg {hm : m ≤ m₀} {μ : @Measure X m₀} {f : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f) : IsLocallyIntegrableOnSubalgebra hm μ (-f) :=
  fun s hs hμs ↦ (hf s hs hμs).neg

lemma IsLocallyIntegrableOnSubalgebra.congr_ae {hm : m ≤ m₀} {μ : @Measure X m₀} {f g : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f) (hfg : f =ᵐ[μ] g) :
    IsLocallyIntegrableOnSubalgebra hm μ g :=
  fun s hs hμs ↦ (hf s hs hμs).congr_fun_ae hfg.restrict

private lemma IsLocallyIntegrableOnSubalgebra.integrable_indicator
    {hm : m ≤ m₀} {μ : @Measure X m₀} {f : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f) {s : Set X} (hs : MeasurableSet[m] s)
    (hμs : μ s < ⊤) : Integrable (s.indicator f) μ :=
  (integrable_indicator_iff (hm s hs)).mpr (hf s hs hμs)

private lemma IsLocallyIntegrableOnSubalgebra.indicator
    {hm : m ≤ m₀} {μ : @Measure X m₀} {f : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f) {t : Set X} (ht : MeasurableSet[m₀] t) :
    IsLocallyIntegrableOnSubalgebra hm μ (t.indicator f) :=
  fun s hs hμs ↦ (hf s hs hμs).indicator ht

private lemma aestronglyMeasurable_sub_indicator {μ : @Measure X m₀} {g : X → ℝ}
    (hg : AEStronglyMeasurable[m] g μ) {s : Set X} (hs : MeasurableSet[m] s) :
    AEStronglyMeasurable[m] (s.indicator g) μ := by
  refine ⟨s.indicator (hg.mk g), hg.stronglyMeasurable_mk.indicator hs, ?_⟩
  filter_upwards [hg.ae_eq_mk] with x hx
  by_cases hxs : x ∈ s <;> simp [hxs, hx]

/-! ## Disjoint Finite-Measure Shells on $m$ -/

private noncomputable def disjointShell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] : ℕ → Set X
  | 0 => @spanningSets X m (μ.trim hm) _ 0
  | k + 1 => @spanningSets X m (μ.trim hm) _ (k + 1) \ @spanningSets X m (μ.trim hm) _ k

private lemma measurableSet_disjointShell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (k : ℕ) : MeasurableSet[m] (disjointShell hm μ k) := by
  cases k with
  | zero => exact @measurableSet_spanningSets X m (μ.trim hm) _ 0
  | succ n =>
    exact (@measurableSet_spanningSets X m (μ.trim hm) _ (n + 1)).diff
      (@measurableSet_spanningSets X m (μ.trim hm) _ n)

private lemma disjointShell_subset_spanningSets (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (k : ℕ) :
    disjointShell hm μ k ⊆ @spanningSets X m (μ.trim hm) _ k := by
  cases k with | zero => exact Subset.rfl | succ _ => exact Set.sdiff_subset

private lemma disjoint_disjointShell_of_lt (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] {i j : ℕ} (hlt : i < j) :
    Disjoint (disjointShell hm μ i) (disjointShell hm μ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [Set.disjoint_left]
  intro x hxi hxk
  exact hxk.2 (monotone_spanningSets (μ := μ.trim hm) (Nat.le_add_right i k)
    (disjointShell_subset_spanningSets hm μ i hxi))

private lemma disjoint_disjointShell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] :
    Pairwise fun i j ↦ Disjoint (disjointShell hm μ i) (disjointShell hm μ j) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact disjoint_disjointShell_of_lt hm μ hlt
  · exact absurd rfl hij
  · exact (disjoint_disjointShell_of_lt hm μ hgt).symm

private lemma exists_unique_mem_disjointShell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (x : X) : ∃! k : ℕ, x ∈ disjointShell hm μ k := by
  classical
  have hex : ∃ n : ℕ, x ∈ @spanningSets X m (μ.trim hm) _ n :=
    Set.mem_iUnion.mp (by rw [@iUnion_spanningSets X m (μ.trim hm) _]; trivial)
  have hmem : x ∈ disjointShell hm μ (Nat.find hex) := by
    cases hk : Nat.find hex with
    | zero => have h0 := Nat.find_spec hex; rw [hk] at h0; exact h0
    | succ n =>
      have h1 := Nat.find_spec hex; rw [hk] at h1
      exact ⟨h1, Nat.find_min hex (hk ▸ Nat.lt_succ_self n)⟩
  exact ⟨Nat.find hex, hmem, fun j hj ↦ by
    by_contra hne; exact Set.disjoint_left.mp (disjoint_disjointShell hm μ hne) hj hmem⟩

private lemma iUnion_disjointShell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] : ⋃ k : ℕ, disjointShell hm μ k = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦
    Set.mem_iUnion.mpr (exists_unique_mem_disjointShell hm μ x).exists

private lemma measure_disjointShell_lt_top (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (k : ℕ) : μ (disjointShell hm μ k) < ⊤ := by
  calc μ (disjointShell hm μ k)
      ≤ μ (@spanningSets X m (μ.trim hm) _ k) :=
        measure_mono (disjointShell_subset_spanningSets hm μ k)
    _ = (μ.trim hm) (@spanningSets X m (μ.trim hm) _ k) :=
        (trim_measurableSet_eq hm (@measurableSet_spanningSets X m (μ.trim hm) _ k)).symm
    _ < ⊤ := @measure_spanningSets_lt_top X m (μ.trim hm) _ k

/-! ## $\sigma$-Finite Conditional Expectation -/

/-- The $\sigma$-finite conditional expectation $E^{\mathcal{A}}(f)$ of $f : X \to \mathbb{R}$
with respect to a $\sigma$-finite sub-$\sigma$-algebra $\mathcal{A} = m \le m_0$, defined by
pasting the local conditional expectations $\mu[\mathbf{1}_{B_k} f \mid m]$ over a disjoint
exhaustion $\{B_k\}_{k \in \mathbb{N}} \subseteq \mathcal{A}$ with $\mu(B_k) < \infty$. -/
noncomputable def sigmaCondExp (hm : m ≤ m₀) (μ : @Measure X m₀) (f : X → ℝ) (x : X) : ℝ := by
  classical
  exact if _h : SigmaFinite (μ.trim hm) then
    ∑' k : ℕ, (disjointShell hm μ k).indicator (μ[(disjointShell hm μ k).indicator f | m]) x
  else 0

theorem sigmaCondExp_of_not_sigmaFinite (hm : m ≤ m₀) (μ : @Measure X m₀)
    (h : ¬ SigmaFinite (μ.trim hm)) (f : X → ℝ) : sigmaCondExp hm μ f = 0 := by
  ext x; rw [sigmaCondExp]; split_ifs; rfl

private lemma sigmaCondExp_eq_on_disjointShell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (f : X → ℝ) {k : ℕ} {x : X} (hx : x ∈ disjointShell hm μ k) :
    sigmaCondExp hm μ f x = (μ[(disjointShell hm μ k).indicator f | m]) x := by
  rw [sigmaCondExp]; split_ifs
  rw [tsum_eq_single k]
  · exact Set.indicator_of_mem hx _
  · intro j hj
    exact Set.indicator_of_notMem (Set.disjoint_right.mp (disjoint_disjointShell hm μ hj) hx) _

private lemma sigmaCondExp_ae_eq_condExp_on_shell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (f : X → ℝ) (k : ℕ) :
    sigmaCondExp hm μ f =ᵐ[μ.restrict (disjointShell hm μ k)]
      μ[(disjointShell hm μ k).indicator f | m] :=
  ae_restrict_of_forall_mem (hm _ (measurableSet_disjointShell hm μ k))
    fun _ hx ↦ sigmaCondExp_eq_on_disjointShell hm μ f hx

private lemma ae_of_forall_restrict_disjointShell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] {P : X → Prop}
    (hP : ∀ k : ℕ, ∀ᵐ x ∂(μ.restrict (disjointShell hm μ k)), P x) : ∀ᵐ x ∂μ, P x := by
  have h1 : ∀ k : ℕ, ∀ᵐ x ∂μ, x ∈ disjointShell hm μ k → P x :=
    fun k ↦ (ae_restrict_iff' (hm _ (measurableSet_disjointShell hm μ k))).mp (hP k)
  filter_upwards [ae_all_iff.mpr h1] with x hx
  rcases (exists_unique_mem_disjointShell hm μ x).exists with ⟨k, hk⟩
  exact hx k hk

private lemma sigmaCondExp_ae_eq_of_shell (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] {f g : X → ℝ}
    (h : ∀ k : ℕ, μ[(disjointShell hm μ k).indicator f | m] =ᵐ[μ]
      (disjointShell hm μ k).indicator g) : sigmaCondExp hm μ f =ᵐ[μ] g := by
  refine ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_
  filter_upwards [sigmaCondExp_ae_eq_condExp_on_shell hm μ f k, ae_restrict_of_ae (h k),
    ae_restrict_mem (hm _ (measurableSet_disjointShell hm μ k))] with x hfx hce hxB
  rw [hfx, hce, Set.indicator_of_mem hxB]

theorem stronglyMeasurable_sigmaCondExp (hm : m ≤ m₀) (μ : @Measure X m₀) (f : X → ℝ) :
    StronglyMeasurable[m] (sigmaCondExp hm μ f) := by
  by_cases h : SigmaFinite (μ.trim hm)
  · let g : ℕ → X → ℝ := fun k ↦
      (disjointShell hm μ k).indicator (μ[(disjointShell hm μ k).indicator f | m])
    have hg_meas : ∀ k : ℕ, StronglyMeasurable[m] (g k) :=
      fun k ↦ stronglyMeasurable_condExp.indicator (measurableSet_disjointShell hm μ k)
    have hsum_meas : ∀ N : ℕ, StronglyMeasurable[m] (fun x ↦ ∑ k ∈ Finset.range N, g k x) := by
      intro N
      have h1 : (fun x ↦ ∑ k ∈ Finset.range N, g k x) = ∑ k ∈ Finset.range N, g k := by
        ext x; simp
      rw [h1]
      exact Finset.stronglyMeasurable_sum (Finset.range N) (fun k _ ↦ hg_meas k)
    refine stronglyMeasurable_of_tendsto (m := m) atTop hsum_meas
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    rcases (exists_unique_mem_disjointShell hm μ x).exists with ⟨k₀, hk₀⟩
    have hsingle : HasSum (fun k ↦ g k x) (g k₀ x) :=
      hasSum_single k₀ fun k hk ↦ Set.indicator_of_notMem
        (Set.disjoint_right.mp (disjoint_disjointShell hm μ hk) hk₀) _
    have hval : sigmaCondExp hm μ f x = g k₀ x := by
      rw [sigmaCondExp]; split_ifs; exact hsingle.tsum_eq
    rw [hval]
    exact hsingle.tendsto_sum_nat
  · rw [sigmaCondExp_of_not_sigmaFinite hm μ h f]
    exact stronglyMeasurable_const

theorem sigmaCondExp_ae_eq_condExp {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} (hf : Integrable f μ) :
    sigmaCondExp hm μ f =ᵐ[μ] μ[f | m] :=
  sigmaCondExp_ae_eq_of_shell hm μ fun k ↦ condExp_indicator hf (measurableSet_disjointShell hm μ k)

theorem sigmaCondExp_congr_ae {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f g : X → ℝ} (h : f =ᵐ[μ] g) :
    sigmaCondExp hm μ f =ᵐ[μ] sigmaCondExp hm μ g := by
  refine ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_
  have hind : (disjointShell hm μ k).indicator f =ᵐ[μ] (disjointShell hm μ k).indicator g := by
    filter_upwards [h] with x hx; by_cases hxB : x ∈ disjointShell hm μ k <;> simp [hxB, hx]
  filter_upwards [sigmaCondExp_ae_eq_condExp_on_shell hm μ f k,
    sigmaCondExp_ae_eq_condExp_on_shell hm μ g k,
    ae_restrict_of_ae (condExp_congr_ae hind)] with x hxf hxg hxce
  rw [hxf, hxg, hxce]

theorem sigmaCondExp_indicator {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {s : Set X} (hs : MeasurableSet[m] s)
    {f : X → ℝ} (hf : IsLocallyIntegrableOnSubalgebra hm μ f) :
    sigmaCondExp hm μ (s.indicator f) =ᵐ[μ] s.indicator (sigmaCondExp hm μ f) := by
  refine ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_
  have hBk_int := hf.integrable_indicator (measurableSet_disjointShell hm μ k)
    (measure_disjointShell_lt_top hm μ k)
  have hce : μ[(disjointShell hm μ k).indicator (s.indicator f) | m] =ᵐ[μ]
      s.indicator (μ[(disjointShell hm μ k).indicator f | m]) := by
    rw [Set.indicator_indicator, Set.inter_comm, ← Set.indicator_indicator]
    exact condExp_indicator hBk_int hs
  filter_upwards [sigmaCondExp_ae_eq_condExp_on_shell hm μ (s.indicator f) k,
    sigmaCondExp_ae_eq_condExp_on_shell hm μ f k, ae_restrict_of_ae hce] with x hxs hxf hxce
  rw [hxs, hxce]; by_cases hx : x ∈ s <;> simp [hx, hxf]

private lemma indicator_sigmaCondExp_ae_eq_condExp {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} (hf : IsLocallyIntegrableOnSubalgebra hm μ f)
    {s : Set X} (hs : MeasurableSet[m] s) (hμs : μ s < ⊤) :
    s.indicator (sigmaCondExp hm μ f) =ᵐ[μ] μ[s.indicator f | m] :=
  (sigmaCondExp_indicator hs hf).symm.trans
    (sigmaCondExp_ae_eq_condExp (hf.integrable_indicator hs hμs))

theorem integrableOn_sigmaCondExp {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} (hf : IsLocallyIntegrableOnSubalgebra hm μ f)
    {s : Set X} (hs : MeasurableSet[m] s) (hμs : μ s < ⊤) :
    IntegrableOn (sigmaCondExp hm μ f) s μ :=
  (integrable_indicator_iff (hm s hs)).mp
    (integrable_condExp.congr (indicator_sigmaCondExp_ae_eq_condExp hf hs hμs).symm)

theorem setIntegral_sigmaCondExp {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} (hf : IsLocallyIntegrableOnSubalgebra hm μ f)
    {s : Set X} (hs : MeasurableSet[m] s) (hμs : μ s < ⊤) :
    ∫ x in s, sigmaCondExp hm μ f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator (hm s hs),
    integral_congr_ae (indicator_sigmaCondExp_ae_eq_condExp hf hs hμs),
    integral_condExp hm, integral_indicator (hm s hs)]

theorem ae_eq_sigmaCondExp_of_forall_setIntegral_eq {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f g : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f) (hg_meas : AEStronglyMeasurable[m] g μ)
    (hg_int : IsLocallyIntegrableOnSubalgebra hm μ g)
    (hg_eq : ∀ s, MeasurableSet[m] s → μ s < ⊤ → ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ) :
    g =ᵐ[μ] sigmaCondExp hm μ f := by
  refine ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_
  have hBk_meas := measurableSet_disjointShell hm μ k
  have hBk_fin := measure_disjointShell_lt_top hm μ k
  have hg_ae : (disjointShell hm μ k).indicator g =ᵐ[μ]
      μ[(disjointShell hm μ k).indicator f | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (hf.integrable_indicator hBk_meas hBk_fin)
      (fun s hs hμs ↦ hg_int.indicator (hm _ hBk_meas) s hs hμs)
      (fun s hs _ ↦ ?_) (aestronglyMeasurable_sub_indicator hg_meas hBk_meas)
    rw [setIntegral_indicator (hm _ hBk_meas), setIntegral_indicator (hm _ hBk_meas)]
    exact hg_eq (s ∩ disjointShell hm μ k) (hs.inter hBk_meas)
      ((measure_mono Set.inter_subset_right).trans_lt hBk_fin)
  filter_upwards [ae_restrict_of_ae hg_ae, sigmaCondExp_ae_eq_condExp_on_shell hm μ f k,
    ae_restrict_mem (hm _ hBk_meas)] with x hxg hxs hxB
  rw [← Set.indicator_of_mem hxB g, hxg, hxs]

theorem sigmaCondExp_add {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f g : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f)
    (hg : IsLocallyIntegrableOnSubalgebra hm μ g) :
    sigmaCondExp hm μ (f + g) =ᵐ[μ] sigmaCondExp hm μ f + sigmaCondExp hm μ g := by
  refine ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_
  have hBk_meas := measurableSet_disjointShell hm μ k
  have hBk_fin := measure_disjointShell_lt_top hm μ k
  have hind : (disjointShell hm μ k).indicator (f + g) =
      (disjointShell hm μ k).indicator f + (disjointShell hm μ k).indicator g := by
    ext x; by_cases hx : x ∈ disjointShell hm μ k <;> simp [hx]
  have hce : μ[(disjointShell hm μ k).indicator (f + g) | m] =ᵐ[μ]
      μ[(disjointShell hm μ k).indicator f | m] + μ[(disjointShell hm μ k).indicator g | m] :=
    hind ▸ condExp_add (hf.integrable_indicator hBk_meas hBk_fin)
      (hg.integrable_indicator hBk_meas hBk_fin) m
  filter_upwards [sigmaCondExp_ae_eq_condExp_on_shell hm μ (f + g) k,
    sigmaCondExp_ae_eq_condExp_on_shell hm μ f k,
    sigmaCondExp_ae_eq_condExp_on_shell hm μ g k, ae_restrict_of_ae hce] with x hfg hfx hgx hxce
  simp only [Pi.add_apply] at hxce ⊢; rw [hfg, hxce, hfx, hgx]

theorem sigmaCondExp_smul {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] (c : ℝ) (f : X → ℝ) :
    sigmaCondExp hm μ (c • f) =ᵐ[μ] c • sigmaCondExp hm μ f := by
  refine ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_
  have hind : (disjointShell hm μ k).indicator (c • f) =
      c • (disjointShell hm μ k).indicator f := by
    ext x; by_cases hx : x ∈ disjointShell hm μ k <;> simp [hx]
  have hce : μ[(disjointShell hm μ k).indicator (c • f) | m] =ᵐ[μ]
      c • μ[(disjointShell hm μ k).indicator f | m] :=
    hind ▸ condExp_smul c ((disjointShell hm μ k).indicator f) m
  filter_upwards [sigmaCondExp_ae_eq_condExp_on_shell hm μ (c • f) k,
    sigmaCondExp_ae_eq_condExp_on_shell hm μ f k, ae_restrict_of_ae hce] with x hcf hfx hxce
  simp only [Pi.smul_apply] at hxce ⊢; rw [hcf, hxce, hfx]

theorem sigmaCondExp_neg {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] (f : X → ℝ) : sigmaCondExp hm μ (-f) =ᵐ[μ] -sigmaCondExp hm μ f := by
  simpa using sigmaCondExp_smul (hm := hm) (-1) f

theorem sigmaCondExp_sub {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f g : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f)
    (hg : IsLocallyIntegrableOnSubalgebra hm μ g) :
    sigmaCondExp hm μ (f - g) =ᵐ[μ] sigmaCondExp hm μ f - sigmaCondExp hm μ g := by
  rw [sub_eq_add_neg]
  refine (sigmaCondExp_add hf hg.neg).trans ?_
  filter_upwards [sigmaCondExp_neg (hm := hm) g] with x hx
  simp [Pi.add_apply, hx, sub_eq_add_neg]

theorem sigmaCondExp_of_aestronglyMeasurable {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} (hfm : AEStronglyMeasurable[m] f μ)
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f) : sigmaCondExp hm μ f =ᵐ[μ] f :=
  sigmaCondExp_ae_eq_of_shell hm μ fun k ↦ condExp_of_aestronglyMeasurable' hm
    (aestronglyMeasurable_sub_indicator hfm (measurableSet_disjointShell hm μ k))
    (hf.integrable_indicator (measurableSet_disjointShell hm μ k)
      (measure_disjointShell_lt_top hm μ k))

theorem sigmaCondExp_const_one {hm : m ≤ m₀} {μ : @Measure X m₀} [SigmaFinite (μ.trim hm)] :
    sigmaCondExp hm μ (fun _ ↦ (1 : ℝ)) =ᵐ[μ] fun _ ↦ 1 :=
  sigmaCondExp_of_aestronglyMeasurable aestronglyMeasurable_const
    (IsLocallyIntegrableOnSubalgebra.const 1)

theorem sigmaCondExp_mono {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f g : X → ℝ}
    (hf : IsLocallyIntegrableOnSubalgebra hm μ f)
    (hg : IsLocallyIntegrableOnSubalgebra hm μ g) (hfg : f ≤ᵐ[μ] g) :
    sigmaCondExp hm μ f ≤ᵐ[μ] sigmaCondExp hm μ g := by
  refine ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_
  have hBk_meas := measurableSet_disjointShell hm μ k
  have hBk_fin := measure_disjointShell_lt_top hm μ k
  have hind_le : (disjointShell hm μ k).indicator f ≤ᵐ[μ] (disjointShell hm μ k).indicator g := by
    filter_upwards [hfg] with x hx; exact Set.indicator_le_indicator' fun _ ↦ hx
  have hce : μ[(disjointShell hm μ k).indicator f | m] ≤ᵐ[μ]
      μ[(disjointShell hm μ k).indicator g | m] :=
    condExp_mono (hf.integrable_indicator hBk_meas hBk_fin)
      (hg.integrable_indicator hBk_meas hBk_fin) hind_le
  filter_upwards [sigmaCondExp_ae_eq_condExp_on_shell hm μ f k,
    sigmaCondExp_ae_eq_condExp_on_shell hm μ g k, ae_restrict_of_ae hce] with x hfx hgx hxce
  rw [hfx, hgx]; exact hxce

theorem sigmaCondExp_nonneg {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} (hf : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] sigmaCondExp hm μ f := by
  refine ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_
  have hind_nonneg : 0 ≤ᵐ[μ] (disjointShell hm μ k).indicator f := by
    filter_upwards [hf] with x hx; exact Set.indicator_nonneg (fun _ _ ↦ hx) x
  filter_upwards [sigmaCondExp_ae_eq_condExp_on_shell hm μ f k,
    ae_restrict_of_ae (condExp_nonneg hind_nonneg)] with x hfx hxce
  change 0 ≤ sigmaCondExp hm μ f x; rw [hfx]; exact hxce

/-! ## Pull-Out Property -/

theorem sigmaCondExp_mul_of_aestronglyMeasurable_right {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {u g : X → ℝ} (hg_meas : AEStronglyMeasurable[m] g μ)
    (hu : IsLocallyIntegrableOnSubalgebra hm μ u)
    (hug : IsLocallyIntegrableOnSubalgebra hm μ (fun x ↦ u x * g x)) :
    sigmaCondExp hm μ (fun x ↦ u x * g x) =ᵐ[μ] fun x ↦ sigmaCondExp hm μ u x * g x := by
  let g' : X → ℝ := hg_meas.mk g
  have hg'_meas : StronglyMeasurable[m] g' := hg_meas.stronglyMeasurable_mk
  have hgg' : g =ᵐ[μ] g' := hg_meas.ae_eq_mk
  have hug' : IsLocallyIntegrableOnSubalgebra hm μ (fun x ↦ u x * g' x) :=
    hug.congr_ae (by filter_upwards [hgg'] with x hx; rw [hx])
  have h_step : ∀ k M : ℕ, ∀ᵐ x ∂μ,
      x ∈ disjointShell hm μ k ∩ {y : X | |g' y| ≤ (M : ℝ)} →
        sigmaCondExp hm μ (fun y ↦ u y * g' y) x = sigmaCondExp hm μ u x * g' x := by
    intro k M
    let E : Set X := disjointShell hm μ k ∩ {y : X | |g' y| ≤ (M : ℝ)}
    have hE_meas : MeasurableSet[m] E := (measurableSet_disjointShell hm μ k).inter
      (measurableSet_le (continuous_abs.measurable.comp hg'_meas.measurable) measurable_const)
    have hE_fin : μ E < ⊤ :=
      (measure_mono Set.inter_subset_left).trans_lt (measure_disjointShell_lt_top hm μ k)
    have hmul_eq : E.indicator (fun y ↦ u y * g' y) = E.indicator u * E.indicator g' := by
      ext y; by_cases hy : y ∈ E <;> simp [hy]
    have hpull : μ[E.indicator u * E.indicator g' | m] =ᵐ[μ]
        μ[E.indicator u | m] * E.indicator g' :=
      condExp_mul_of_stronglyMeasurable_right (hg'_meas.indicator hE_meas)
        (hmul_eq ▸ hug'.integrable_indicator hE_meas hE_fin)
        (hu.integrable_indicator hE_meas hE_fin)
    have hE_sub : ∀ h : X → ℝ, IsLocallyIntegrableOnSubalgebra hm μ h →
        μ[E.indicator h | m] =ᵐ[μ] E.indicator (sigmaCondExp hm μ h) := by
      intro h hh
      have h_eq_ind : E.indicator h = E.indicator ((disjointShell hm μ k).indicator h) := by
        rw [Set.indicator_indicator, Set.inter_eq_left.mpr Set.inter_subset_left]
      rw [h_eq_ind]
      refine (condExp_indicator (hh.integrable_indicator (measurableSet_disjointShell hm μ k)
        (measure_disjointShell_lt_top hm μ k)) hE_meas).trans
        (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ E
      · simp only [Set.indicator_of_mem hy]
        exact (sigmaCondExp_eq_on_disjointShell hm μ h hy.1).symm
      · simp only [Set.indicator_of_notMem hy]
    filter_upwards [hpull, hE_sub (fun y ↦ u y * g' y) hug', hE_sub u hu] with x h1 h2 h3 hxE
    rw [← hmul_eq] at h1
    have h1' : (μ[E.indicator (fun y ↦ u y * g' y) | m]) x =
        (μ[E.indicator u | m]) x * E.indicator g' x := h1
    rw [h2, h3] at h1'
    simpa [E, Set.indicator_of_mem hxE] using h1'
  have h_all : ∀ᵐ x ∂μ,
      sigmaCondExp hm μ (fun y ↦ u y * g' y) x = sigmaCondExp hm μ u x * g' x := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun M ↦ h_step k M] with x hx
    rcases (exists_unique_mem_disjointShell hm μ x).exists with ⟨k, hk⟩
    rcases exists_nat_ge |g' x| with ⟨M, hM⟩
    exact hx k M ⟨hk, hM⟩
  have h_lhs : sigmaCondExp hm μ (fun y ↦ u y * g y) =ᵐ[μ]
      sigmaCondExp hm μ (fun y ↦ u y * g' y) :=
    sigmaCondExp_congr_ae (by filter_upwards [hgg'] with x hx; rw [hx])
  filter_upwards [h_lhs, h_all, hgg'] with x hlhs hall hgx
  rw [hlhs, hall, hgx]

/-! ## $L^p$ Contractivity and Continuous Linear Projection -/

theorem eLpNorm_sigmaCondExp_le_eLpNorm {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (sigmaCondExp hm μ f) p μ ≤ eLpNorm f p μ := by
  by_cases hf_meas : AEStronglyMeasurable f μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf_meas]; exact le_top
  have h_sc_meas : AEStronglyMeasurable (sigmaCondExp hm μ f) μ :=
    (stronglyMeasurable_sigmaCondExp hm μ f).mono hm |>.aestronglyMeasurable
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [eLpNorm_exponent_top h_sc_meas]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_forall_restrict_disjointShell hm μ fun k ↦ ?_)
    have h_ce_le : eLpNorm (μ[(disjointShell hm μ k).indicator f | m]) ⊤ μ ≤ eLpNorm f ⊤ μ := by
      refine (eLpNorm_condExp_le_eLpNorm ((disjointShell hm μ k).indicator f) le_top).trans ?_
      refine eLpNorm_mono_eNorm
        (hf_meas.indicator (hm _ (measurableSet_disjointShell hm μ k))) fun x ↦ ?_
      by_cases hx : x ∈ disjointShell hm μ k <;> simp [hx]
    have hae : ∀ᵐ x ∂μ, ‖(μ[(disjointShell hm μ k).indicator f | m]) x‖ₑ ≤ eLpNorm f ⊤ μ := by
      filter_upwards [ae_le_eLpNormEssSup (f := μ[(disjointShell hm μ k).indicator f | m])
        (μ := μ)] with x hx
      exact hx.trans (eLpNormEssSup_le_eLpNorm_top.trans h_ce_le)
    filter_upwards [sigmaCondExp_ae_eq_condExp_on_shell hm μ f k,
      ae_restrict_of_ae hae] with x hfx hxle
    rw [hfx]; exact hxle
  · have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0] at hp; exact absurd hp (by simp)
    have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top h_sc_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_meas]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have h_shell : ∀ k : ℕ,
        ∫⁻ x in disjointShell hm μ k, ‖sigmaCondExp hm μ f x‖ₑ ^ p.toReal ∂μ ≤
          ∫⁻ x in disjointShell hm μ k, ‖f x‖ₑ ^ p.toReal ∂μ := by
      intro k
      have hBk_meas := hm _ (measurableSet_disjointShell hm μ k)
      have h_eq1 : ∫⁻ x in disjointShell hm μ k, ‖sigmaCondExp hm μ f x‖ₑ ^ p.toReal ∂μ =
          ∫⁻ x in disjointShell hm μ k,
            ‖(μ[(disjointShell hm μ k).indicator f | m]) x‖ₑ ^ p.toReal ∂μ :=
        setLIntegral_congr_fun hBk_meas fun x hx ↦ by
          rw [sigmaCondExp_eq_on_disjointShell hm μ f hx]
      have h_le3 : ∫⁻ x, ‖(μ[(disjointShell hm μ k).indicator f | m]) x‖ₑ ^ p.toReal ∂μ ≤
          ∫⁻ x, ‖(disjointShell hm μ k).indicator f x‖ₑ ^ p.toReal ∂μ := by
        have hce : eLpNorm (μ[(disjointShell hm μ k).indicator f | m]) p μ ≤
            eLpNorm ((disjointShell hm μ k).indicator f) p μ :=
          eLpNorm_condExp_le_eLpNorm ((disjointShell hm μ k).indicator f) hp
        have hce_pow := ENNReal.rpow_le_rpow hce hpr_pos.le
        rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
            (stronglyMeasurable_condExp.mono hm |>.aestronglyMeasurable),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hf_meas.indicator hBk_meas),
          one_div, ENNReal.rpow_inv_rpow hpr_pos.ne', ENNReal.rpow_inv_rpow hpr_pos.ne'] at hce_pow
      have h_eq4 : ∫⁻ x, ‖(disjointShell hm μ k).indicator f x‖ₑ ^ p.toReal ∂μ =
          ∫⁻ x in disjointShell hm μ k, ‖f x‖ₑ ^ p.toReal ∂μ := by
        have hind : (fun x ↦ ‖(disjointShell hm μ k).indicator f x‖ₑ ^ p.toReal) =
            (disjointShell hm μ k).indicator (fun x ↦ ‖f x‖ₑ ^ p.toReal) := by
          ext x
          by_cases hx : x ∈ disjointShell hm μ k <;> simp [hx, ENNReal.zero_rpow_of_pos hpr_pos]
        rw [hind, lintegral_indicator hBk_meas]
      exact h_eq1.trans_le ((setLIntegral_le_lintegral _ _).trans (h_le3.trans_eq h_eq4))
    calc ∫⁻ x, ‖sigmaCondExp hm μ f x‖ₑ ^ p.toReal ∂μ
        = ∫⁻ x in ⋃ k : ℕ, disjointShell hm μ k, ‖sigmaCondExp hm μ f x‖ₑ ^ p.toReal ∂μ := by
            rw [iUnion_disjointShell, Measure.restrict_univ]
      _ = ∑' k : ℕ, ∫⁻ x in disjointShell hm μ k, ‖sigmaCondExp hm μ f x‖ₑ ^ p.toReal ∂μ :=
            lintegral_iUnion (fun k ↦ hm _ (measurableSet_disjointShell hm μ k))
              (disjoint_disjointShell hm μ) _
      _ ≤ ∑' k : ℕ, ∫⁻ x in disjointShell hm μ k, ‖f x‖ₑ ^ p.toReal ∂μ := tsum_le_tsum h_shell
      _ = ∫⁻ x in ⋃ k : ℕ, disjointShell hm μ k, ‖f x‖ₑ ^ p.toReal ∂μ :=
            (lintegral_iUnion (fun k ↦ hm _ (measurableSet_disjointShell hm μ k))
              (disjoint_disjointShell hm μ) _).symm
      _ = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by rw [iUnion_disjointShell, Measure.restrict_univ]

theorem MemLp.sigmaCondExp {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {f : X → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) :
    MemLp (sigmaCondExp hm μ f) p μ :=
  memLp_iff.mpr ((eLpNorm_sigmaCondExp_le_eLpNorm hp).trans_lt hf.eLpNorm_lt_top)

/-- The contractive conditional expectation projection
$E^{\mathcal{A}} : L^p(\Sigma) \to L^p(\Sigma)$ associated with a $\sigma$-finite
sub-$\sigma$-algebra $\mathcal{A} = m \le m_0$ on a $\sigma$-finite measure space. -/
noncomputable def sigmaCondExpCLM (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (MemLp.sigmaCondExp Fact.out (Lp.memLp f)).toLp (sigmaCondExp hm μ f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr (MemLp.sigmaCondExp Fact.out (Lp.memLp (f + g)))
          ((MemLp.sigmaCondExp Fact.out (Lp.memLp f)).add
            (MemLp.sigmaCondExp Fact.out (Lp.memLp g))) ?_
        exact (sigmaCondExp_congr_ae (Lp.coeFn_add f g)).trans
          (sigmaCondExp_add (.of_memLp Fact.out (Lp.memLp f)) (.of_memLp Fact.out (Lp.memLp g)))
      map_smul' := fun c f ↦ by
        dsimp; rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr (MemLp.sigmaCondExp Fact.out (Lp.memLp (c • f)))
          ((MemLp.sigmaCondExp Fact.out (Lp.memLp f)).const_smul c) ?_
        exact (sigmaCondExp_congr_ae (Lp.coeFn_smul c f)).trans
          (sigmaCondExp_smul c (f : X → ℝ)) }
    1
    (fun f ↦ by
      dsimp; rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
        (eLpNorm_sigmaCondExp_le_eLpNorm Fact.out))

theorem coeFn_sigmaCondExpCLM {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    sigmaCondExpCLM hm μ p f =ᵐ[μ] sigmaCondExp hm μ f := by
  dsimp [sigmaCondExpCLM]; exact MemLp.coeFn_toLp _

theorem sigmaCondExpCLM_mem_lpMeas {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    sigmaCondExpCLM hm μ p f ∈ lpMeas ℝ ℝ m p μ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)]
  exact (stronglyMeasurable_sigmaCondExp hm μ f).aestronglyMeasurable.congr
    (coeFn_sigmaCondExpCLM f).symm

theorem sigmaCondExpCLM_of_mem_lpMeas {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Lp ℝ p μ}
    (hf : f ∈ lpMeas ℝ ℝ m p μ) : sigmaCondExpCLM hm μ p f = f := by
  rw [mem_lpMeas_iff_aestronglyMeasurable (F := ℝ)] at hf
  ext1
  exact (coeFn_sigmaCondExpCLM f).trans
    (sigmaCondExp_of_aestronglyMeasurable hf (.of_memLp Fact.out (Lp.memLp f)))

theorem norm_sigmaCondExpCLM_le {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} [Fact (1 ≤ p)] : ‖sigmaCondExpCLM hm μ p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_sigmaCondExpCLM_apply_le {hm : m ≤ m₀} {μ : @Measure X m₀}
    [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    ‖sigmaCondExpCLM hm μ p f‖ ≤ ‖f‖ := by
  simpa using (sigmaCondExpCLM hm μ p).le_of_opNorm_le norm_sigmaCondExpCLM_le f

end SigmaFiniteCondExp

end Papers.arxiv_2211_07939

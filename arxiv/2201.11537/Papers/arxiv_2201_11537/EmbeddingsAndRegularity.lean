module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Basic
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Norm
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Regularity
public import PaperLib.Analysis.BoundedVariation.VariableWiener.TaggedBV
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Pathologies
public import PaperLib.Analysis.BoundedVariation.VariableWiener.Subspaces

/-!
# Embeddings, Continuity/Discontinuity Structure, and Pathologies in $WBV_{p(\cdot)}[a, b]$

Formalizes Theorems 2.3–2.11, Lemma 2.1, and Corollaries 2.1–2.4 of Ani Ozbetelashvili and
Shalva Zviadadze, *"On the generalized Wiener bounded variation spaces with $p$-variable"*,
`arXiv:2201.11537v1` (CC0 1.0).

## Main declarations

- `Papers.arxiv_2201_11537.wbv_bounded`: Theorem 2.3 (`main.tex:126–141`), boundedness of every
  $f \in WBV_{p(\cdot)}[a, b]$.
- `Papers.arxiv_2201_11537.exists_le_average_le`: Lemma 2.1 (`main.tex:145–162`), mean-value
  attaining points $f(x) \le \frac{1}{b-a}\int_a^b f(t)\,dt \le f(y)$.
- `Papers.arxiv_2201_11537.taggedBV_subset_wbv`: Theorem 2.4 (`main.tex:164–187`), continuous
  inclusion $BV^{p(\cdot)}[a, b] \hookrightarrow WBV_{p(\cdot)}[a, b]$ for bounded $p$.
- `Papers.arxiv_2201_11537.wbv_contains_c0_subspace`: Corollary 2.1 (`main.tex:189–195`,
  repaired hypothesis $1 < p_0 \le p \le M$ + log-Hölder continuity on a subinterval; see
  `Papers/arxiv_2201_11537/Errata.lean` for the $p \equiv 1$ counterexample).
- `Papers.arxiv_2201_11537.exists_bounded_exp_wbv_not_taggedBV`: Theorem 2.5 (`main.tex:199–222`),
  strictness $WBV_{p(\cdot)} \setminus BV^{p(\cdot)} \neq \emptyset$ for a bounded exponent $p$.
- `Papers.arxiv_2201_11537.wbv_not_separable`: Theorem 2.6 (`main.tex:224–230`),
  non-separability of $WBV_{p(\cdot)}[a, b]$.
- `Papers.arxiv_2201_11537.wbv_continuous_embedding_of_ae_le`: Theorem 2.7 (`main.tex:232–260`),
  continuous embedding $WBV_{p_1(\cdot)} \hookrightarrow WBV_{p_2(\cdot)}$ when $p_1 \le p_2$ a.e.
- `Papers.arxiv_2201_11537.wbv_has_oneSidedLimits`,
  `Papers.arxiv_2201_11537.wbv_discontinuities_first_kind`,
  `Papers.arxiv_2201_11537.taggedBV_discontinuities_first_kind`: Theorem 2.8 and Corollaries
  2.2–2.3 (`main.tex:264–313`), existence of one-sided limits for essentially bounded $p$.
- `Papers.arxiv_2201_11537.exists_unbounded_exp_no_rightLimit`: Theorem 2.9 (`main.tex:317–330`),
  existence of $f \in WBV_{p(\cdot)}$ lacking $f(a+)$ for an essentially unbounded exponent $p$.
- `Papers.arxiv_2201_11537.wbv_discontinuity_set_countable`,
  `Papers.arxiv_2201_11537.taggedBV_discontinuity_set_countable`: Theorem 2.10 and Corollary 2.4
  (`main.tex:336–361`), countability of the discontinuity set for essentially bounded $p$.
- `Papers.arxiv_2201_11537.exists_unbounded_exp_continuum_discontinuities`: Theorem 2.11
  (`main.tex:365–379`), continuum discontinuity locus for an essentially unbounded exponent $p$.

## Source correspondence

- `main.tex:126–141` (Theorem 2.3): `wbv_bounded`
- `main.tex:145–162` (Lemma 2.1): `exists_le_average_le`
- `main.tex:164–187` (Theorem 2.4): `taggedBV_subset_wbv`
- `main.tex:189–195` (Corollary 2.1, repaired): `wbv_contains_c0_subspace`
- `main.tex:199–222` (Theorem 2.5): `exists_bounded_exp_wbv_not_taggedBV`
- `main.tex:224–230` (Theorem 2.6): `wbv_not_separable`
- `main.tex:232–260` (Theorem 2.7): `wbv_continuous_embedding_of_ae_le`
- `main.tex:264–299` (Theorem 2.8): `wbv_has_oneSidedLimits`
- `main.tex:303–305` (Corollary 2.2): `wbv_discontinuities_first_kind`
- `main.tex:307–313` (Corollary 2.3): `taggedBV_discontinuities_first_kind`
- `main.tex:317–330` (Theorem 2.9): `exists_unbounded_exp_no_rightLimit`
- `main.tex:336–353` (Theorem 2.10): `wbv_discontinuity_set_countable`
- `main.tex:355–361` (Corollary 2.4): `taggedBV_discontinuity_set_countable`
- `main.tex:365–379` (Theorem 2.11): `exists_unbounded_exp_continuum_discontinuities`
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory Set VariableWiener

namespace Papers.arxiv_2201_11537

/-- Theorem 2.3 (`main.tex:126–141`): every element $f \in WBV_{p(\cdot)}[a, b]$ is bounded,
with $|f(x)| \le \|f\|_{WBV_{p(\cdot)}}$ for all $x \in [a, b]$. -/
theorem wbv_bounded {a b : ℝ} {p : ℝ → ℝ}
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    (f : WBVSpace a b p) :
    Bornology.IsBounded (Set.range f) ∧ ∀ x : Icc a b, |f x| ≤ ‖f‖ :=
  ⟨f.isBounded_range, f.abs_apply_le_norm⟩

/-- Lemma 2.1 (`main.tex:145–162`): if $f : \mathbb{R} \to \mathbb{R}$ is interval-integrable on
$[a, b]$ with $a < b$, there exist $x, y \in [a, b]$ such that
$f(x) \le \frac{1}{b - a} \int_a^b f(t)\,dt \le f(y)$. -/
theorem exists_le_average_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      f x ≤ (b - a)⁻¹ * ∫ t in a..b, f t ∧ (b - a)⁻¹ * ∫ t in a..b, f t ≤ f y :=
  VariableWiener.exists_le_average_le hab hf

/-- Theorem 2.4 (`main.tex:164–187`): if $p : \mathbb{R} \to [1, \infty)$ is measurable and
bounded on $[a, b]$, then $BV^{p(\cdot)}[a, b] \hookrightarrow WBV_{p(\cdot)}[a, b]$ continuously
with operator norm $\le 1$ and $V_a^b(p, f) \le V_{[a, b]}^{p(\cdot)}(f)$. -/
theorem taggedBV_subset_wbv {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [Fact (Measurable p)] [Fact (∀ x ∈ Icc a b, 1 ≤ p x)]
    (hp_bdd : BddAbove (Set.range fun x : Icc a b ↦ p x.1)) :
    (∀ f : ℝ → ℝ, eVarWBV p f a b ≤ eTaggedVar p f a b) ∧
    Function.Injective (TaggedBVSpace.toWBVCLM (a := a) (b := b) (p := p) hab hp_bdd) ∧
    ‖TaggedBVSpace.toWBVCLM (a := a) (b := b) (p := p) hab hp_bdd‖ ≤ 1 :=
  ⟨eVarWBV_le_eTaggedVar hab ‹Fact (Measurable p)›.out ‹Fact (∀ x ∈ Icc a b, 1 ≤ p x)›.out hp_bdd,
    TaggedBVSpace.toWBVCLM_injective hab hp_bdd,
    TaggedBVSpace.norm_toWBVCLM_opNorm_le hab hp_bdd⟩

/-- Corollary 2.1 (`main.tex:189–195`, repaired hypothesis; see `Errata.lean` for the $p \equiv 1$
counterexample): whenever $p$ is locally bounded away from $1$ and $\infty$ ($1 < p_0 \le p \le M$)
and log-Hölder continuous on some nondegenerate subinterval $[c, d] \subseteq [a, b]$ (in
particular, whenever $p$ is constant $p_0 > 1$ on $[c, d]$), $WBV_{p(\cdot)}[a, b]$ contains a
closed linear subspace linearly homeomorphic to $c_0(\mathbb{N})$. -/
theorem wbv_contains_c0_subspace {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)]
    {c d p₀ M L : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hp₀ : 1 < p₀) (hp₀M : p₀ ≤ M) (hL : 0 ≤ L)
    (hp_bounds : ∀ x ∈ Icc c d, p₀ ≤ p x ∧ p x ≤ M)
    (hp_log : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      |p x - p y| * Real.log (Real.exp 1 * (d - c) / |x - y|) ≤ L) :
    ∃ Y : Submodule ℝ (WBVSpace a b p),
      IsClosed (Y : Set (WBVSpace a b p)) ∧ Nonempty (Y ≃L[ℝ] ZeroAtInftyContinuousMap ℕ ℝ) := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := exists_closedSubmodule_cle_c0 hab hac hcd hdb hp₀ hp₀M hL hp_bounds hp_log
  exact ⟨Y, hY, ⟨e.symm⟩⟩

/-- Theorem 2.5 (`main.tex:199–222`, ): for every $a < b$, there exists
a bounded measurable exponent $p : \mathbb{R} \to [1, 4]$ and a function $f$ supported on $[a, b]$
with $f(a) = 0$ such that $f \in WBV_{p(\cdot)}[a, b] \setminus BV^{p(\cdot)}[a, b]$. -/
theorem exists_bounded_exp_wbv_not_taggedBV {a b : ℝ} (hab : a < b) :
    ∃ p f : ℝ → ℝ, Measurable p ∧ (∀ x, 1 ≤ p x ∧ p x ≤ 4) ∧
      f a = 0 ∧ (∀ x ∉ Icc a b, f x = 0) ∧
      HasFiniteVarWBV p f a b ∧ ¬ HasFiniteTaggedVar p f a b ∧
      ¬ ∃ g : TaggedBVSpace a b p, ∀ x : Icc a b, g x = f x.1 :=
  exists_bounded_wbv_not_mem_taggedBV hab

/-- Theorem 2.6 (`main.tex:224–230`): for $a < b$ and any measurable exponent $p \ge 1$ a.e.,
the Banach space $WBV_{p(\cdot)}[a, b]$ is not separable. -/
theorem wbv_not_separable {a b : ℝ} (hab : a < b) (p : ℝ → ℝ)
    [Fact (Measurable p)] [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)] :
    ¬ TopologicalSpace.SeparableSpace (WBVSpace a b p) :=
  WBVSpace.not_separableSpace hab

/-- Theorem 2.7 (`main.tex:232–260`): if $1 \le p_1(x) \le p_2(x)$ a.e. on $[a, b]$, then
$WBV_{p_1(\cdot)}[a, b] \hookrightarrow WBV_{p_2(\cdot)}[a, b]$ continuously with operator norm
$\le 1$. -/
theorem wbv_continuous_embedding_of_ae_le {a b : ℝ} {p₁ p₂ : ℝ → ℝ}
    [Fact (Measurable p₁)] [Fact (Measurable p₂)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₁ t)]
    [Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p₂ t)]
    (hp₁₂ : ∀ᵐ t ∂(volume.restrict (Icc a b)), p₁ t ≤ p₂ t) :
    Function.Injective (WBVSpace.embedOfAeLe (a := a) (b := b) hp₁₂) ∧
    ‖WBVSpace.embedOfAeLe (a := a) (b := b) hp₁₂‖ ≤ 1 :=
  ⟨WBVSpace.embedOfAeLe_injective hp₁₂, WBVSpace.norm_embedOfAeLe_opNorm_le hp₁₂⟩

/-- Theorem 2.8 (`main.tex:264–299`, ): if $p$ is
essentially bounded on $[a, b]$ ($1 \le p(x) \le M$ a.e.) and $f$ has finite $WBV_{p(\cdot)}$
variation on $[a, b]$, then $f$ admits left-hand limits at every $x \in (a, b]$ and right-hand
limits at every $x \in [a, b)$. -/
theorem wbv_has_oneSidedLimits {a b M : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp : Measurable p) (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteVarWBV p f a b) :
    (∀ x ∈ Ioc a b, ∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L)) ∧
    (∀ x ∈ Ico a b, ∃ R : ℝ, Tendsto f (𝓝[>] x) (𝓝 R)) :=
  ⟨exists_tendsto_left_of_hasFiniteVarWBV hab hp hpM hf,
    exists_tendsto_right_of_hasFiniteVarWBV hab hp hpM hf⟩

/-- Corollary 2.2 (`main.tex:303–305`): for essentially bounded $p$, every discontinuity point of
$f \in WBV_{p(\cdot)}[a, b]$ is of the first kind (both one-sided limits exist at interior points,
and one-sided limits exist at the endpoints). -/
theorem wbv_discontinuities_first_kind {a b M : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp : Measurable p) (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteVarWBV p f a b) :
    (∀ x ∈ Ioo a b,
      (∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L)) ∧ (∃ R : ℝ, Tendsto f (𝓝[>] x) (𝓝 R))) ∧
    (∃ R : ℝ, Tendsto f (𝓝[>] a) (𝓝 R)) ∧
    (∃ L : ℝ, Tendsto f (𝓝[<] b) (𝓝 L)) := by
  obtain ⟨hL, hR⟩ := wbv_has_oneSidedLimits hab hp hpM hf
  exact ⟨fun x hx ↦ ⟨hL x ⟨hx.1, hx.2.le⟩, hR x ⟨hx.1.le, hx.2⟩⟩,
    hR a (left_mem_Ico.mpr hab), hL b (right_mem_Ioc.mpr hab)⟩

/-- Corollary 2.3 (`main.tex:307–313`): if $p$ is bounded on $[a, b]$ ($1 \le p(x) \le M$) and
$f$ has finite tagged $BV^{p(\cdot)}$ variation on $[a, b]$, then $f$ admits one-sided limits
at every point of $[a, b]$, so any discontinuity is of the first kind. -/
theorem taggedBV_discontinuities_first_kind {a b M : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp : Measurable p) (hp1 : ∀ x ∈ Icc a b, 1 ≤ p x) (hpM : ∀ x ∈ Icc a b, p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteTaggedVar p f a b) :
    (∀ x ∈ Ioc a b, ∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L)) ∧
    (∀ x ∈ Ico a b, ∃ R : ℝ, Tendsto f (𝓝[>] x) (𝓝 R)) := by
  have hp_bdd : BddAbove (Set.range fun x : Icc a b ↦ p x.1) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact hpM x.1 x.2⟩
  have hf_wbv : HasFiniteVarWBV p f a b :=
    ne_top_of_le_ne_top hf (eVarWBV_le_eTaggedVar hab hp hp1 hp_bdd f)
  have hpM_ae : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ⟨hp1 x hx, hpM x hx⟩
  exact wbv_has_oneSidedLimits hab hp hpM_ae hf_wbv

/-- Theorem 2.9 (`main.tex:317–330`): for every $a < b$, there exist an essentially unbounded
measurable exponent $p : \mathbb{R} \to [1, \infty)$ and $f \in WBV_{p(\cdot)}[a, b]$ such that the
right-hand limit $f(a+)$ does not exist. -/
theorem exists_unbounded_exp_no_rightLimit {a b : ℝ} (hab : a < b) :
    ∃ p f : ℝ → ℝ, Measurable p ∧ (∀ x, 1 ≤ p x) ∧
      (¬ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M) ∧
      f a = 0 ∧ (∀ x ∉ Icc a b, f x = 0) ∧
      HasFiniteVarWBV p f a b ∧ ¬ ∃ R : ℝ, Tendsto f (𝓝[>] a) (𝓝 R) :=
  exists_unbounded_wbv_not_tendsto_right hab

/-- Theorem 2.10 (`main.tex:336–353`, ): if $p$ is
essentially bounded on $[a, b]$, then the set of discontinuity points of any
$f \in WBV_{p(\cdot)}[a, b]$ is at most countable. -/
theorem wbv_discontinuity_set_countable {a b M : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp : Measurable p) (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteVarWBV p f a b) :
    {x : ℝ | x ∈ Icc a b ∧ ¬ ContinuousWithinAt f (Icc a b) x}.Countable :=
  countable_not_continuousWithinAt_of_hasFiniteVarWBV hab hp hpM hf

/-- Corollary 2.4 (`main.tex:355–361`): if $p$ is bounded on $[a, b]$ and
$f \in BV^{p(\cdot)}[a, b]$, then the set of discontinuity points of $f$ in $[a, b]$ is at most
countable. -/
theorem taggedBV_discontinuity_set_countable {a b M : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp : Measurable p) (hp1 : ∀ x ∈ Icc a b, 1 ≤ p x) (hpM : ∀ x ∈ Icc a b, p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteTaggedVar p f a b) :
    {x : ℝ | x ∈ Icc a b ∧ ¬ ContinuousWithinAt f (Icc a b) x}.Countable := by
  have hp_bdd : BddAbove (Set.range fun x : Icc a b ↦ p x.1) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact hpM x.1 x.2⟩
  have hf_wbv : HasFiniteVarWBV p f a b :=
    ne_top_of_le_ne_top hf (eVarWBV_le_eTaggedVar hab hp hp1 hp_bdd f)
  have hpM_ae : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ⟨hp1 x hx, hpM x hx⟩
  exact wbv_discontinuity_set_countable hab hp hpM_ae hf_wbv

/-- Theorem 2.11 (`main.tex:365–379`): for every $a < b$, there exist an essentially unbounded
measurable exponent $p : \mathbb{R} \to [1, \infty)$ and $f \in WBV_{p(\cdot)}[a, b]$ whose set of
discontinuity points in $[a, b]$ has the cardinality of the continuum ($\mathfrak{c}$). -/
theorem exists_unbounded_exp_continuum_discontinuities {a b : ℝ} (hab : a < b) :
    ∃ p f : ℝ → ℝ, Measurable p ∧ (∀ x, 1 ≤ p x) ∧
      (¬ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M) ∧
      f a = 0 ∧ (∀ x ∉ Icc a b, f x = 0) ∧
      HasFiniteVarWBV p f a b ∧
      Cardinal.mk {x : Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} =
        Cardinal.continuum :=
  exists_unbounded_wbv_continuum_discontinuities hab

end Papers.arxiv_2201_11537

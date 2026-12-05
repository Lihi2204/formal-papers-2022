module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Cadlag

/-!
# Effective Domains, Open-Ball Fattenings, and Relativized Sorgenfrey Topology

This module develops the effective domain and Minkowski open-ball $\varepsilon$-fattening
$S + \varepsilon \mathbb{B}$ of subsets of $\mathbb{R}^d$, the relativized lower-limit
($\tau_r$) Sorgenfrey topology on $[0, T]$, $\tau_r$-inner-semicontinuity of set-valued
mappings $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$, and stability of
$\tau_r$-inner-semicontinuity under intersection with open fattenings.

## Main declarations

- `Papers.arxiv_2204_04632.HasFullDomain`, `Papers.arxiv_2204_04632.fattening`: full effective
  domain $\mathrm{dom}(\Gamma) = [0, T]$ and open $\varepsilon$-fattening
  $S + \varepsilon \mathbb{B}$ with monotonicity, openness, and convexity APIs.
- `Papers.arxiv_2204_04632.sorgenfreySubtype`,
  `Papers.arxiv_2204_04632.sorgenfreyIntervalEquiv`,
  `Papers.arxiv_2204_04632.IsTauROpen`, `Papers.arxiv_2204_04632.isTauROpen_iff`: the Sorgenfrey
  lower-limit topology $\tau_r$ relativized to $[0, T]$ and its half-open interval characterization.
- `Papers.arxiv_2204_04632.IsTauRIsc`,
  `Papers.arxiv_2204_04632.isTauRIsc_iff_forall_exists_Ico`,
  `Papers.arxiv_2204_04632.isTauRIsc_inter_fattening`: $\tau_r$-inner-semicontinuity and
  preservation under $t \mapsto \Gamma_1(t) \cap (\Gamma_2(t) + \varepsilon \mathbb{B})$.

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 2:
  - Full domain: `Papers.arxiv_2204_04632.HasFullDomain`,
    `Papers.arxiv_2204_04632.hasFullDomain_def`, `Papers.arxiv_2204_04632.hasFullDomain_iff`.
  - Definition 1: `Papers.arxiv_2204_04632.sorgenfreySubtype`,
    `Papers.arxiv_2204_04632.sorgenfreyIntervalEquiv`, `Papers.arxiv_2204_04632.IsTauROpen`,
    `Papers.arxiv_2204_04632.IsTauRIsc`, `Papers.arxiv_2204_04632.isTauROpen_iff`,
    `Papers.arxiv_2204_04632.isTauRIsc_iff_forall_exists_Ico`.
- Section 8 / Appendix:
  - Lemma 16: `Papers.arxiv_2204_04632.fattening`,
    `Papers.arxiv_2204_04632.isTauRIsc_inter_fattening`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped Pointwise

namespace Papers.arxiv_2204_04632

/-! ### Effective domain and open-ball fattening -/

section DomainAndFattening

/-- A set-valued map $\Gamma : \alpha \to \mathcal{P}(\beta)$ has full domain if its effective
domain $\mathrm{dom}(\Gamma)$ equals the whole domain type $\alpha$. -/
def HasFullDomain {α β : Type*} (Γ : α → Set β) : Prop :=
  SetValuedMap.dom Γ = Set.univ

lemma hasFullDomain_def {α β : Type*} (Γ : α → Set β) :
    HasFullDomain Γ = (SetValuedMap.dom Γ = Set.univ) := rfl

@[simp, grind =]
lemma hasFullDomain_iff {α β : Type*} {Γ : α → Set β} :
    HasFullDomain Γ ↔ ∀ x, (Γ x).Nonempty := by
  rw [hasFullDomain_def, Set.eq_univ_iff_forall]
  exact forall_congr' fun _ ↦ SetValuedMap.mem_dom_iff

lemma HasFullDomain.nonempty {α β : Type*} {Γ : α → Set β} (h : HasFullDomain Γ) (x : α) :
    (Γ x).Nonempty :=
  hasFullDomain_iff.mp h x

/-- The open $\varepsilon$-fattening $S + \varepsilon \mathbb{B}$ of a subset $S \subseteq E$ in a
seminormed additive commutative group, defined as `S + Metric.ball 0 ε`. -/
def fattening {E : Type*} [SeminormedAddCommGroup E] (S : Set E) (ε : ℝ) : Set E :=
  S + Metric.ball (0 : E) ε

lemma fattening_def {E : Type*} [SeminormedAddCommGroup E] (S : Set E) (ε : ℝ) :
    fattening S ε = S + Metric.ball (0 : E) ε := rfl

@[simp, grind =]
lemma mem_fattening_iff {E : Type*} [SeminormedAddCommGroup E] {S : Set E} {ε : ℝ} {y : E} :
    y ∈ fattening S ε ↔ ∃ x ∈ S, dist y x < ε := by
  rw [fattening_def, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, z, hz, rfl⟩
    refine ⟨x, hx, ?_⟩
    simpa [dist_eq_norm, Metric.mem_ball] using hz
  · rintro ⟨x, hx, hdist⟩
    refine ⟨x, hx, y - x, ?_, add_sub_cancel x y⟩
    simpa [dist_eq_norm, Metric.mem_ball] using hdist

lemma subset_fattening {E : Type*} [SeminormedAddCommGroup E] {S : Set E} {ε : ℝ} (hε : 0 < ε) :
    S ⊆ fattening S ε :=
  fun x hx ↦ mem_fattening_iff.mpr ⟨x, hx, by simpa using hε⟩

lemma isOpen_fattening {E : Type*} [SeminormedAddCommGroup E] (S : Set E) (ε : ℝ) :
    IsOpen (fattening S ε) := by
  rw [fattening_def]
  exact Metric.isOpen_ball.add_left

lemma convex_fattening {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) (ε : ℝ) : Convex ℝ (fattening S ε) := by
  rw [fattening_def]
  exact hS.add (convex_ball (0 : E) ε)

lemma fattening_mono {E : Type*} [SeminormedAddCommGroup E] {S₁ S₂ : Set E} {ε₁ ε₂ : ℝ}
    (hS : S₁ ⊆ S₂) (hε : ε₁ ≤ ε₂) : fattening S₁ ε₁ ⊆ fattening S₂ ε₂ :=
  fun _ hy ↦
    let ⟨x, hx, hlt⟩ := mem_fattening_iff.mp hy
    mem_fattening_iff.mpr ⟨x, hS hx, lt_of_lt_of_le hlt hε⟩

end DomainAndFattening

/-! ### Relativized Sorgenfrey ($\tau_r$) topology and $\tau_r$-inner-semicontinuity -/

section TauRTopology

/-- The closed interval $[0, T]$ viewed inside `TopologicalSpace.SorgenfreyLine`, carrying the
relativized lower-limit ($\tau_r$) subspace topology. -/
noncomputable def sorgenfreySubtype (T : ℝ) : Set SorgenfreyLine :=
  Set.Icc (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal T)

lemma sorgenfreySubtype_def (T : ℝ) :
    sorgenfreySubtype T = Set.Icc (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal T) := rfl

@[simp, grind =]
lemma mem_sorgenfreySubtype_iff {T : ℝ} {x : SorgenfreyLine} :
    x ∈ sorgenfreySubtype T ↔ 0 ≤ x.toReal ∧ x.toReal ≤ T := by
  rw [sorgenfreySubtype_def, Set.mem_Icc, ← SorgenfreyLine.toReal_le_toReal,
    ← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal]

/-- Canonical bijection between `Set.Icc (0 : ℝ) T` and the Sorgenfrey interval
`sorgenfreySubtype T`. -/
noncomputable def sorgenfreyIntervalEquiv (T : ℝ) : Set.Icc (0 : ℝ) T ≃ sorgenfreySubtype T where
  toFun t := ⟨SorgenfreyLine.ofReal t.1, mem_sorgenfreySubtype_iff.mpr t.2⟩
  invFun x := ⟨x.1.toReal, mem_sorgenfreySubtype_iff.mp x.2⟩
  left_inv t := Subtype.ext (SorgenfreyLine.toReal_ofReal t.1)
  right_inv x := Subtype.ext (SorgenfreyLine.ofReal_toReal x.1)

@[simp]
lemma sorgenfreyIntervalEquiv_apply_coe (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    (sorgenfreyIntervalEquiv T t : SorgenfreyLine) = SorgenfreyLine.ofReal t.1 := rfl

@[simp]
lemma sorgenfreyIntervalEquiv_symm_apply_coe (T : ℝ) (x : sorgenfreySubtype T) :
    ((sorgenfreyIntervalEquiv T).symm x : ℝ) = x.1.toReal := rfl

lemma continuous_sorgenfreyIntervalEquiv_symm (T : ℝ) :
    Continuous (sorgenfreyIntervalEquiv T).symm :=
  Continuous.subtype_mk (SorgenfreyLine.continuous_toReal.comp continuous_subtype_val) _

/-- A subset $U \subseteq [0, T]$ is relatively $\tau_r$-open if its preimage under the canonical
identification with `sorgenfreySubtype T` is open in the subspace topology of `SorgenfreyLine`. -/
def IsTauROpen (T : ℝ) (U : Set (Set.Icc (0 : ℝ) T)) : Prop :=
  IsOpen ((sorgenfreyIntervalEquiv T).symm ⁻¹' U)

lemma isTauROpen_def (T : ℝ) (U : Set (Set.Icc (0 : ℝ) T)) :
    IsTauROpen T U = IsOpen ((sorgenfreyIntervalEquiv T).symm ⁻¹' U) := rfl

@[simp]
lemma isTauROpen_univ (T : ℝ) : IsTauROpen T Set.univ := isOpen_univ

@[simp]
lemma isTauROpen_empty (T : ℝ) : IsTauROpen T ∅ := isOpen_empty

lemma isTauROpen_inter {T : ℝ} {U V : Set (Set.Icc (0 : ℝ) T)}
    (hU : IsTauROpen T U) (hV : IsTauROpen T V) : IsTauROpen T (U ∩ V) :=
  hU.inter hV

lemma isTauROpen_union {T : ℝ} {U V : Set (Set.Icc (0 : ℝ) T)}
    (hU : IsTauROpen T U) (hV : IsTauROpen T V) : IsTauROpen T (U ∪ V) :=
  hU.union hV

lemma isTauROpen_iUnion {ι : Sort*} {T : ℝ} {U : ι → Set (Set.Icc (0 : ℝ) T)}
    (hU : ∀ i, IsTauROpen T (U i)) : IsTauROpen T (⋃ i, U i) := by
  rw [isTauROpen_def, Set.preimage_iUnion]
  exact isOpen_iUnion hU

lemma isTauROpen_sUnion {T : ℝ} {S : Set (Set (Set.Icc (0 : ℝ) T))}
    (hS : ∀ U ∈ S, IsTauROpen T U) : IsTauROpen T (⋃₀ S) := by
  rw [Set.sUnion_eq_biUnion]
  exact isTauROpen_iUnion fun U ↦ isTauROpen_iUnion fun hU ↦ hS U hU

/-- Every Euclidean-open subset of $[0, T]$ is relatively $\tau_r$-open. -/
theorem isTauROpen_of_isOpen {T : ℝ} {U : Set (Set.Icc (0 : ℝ) T)} (hU : IsOpen U) :
    IsTauROpen T U :=
  hU.preimage (continuous_sorgenfreyIntervalEquiv_symm T)

lemma isTauROpen_Ico (T a b : ℝ) :
    IsTauROpen T {s : Set.Icc (0 : ℝ) T | a ≤ s.1 ∧ s.1 < b} := by
  rw [isTauROpen_def, isOpen_induced_iff]
  refine ⟨Set.Ico (SorgenfreyLine.ofReal a) (SorgenfreyLine.ofReal b),
    SorgenfreyLine.isOpen_Ico _ _, ?_⟩
  ext x
  simp [Set.mem_Ico, ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal]

lemma isTauROpen_Ici (T a : ℝ) :
    IsTauROpen T {s : Set.Icc (0 : ℝ) T | a ≤ s.1} := by
  rw [isTauROpen_def, isOpen_induced_iff]
  refine ⟨Set.Ici (SorgenfreyLine.ofReal a), SorgenfreyLine.isOpen_Ici _, ?_⟩
  ext x
  simp [Set.mem_Ici, ← SorgenfreyLine.toReal_le_toReal]

lemma isTauROpen_Iio (T b : ℝ) :
    IsTauROpen T {s : Set.Icc (0 : ℝ) T | s.1 < b} := by
  rw [isTauROpen_def, isOpen_induced_iff]
  refine ⟨Set.Iio (SorgenfreyLine.ofReal b), SorgenfreyLine.isOpen_Iio _, ?_⟩
  ext x
  simp [Set.mem_Iio, ← SorgenfreyLine.toReal_lt_toReal]

/-- Characterization of relative $\tau_r$-openness on $[0, T]$ by right half-open intervals:
$U \subseteq [0, T]$ is relatively $\tau_r$-open if and only if every $t \in U$ with $t < T$ admits
$\delta > 0$ such that $[t, t + \delta) \cap [0, T] \subseteq U$. -/
theorem isTauROpen_iff {T : ℝ} {U : Set (Set.Icc (0 : ℝ) T)} :
    IsTauROpen T U ↔
      ∀ t ∈ U, t.1 < T →
        ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 ≤ s.1 → s.1 < t.1 + δ → s ∈ U := by
  rw [isTauROpen_def, isOpen_induced_iff]
  constructor
  · rintro ⟨V, hV, hpre⟩ t ht _
    have hxV : SorgenfreyLine.ofReal t.1 ∈ V := by
      have hmem : sorgenfreyIntervalEquiv T t ∈ (sorgenfreyIntervalEquiv T).symm ⁻¹' U := by
        simpa using ht
      rw [← hpre] at hmem
      exact hmem
    rcases SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hV _ hxV with ⟨b, htb, hsub⟩
    have hlt : t.1 < b.toReal := by
      simpa [← SorgenfreyLine.toReal_lt_toReal] using htb
    refine ⟨b.toReal - t.1, sub_pos.mpr hlt, fun s hts hsδ ↦ ?_⟩
    have hsV : SorgenfreyLine.ofReal s.1 ∈ V := by
      apply hsub
      rw [Set.mem_Ico, ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
        SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal]
      exact ⟨hts, by linarith⟩
    have hmem : sorgenfreyIntervalEquiv T s ∈ (sorgenfreyIntervalEquiv T).symm ⁻¹' U := by
      rw [← hpre]
      exact hsV
    simpa using hmem
  · intro h
    classical
    let W : ∀ t : Set.Icc (0 : ℝ) T, t ∈ U → Set SorgenfreyLine := fun t ht ↦
      if hlt : t.1 < T then
        Set.Ico (SorgenfreyLine.ofReal t.1) (SorgenfreyLine.ofReal (t.1 + (h t ht hlt).choose))
      else
        Set.Ico (SorgenfreyLine.ofReal T) (SorgenfreyLine.ofReal (T + 1))
    refine ⟨⋃ (t : Set.Icc (0 : ℝ) T) (ht : t ∈ U), W t ht,
      isOpen_iUnion fun t ↦ isOpen_iUnion fun ht ↦ ?_, ?_⟩
    · dsimp only [W]
      split_ifs <;> exact SorgenfreyLine.isOpen_Ico _ _
    · ext x
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht, hxW⟩
        dsimp only [W] at hxW
        split_ifs at hxW with hlt
        · have hx1 : t.1 ≤ x.1.toReal := by
            simpa [← SorgenfreyLine.toReal_le_toReal] using hxW.1
          have hx2 : x.1.toReal < t.1 + (h t ht hlt).choose := by
            simpa [← SorgenfreyLine.toReal_lt_toReal] using hxW.2
          exact (h t ht hlt).choose_spec.2 ((sorgenfreyIntervalEquiv T).symm x) hx1 hx2
        · have hx1 : T ≤ x.1.toReal := by
            simpa [← SorgenfreyLine.toReal_le_toReal] using hxW.1
          have hx2 : x.1.toReal ≤ T := (mem_sorgenfreySubtype_iff.mp x.2).2
          have ht_eq : t.1 = T := le_antisymm t.2.2 (not_lt.mp hlt)
          have heq : (sorgenfreyIntervalEquiv T).symm x = t := by
            ext
            dsimp
            linarith
          exact heq ▸ ht
      · intro hxU
        let t := (sorgenfreyIntervalEquiv T).symm x
        refine ⟨t, hxU, ?_⟩
        dsimp only [W]
        split_ifs with hlt
        · have hδ : 0 < (h t hxU hlt).choose := (h t hxU hlt).choose_spec.1
          rw [Set.mem_Ico, ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
            SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal]
          exact ⟨le_rfl, by linarith [show x.1.toReal = t.1 from rfl]⟩
        · have ht_eq : t.1 = T := le_antisymm t.2.2 (not_lt.mp hlt)
          have hx_eq : x.1.toReal = T := ht_eq
          rw [Set.mem_Ico, ← SorgenfreyLine.toReal_le_toReal, ← SorgenfreyLine.toReal_lt_toReal,
            SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal, hx_eq]
          exact ⟨le_rfl, by linarith⟩

/-- For $0 \le T$, the right-endpoint singleton $\{T\}$ is relatively $\tau_r$-open in $[0, T]$. -/
theorem isTauROpen_singleton_top {T : ℝ} (hT : 0 ≤ T) :
    IsTauROpen T {(⟨T, hT, le_rfl⟩ : Set.Icc (0 : ℝ) T)} := by
  rw [isTauROpen_iff]
  rintro t rfl hlt
  exact absurd hlt (lt_irrefl T)

lemma isTauROpen_preimage_of_isRightContinuous {T : ℝ} {E : Type*} [TopologicalSpace E]
    {y : Set.Icc (0 : ℝ) T → E} (hy : IsRightContinuous y) {O : Set E} (hO : IsOpen O) :
    IsTauROpen T (y ⁻¹' O) := by
  rw [isTauROpen_iff]
  intro t ht hlt
  have hmem : y ⁻¹' O ∈ 𝓝[>] t := (hy t).preimage_mem_nhdsWithin (hO.mem_nhds ht)
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun s hts hsδ ↦ ?_⟩
  rcases eq_or_lt_of_le hts with heq | hgt
  · have hst : s = t := Subtype.ext heq.symm
    exact hst ▸ ht
  · apply hball
    refine ⟨?_, Subtype.coe_lt_coe.mp hgt⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
    linarith

/-- A set-valued mapping $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is
$\tau_r$-inner-semicontinuous (`IsTauRIsc`) if the lower inverse $\Gamma^{-1}(O)$ is relatively
$\tau_r$-open in $[0, T]$ for every open set $O \subseteq \mathbb{R}^d$. -/
def IsTauRIsc {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O → IsTauROpen T (SetValuedMap.preimage Γ O)

lemma isTauRIsc_def {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) :
    IsTauRIsc Γ =
      (∀ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O →
        IsTauROpen T (SetValuedMap.preimage Γ O)) := rfl

@[simp, grind =]
lemma isTauRIsc_iff {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} :
    IsTauRIsc Γ ↔
      ∀ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O →
        IsTauROpen T (SetValuedMap.preimage Γ O) := Iff.rfl

/-- Interval characterization of $\tau_r$-inner-semicontinuity on $[0, T]$. -/
theorem isTauRIsc_iff_forall_exists_Ico {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} :
    IsTauRIsc Γ ↔
      ∀ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O →
        ∀ t ∈ SetValuedMap.preimage Γ O, t.1 < T →
          ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 ≤ s.1 → s.1 < t.1 + δ →
            s ∈ SetValuedMap.preimage Γ O := by
  rw [isTauRIsc_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ isTauROpen_iff

lemma isTauRIsc_singleton_of_isRightContinuous {d : ℕ} {T : ℝ}
    {y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)} (hy : IsRightContinuous y) :
    IsTauRIsc (fun t ↦ {y t}) := by
  intro O hO
  rw [SetValuedMap.preimage_singleton]
  exact isTauROpen_preimage_of_isRightContinuous hy hO

/-- If $\Gamma_1$ and $\Gamma_2$ are $\tau_r$-inner-semicontinuous on $[0, T]$, then for any
$\varepsilon \in \mathbb{R}$, the mapping
$t \mapsto \Gamma_1(t) \cap (\Gamma_2(t) + \varepsilon \mathbb{B})$ is also
$\tau_r$-inner-semicontinuous. -/
theorem isTauRIsc_inter_fattening {d : ℕ} {T : ℝ}
    {Γ₁ Γ₂ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsTauRIsc Γ₁) (h₂ : IsTauRIsc Γ₂) (ε : ℝ) :
    IsTauRIsc (fun t ↦ Γ₁ t ∩ fattening (Γ₂ t) ε) := by
  rw [isTauRIsc_iff_forall_exists_Ico]
  intro O hO t ht hlt
  rw [SetValuedMap.mem_preimage_iff] at ht
  rcases ht with ⟨y, ⟨hy₁, hyf⟩, hyO⟩
  rcases mem_fattening_iff.mp hyf with ⟨x, hx₂, hdist⟩
  let η : ℝ := (ε - dist y x) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have ht₁ : t ∈ SetValuedMap.preimage Γ₁ (O ∩ Metric.ball y η) :=
    ⟨y, hy₁, hyO, Metric.mem_ball_self hη⟩
  have ht₂ : t ∈ SetValuedMap.preimage Γ₂ (Metric.ball x η) :=
    ⟨x, hx₂, Metric.mem_ball_self hη⟩
  rcases isTauROpen_iff.mp (h₁ _ (hO.inter Metric.isOpen_ball)) t ht₁ hlt with ⟨δ₁, hδ₁, hs₁⟩
  rcases isTauROpen_iff.mp (h₂ _ Metric.isOpen_ball) t ht₂ hlt with ⟨δ₂, hδ₂, hs₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hts hsδ ↦ ?_⟩
  have hsδ₁ : s.1 < t.1 + δ₁ := by linarith [min_le_left δ₁ δ₂]
  have hsδ₂ : s.1 < t.1 + δ₂ := by linarith [min_le_right δ₁ δ₂]
  rcases hs₁ s hts hsδ₁ with ⟨y', hy'₁, hy'O, hy'B⟩
  rcases hs₂ s hts hsδ₂ with ⟨x', hx'₂, hx'B⟩
  refine ⟨y', ⟨hy'₁, mem_fattening_iff.mpr ⟨x', hx'₂, ?_⟩⟩, hy'O⟩
  have hd1 : dist y' y < η := hy'B
  have hd2 : dist x' x < η := hx'B
  have htri : dist y' x' ≤ dist y' y + dist y x + dist x x' := by
    calc dist y' x' ≤ dist y' x + dist x x' := dist_triangle _ _ _
    _ ≤ (dist y' y + dist y x) + dist x x' := by gcongr; exact dist_triangle _ _ _
  rw [dist_comm x x'] at htri
  dsimp [η] at hd1 hd2
  linarith

end TauRTopology

end Papers.arxiv_2204_04632

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "On the representation of
weakly maxitive monetary risk measures and their rate functions", arXiv:2207.05982 (v1),
https://arxiv.org/abs/2207.05982. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2207_05982.MaxitiveIntegral

/-!
# Integral Representation of Maxitive and Weakly Maxitive Monetary Risk Measures

This module formalizes Section 3 (*Integral representation of maxitive monetary risk measures*),
the risk-pair LDP/LP definitions from Section 4, the continuous-function convexity step from
Examples 4.9(1), and Appendix A of José M. Zapata, *"On the representation of weakly maxitive
monetary risk measures and their rate functions"* (`arXiv:2207.05982v1`):

1. **Monetary, maxitive, and weakly maxitive risk measures**: `IsBorelMonetaryRiskMeasure`,
   `IsMaxitiveRiskMeasure`, and `IsWeaklyMaxitiveRiskMeasure` on `BorelBotFun E`, together with
   constant/bottom evaluations, binary maxitivity on continuous functions, and epigraph convexity
   on `C(E, ℝ)`.
2. **Induced concentration and bounded-above integral representations**: `riskConcentration`
   ($J_A = \phi(-\infty 1_{A^c})$), the universal lower inequality $\phi_J(f) \le \phi(f)$, and
   exact Cattaneo convex-integral representations $\phi(f) = \phi_J(f)$ on $\bar{B}(E)$ for
   maxitive risk measures and on $\bar{C}(E)$ for weakly maxitive risk measures.
3. **Unbounded domains, tail decay, and unbounded representations**: `InExpDomain` ($B_\phi(E)$),
   `InContExpDomain` ($C_\phi(E)$), the superlevel tail limits
   $\lim_{m \to \infty} \phi(f 1_{\{f \ge m\}} - \infty 1_{\{f < m\}}) = -\infty$, and extension of
   $\phi(f) = \phi_J(f)$ to $B_\phi(E)$ and $C_\phi(E)$.
4. **LDP and LP for pairs of monetary risk measures**: `HasRiskPairLDP`, `HasRiskPairLP`, and the
   implication $\text{LDP} \Rightarrow \text{LP}$ (`HasRiskPairLDP.hasRiskPairLP`).

## Main declarations

- `Papers.arxiv_2207_05982.IsBorelMonetaryRiskMeasure`,
  `Papers.arxiv_2207_05982.IsMaxitiveRiskMeasure`,
  `Papers.arxiv_2207_05982.IsWeaklyMaxitiveRiskMeasure`,
  `Papers.arxiv_2207_05982.IsWeaklyMaxitiveRiskMeasure.convex_epigraph_ofContinuousMap`.
- `Papers.arxiv_2207_05982.riskConcentration`,
  `Papers.arxiv_2207_05982.convexIntegral_riskConcentration_le`,
  `Papers.arxiv_2207_05982.IsMaxitiveRiskMeasure.isMaxitiveConcentration_riskConcentration`,
  `Papers.arxiv_2207_05982.IsMaxitiveRiskMeasure.eq_convexIntegral_of_isBoundedAbove`,
  `Papers.arxiv_2207_05982.IsWeaklyMaxitiveRiskMeasure`
    (`.isWeaklyMaxitiveConcentration_riskConcentration`),
  `Papers.arxiv_2207_05982.IsWeaklyMaxitiveRiskMeasure.eq_convexIntegral_of_isBoundedAboveCont`.
- `Papers.arxiv_2207_05982.InExpDomain`, `Papers.arxiv_2207_05982.InContExpDomain`,
  `Papers.arxiv_2207_05982.IsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_ge_bot`,
  `Papers.arxiv_2207_05982.IsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_gt_bot`,
  `Papers.arxiv_2207_05982.IsMaxitiveRiskMeasure.eq_convexIntegral_of_inExpDomain`,
  `Papers.arxiv_2207_05982.IsWeaklyMaxitiveRiskMeasure.eq_convexIntegral_of_inContExpDomain`.
- `Papers.arxiv_2207_05982.HasRiskPairLDP`, `Papers.arxiv_2207_05982.HasRiskPairLP`,
  `Papers.arxiv_2207_05982.HasRiskPairLDP.hasRiskPairLP`.

## Source correspondence

- Section 3 (`\label{sec:representation}`, lines 428–490 of `submissionJMAA.tex`), Theorem
  `\label{thm:repI}` and Theorem `\label{thm:repIII}`: `IsBorelMonetaryRiskMeasure`,
  `IsMaxitiveRiskMeasure`, `IsWeaklyMaxitiveRiskMeasure`, `riskConcentration`,
  `IsMaxitiveRiskMeasure.eq_convexIntegral_of_isBoundedAbove`,
  `IsWeaklyMaxitiveRiskMeasure.eq_convexIntegral_of_isBoundedAboveCont`.
- Section 3, Lemma `\label{lem:tail}` and Theorem `\label{thm:repII}` (lines 492–558):
  `InExpDomain`, `InContExpDomain`, `IsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_ge_bot`,
  `IsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_gt_bot`,
  `IsMaxitiveRiskMeasure.eq_convexIntegral_of_inExpDomain`,
  `IsWeaklyMaxitiveRiskMeasure.eq_convexIntegral_of_inContExpDomain`.
- Section 4, LDP/LP definitions (lines 580–601) and Examples `\label{examples:linear}`(1)
  convexity on `C(E, ℝ)` (lines 882–883): `HasRiskPairLDP`, `HasRiskPairLP`,
  `IsWeaklyMaxitiveRiskMeasure.convex_epigraph_ofContinuousMap`.
- Appendix A, Proposition `\label{prop:LDPimpliesLP}` (lines 1145–1166):
  `HasRiskPairLDP.hasRiskPairLP`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_05982

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace BorelBotFun

section ScalingSemicontinuity

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- Nonnegative scaling `posSMul` preserves lower semicontinuity (`IsLSC`). -/
theorem IsLSC.posSMul {f : BorelBotFun E} (hf : f.IsLSC) {t : ℝ} (ht : 0 ≤ t) :
    (f.posSMul t ht).IsLSC := by
  have hf' : LowerSemicontinuous (f : E → EReal) := isLSC_iff.1 hf
  rcases ht.eq_or_lt with rfl | ht'
  · simpa using isCont_zero.isLSC
  · rw [isLSC_iff, lowerSemicontinuous_iff_isOpen_preimage]; intro y
    induction y with
    | bot =>
      have hpre : (f.posSMul t ht : E → EReal) ⁻¹' Set.Ioi ⊥ = f ⁻¹' Set.Ioi ⊥ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioi, posSMul_apply]
        cases hfx : f x with
        | bot => simp [EReal.coe_mul_bot_of_pos ht']
        | coe r =>
          rw [← EReal.coe_mul]
          exact iff_of_true (EReal.bot_lt_coe _) (EReal.bot_lt_coe _)
        | top => exact (f.apply_ne_top x hfx).elim
      exact hpre ▸ hf'.isOpen_preimage ⊥
    | coe c =>
      have hpre : (f.posSMul t ht : E → EReal) ⁻¹' Set.Ioi (c : EReal) =
          f ⁻¹' Set.Ioi ((c / t : ℝ) : EReal) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioi, posSMul_apply]
        cases hfx : f x with
        | bot => simp [EReal.coe_mul_bot_of_pos ht']
        | coe r => rw [← EReal.coe_mul]; norm_cast; exact (div_lt_iff₀' ht').symm
        | top => exact (f.apply_ne_top x hfx).elim
      exact hpre ▸ hf'.isOpen_preimage _
    | top =>
      have hpre : (f.posSMul t ht : E → EReal) ⁻¹' Set.Ioi ⊤ = ∅ := by ext x; simp
      exact hpre ▸ isOpen_empty

/-- Nonnegative scaling `posSMul` preserves upper semicontinuity (`IsUSC`). -/
theorem IsUSC.posSMul {f : BorelBotFun E} (hf : f.IsUSC) {t : ℝ} (ht : 0 ≤ t) :
    (f.posSMul t ht).IsUSC := by
  have hf' : UpperSemicontinuous (f : E → EReal) := isUSC_iff.1 hf
  rcases ht.eq_or_lt with rfl | ht'
  · simpa using isCont_zero.isUSC
  · rw [isUSC_iff, upperSemicontinuous_iff_isClosed_preimage]; intro y
    induction y with
    | bot =>
      have hpre : (f.posSMul t ht : E → EReal) ⁻¹' Set.Ici ⊥ = Set.univ := by ext x; simp
      exact hpre ▸ isClosed_univ
    | coe c =>
      have hpre : (f.posSMul t ht : E → EReal) ⁻¹' Set.Ici (c : EReal) =
          f ⁻¹' Set.Ici ((c / t : ℝ) : EReal) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ici, posSMul_apply]
        cases hfx : f x with
        | bot => simp [EReal.coe_mul_bot_of_pos ht']
        | coe r => rw [← EReal.coe_mul]; norm_cast; exact (div_le_iff₀' ht').symm
        | top => exact (f.apply_ne_top x hfx).elim
      exact hpre ▸ hf'.isClosed_preimage _
    | top =>
      have hpre : (f.posSMul t ht : E → EReal) ⁻¹' Set.Ici ⊤ = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ici, top_le_iff, Set.mem_empty_iff_false, iff_false]
        exact (f.posSMul t ht).apply_ne_top x
      exact hpre ▸ isClosed_empty

/-- Nonnegative scaling `posSMul` preserves continuity (`IsCont`). -/
theorem IsCont.posSMul {f : BorelBotFun E} (hf : f.IsCont) {t : ℝ} (ht : 0 ≤ t) :
    (f.posSMul t ht).IsCont :=
  isCont_iff_isUSC_and_isLSC.2 ⟨hf.isUSC.posSMul ht, hf.isLSC.posSMul ht⟩

end ScalingSemicontinuity

end BorelBotFun

/-! ### 1. Monetary, Maxitive, and Weakly Maxitive Risk Measures -/

section RiskMeasures

/-- A functional `φ : BorelBotFun E → EReal` on $B(E)$ is a *monetary risk measure* if it satisfies
normalization `(N)` ($\phi(0) = 0$), monotonicity `(M)`, and translation invariance `(T)`
($\phi(f + c) = \phi(f) + c$ for all $c \in \mathbb{R}$). -/
structure IsBorelMonetaryRiskMeasure {E : Type*} [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) : Prop where
  /-- `(N)` Normalization: $\phi(0) = 0$. -/
  map_zero : φ 0 = 0
  /-- `(M)` Monotonicity: $\phi(f) \le \phi(g)$ whenever $f \le g$. -/
  mono : Monotone φ
  /-- `(T)` Translation invariance: $\phi(f + c) = \phi(f) + c$ for all $c \in \mathbb{R}$. -/
  map_addConst : ∀ (f : BorelBotFun E) (c : ℝ), φ (f.addConst c) = φ f + (c : EReal)

/-- Explicit conjunction unfolding of `IsBorelMonetaryRiskMeasure`. -/
theorem isBorelMonetaryRiskMeasure_def {E : Type*} [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) :
    IsBorelMonetaryRiskMeasure φ ↔ φ 0 = 0 ∧ Monotone φ ∧
      ∀ (f : BorelBotFun E) (c : ℝ), φ (f.addConst c) = φ f + (c : EReal) :=
  ⟨fun h ↦ ⟨h.map_zero, h.mono, h.map_addConst⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[grind =] theorem isBorelMonetaryRiskMeasure_iff {E : Type*} [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} :
    IsBorelMonetaryRiskMeasure φ ↔ φ 0 = 0 ∧ Monotone φ ∧
      ∀ (f : BorelBotFun E) (c : ℝ), φ (f.addConst c) = φ f + (c : EReal) :=
  isBorelMonetaryRiskMeasure_def φ

namespace IsBorelMonetaryRiskMeasure

variable {E : Type*} [MeasurableSpace E] {φ : BorelBotFun E → EReal}

/-- A monetary risk measure preserves real constants: $\phi(c) = c$. -/
theorem map_const (hφ : IsBorelMonetaryRiskMeasure φ) (c : ℝ) :
    φ (BorelBotFun.const E c) = (c : EReal) := by
  rw [← BorelBotFun.zero_addConst c, hφ.map_addConst, hφ.map_zero, zero_add]

/-- A monetary risk measure maps `⊥` (`-∞`) to `⊥`. -/
theorem map_bot (hφ : IsBorelMonetaryRiskMeasure φ) : φ ⊥ = ⊥ := by
  have hle : φ ⊥ ≤ 0 := hφ.map_zero ▸ hφ.mono bot_le
  have hsh : φ ⊥ = φ ⊥ + ((-1 : ℝ) : EReal) := by
    simpa using hφ.map_addConst ⊥ (-1)
  cases h : φ ⊥ with
  | bot => rfl
  | coe r =>
    rw [h, ← EReal.coe_add] at hsh
    linarith [EReal.coe_eq_coe_iff.1 hsh]
  | top => rw [h] at hle; exact absurd hle (not_le_of_gt EReal.zero_lt_top)

/-- Every bounded-above function $f \in \bar{B}(E)$ has $\phi(f) \ne \top$ under any monetary risk
measure $\phi$. -/
theorem ne_top_of_isBoundedAbove (hφ : IsBorelMonetaryRiskMeasure φ) {f : BorelBotFun E}
    (hf : f.IsBoundedAbove) : φ f ≠ ⊤ := by
  obtain ⟨M, hM⟩ := BorelBotFun.isBoundedAbove_iff.1 hf
  have hle_fn : f ≤ BorelBotFun.const E M :=
    BorelBotFun.le_def.2 fun x ↦ (hM x).trans_eq (BorelBotFun.const_apply M x).symm
  have hle : φ f ≤ (M : EReal) := (hφ.mono hle_fn).trans_eq (hφ.map_const M)
  exact lt_top_iff_ne_top.1 (lt_of_le_of_lt hle (EReal.coe_lt_top M))

end IsBorelMonetaryRiskMeasure

/-- For any concentration `J`, Cattaneo's convex integral `convexIntegral J` is a monetary risk
measure on `BorelBotFun E`. -/
theorem isBorelMonetaryRiskMeasure_convexIntegral {E : Type*} [MeasurableSpace E]
    {J : Set E → EReal} (hJ : IsConcentration J) :
    IsBorelMonetaryRiskMeasure (convexIntegral J) where
  map_zero := convexIntegral_zero hJ
  mono _ _ h := convexIntegral_mono hJ h
  map_addConst := convexIntegral_addConst J

/-- A monetary risk measure `φ : BorelBotFun E → EReal` is *maxitive* if
$\phi(f \vee g) \le \phi(f) \vee \phi(g)$ for all $f, g \in B(E)$. -/
structure IsMaxitiveRiskMeasure {E : Type*} [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) : Prop extends IsBorelMonetaryRiskMeasure φ where
  /-- Binary sub-maxitivity on $B(E)$. -/
  map_sup_le : ∀ f g : BorelBotFun E, φ (f ⊔ g) ≤ φ f ⊔ φ g

/-- Explicit conjunction unfolding of `IsMaxitiveRiskMeasure`. -/
theorem isMaxitiveRiskMeasure_def {E : Type*} [MeasurableSpace E] (φ : BorelBotFun E → EReal) :
    IsMaxitiveRiskMeasure φ ↔ IsBorelMonetaryRiskMeasure φ ∧
      ∀ f g : BorelBotFun E, φ (f ⊔ g) ≤ φ f ⊔ φ g :=
  ⟨fun h ↦ ⟨h.toIsBorelMonetaryRiskMeasure, h.map_sup_le⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[grind =] theorem isMaxitiveRiskMeasure_iff {E : Type*} [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} :
    IsMaxitiveRiskMeasure φ ↔ IsBorelMonetaryRiskMeasure φ ∧
      ∀ f g : BorelBotFun E, φ (f ⊔ g) ≤ φ f ⊔ φ g :=
  isMaxitiveRiskMeasure_def φ

namespace IsMaxitiveRiskMeasure

variable {E : Type*} [MeasurableSpace E] {φ : BorelBotFun E → EReal}

/-- Exact binary maxitivity $\phi(f \vee g) = \phi(f) \vee \phi(g)$ for a maxitive risk measure. -/
theorem map_sup_eq (hφ : IsMaxitiveRiskMeasure φ) (f g : BorelBotFun E) :
    φ (f ⊔ g) = φ f ⊔ φ g :=
  le_antisymm (hφ.map_sup_le f g) (sup_le (hφ.mono le_sup_left) (hφ.mono le_sup_right))

/-- Finite sub-maxitivity of a maxitive risk measure over any `s : Finset ι`. -/
theorem map_finset_sup_le {ι : Type*} (hφ : IsMaxitiveRiskMeasure φ) (s : Finset ι)
    (f : ι → BorelBotFun E) : φ (s.sup f) ≤ s.sup (fun i ↦ φ (f i)) := by
  classical induction s using Finset.induction_on with
  | empty => simp [hφ.map_bot]
  | insert a t _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (hφ.map_sup_le (f a) (t.sup f)).trans (sup_le_sup_left ih _)

/-- Exact finite maxitivity of a maxitive risk measure over any `s : Finset ι`. -/
theorem map_finset_sup_eq {ι : Type*} (hφ : IsMaxitiveRiskMeasure φ) (s : Finset ι)
    (f : ι → BorelBotFun E) : φ (s.sup f) = s.sup (fun i ↦ φ (f i)) :=
  le_antisymm (hφ.map_finset_sup_le s f) <| Finset.sup_le fun _ hi ↦
    hφ.mono (Finset.le_sup (f := f) hi)

end IsMaxitiveRiskMeasure

/-- For any maxitive concentration `J`, `convexIntegral J` is a maxitive monetary risk measure. -/
theorem isMaxitiveRiskMeasure_convexIntegral {E : Type*} [MeasurableSpace E]
    {J : Set E → EReal} (hJ : IsMaxitiveConcentration J) :
    IsMaxitiveRiskMeasure (convexIntegral J) where
  toIsBorelMonetaryRiskMeasure := isBorelMonetaryRiskMeasure_convexIntegral hJ.toIsConcentration
  map_sup_le := convexIntegral_sup_le hJ

/-- A monetary risk measure `φ : BorelBotFun E → EReal` is *weakly maxitive* if
$\phi(f) \le \bigvee_{i = 1}^N \phi(g_i)$ whenever $f \in U(E)$, $g_1, \dots, g_N \in L(E)$, and
$f \le \bigvee_{i = 1}^N g_i$. -/
structure IsWeaklyMaxitiveRiskMeasure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) : Prop extends IsBorelMonetaryRiskMeasure φ where
  /-- Upper-by-lower semicontinuous finite supremum bound indexed by `Fin N`. -/
  map_usc_le_sup_lsc : ∀ (f : BorelBotFun E), f.IsUSC → ∀ (N : ℕ) (g : Fin N → BorelBotFun E),
    (∀ i, (g i).IsLSC) → f ≤ Finset.univ.sup g → φ f ≤ Finset.univ.sup (fun i ↦ φ (g i))

/-- Explicit conjunction unfolding of `IsWeaklyMaxitiveRiskMeasure`. -/
theorem isWeaklyMaxitiveRiskMeasure_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) :
    IsWeaklyMaxitiveRiskMeasure φ ↔ IsBorelMonetaryRiskMeasure φ ∧
      ∀ (f : BorelBotFun E), f.IsUSC → ∀ (N : ℕ) (g : Fin N → BorelBotFun E),
        (∀ i, (g i).IsLSC) → f ≤ Finset.univ.sup g → φ f ≤ Finset.univ.sup (fun i ↦ φ (g i)) :=
  ⟨fun h ↦ ⟨h.toIsBorelMonetaryRiskMeasure, h.map_usc_le_sup_lsc⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[grind =] theorem isWeaklyMaxitiveRiskMeasure_iff {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} :
    IsWeaklyMaxitiveRiskMeasure φ ↔ IsBorelMonetaryRiskMeasure φ ∧
      ∀ (f : BorelBotFun E), f.IsUSC → ∀ (N : ℕ) (g : Fin N → BorelBotFun E),
        (∀ i, (g i).IsLSC) → f ≤ Finset.univ.sup g → φ f ≤ Finset.univ.sup (fun i ↦ φ (g i)) :=
  isWeaklyMaxitiveRiskMeasure_def φ

/-- Every maxitive monetary risk measure is weakly maxitive. -/
theorem IsMaxitiveRiskMeasure.isWeaklyMaxitiveRiskMeasure {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} (hφ : IsMaxitiveRiskMeasure φ) :
    IsWeaklyMaxitiveRiskMeasure φ where
  toIsBorelMonetaryRiskMeasure := hφ.toIsBorelMonetaryRiskMeasure
  map_usc_le_sup_lsc _ _ _ g _ hle := (hφ.mono hle).trans (hφ.map_finset_sup_le Finset.univ g)

namespace IsWeaklyMaxitiveRiskMeasure

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {φ : BorelBotFun E → EReal}

/-- `Finset`-indexed upper-by-lower semicontinuous domination bound for a weakly maxitive monetary
risk measure. -/
theorem map_usc_le_finset_sup_lsc {ι : Type*} (hφ : IsWeaklyMaxitiveRiskMeasure φ)
    {f : BorelBotFun E} (hf : f.IsUSC) (s : Finset ι) {g : ι → BorelBotFun E}
    (hg : ∀ i ∈ s, (g i).IsLSC) (hle : f ≤ s.sup g) :
    φ f ≤ s.sup (fun i ↦ φ (g i)) := by
  classical
  let e : Fin s.card ≃ {i // i ∈ s} := s.equivFin.symm
  have hle' : f ≤ Finset.univ.sup (fun k : Fin s.card ↦ g (e k).1) := fun x ↦ by
    refine (hle x).trans ?_
    rw [BorelBotFun.finset_sup_apply, BorelBotFun.finset_sup_apply]
    exact Finset.sup_le fun i his ↦
      Finset.le_sup (f := fun k : Fin s.card ↦ g (e k).1 x) (s := Finset.univ)
        (Finset.mem_univ (e.symm ⟨i, his⟩)) |>.trans_eq' (by simp)
  refine (hφ.map_usc_le_sup_lsc f hf s.card (fun k ↦ g (e k).1)
    (fun k ↦ hg (e k).1 (e k).2) hle').trans (Finset.sup_le fun k _ ↦ ?_)
  exact Finset.le_sup (f := fun i ↦ φ (g i)) (e k).2

/-- Binary sub-maxitivity of a weakly maxitive risk measure on continuous functions $C(E)$. -/
theorem map_sup_le_of_isCont (hφ : IsWeaklyMaxitiveRiskMeasure φ) {f g : BorelBotFun E}
    (hf : f.IsCont) (hg : g.IsCont) : φ (f ⊔ g) ≤ φ f ⊔ φ g := by
  let u : Fin 2 → BorelBotFun E := ![f, g]
  have hu : ∀ i, (u i).IsLSC := Fin.forall_fin_two.2 ⟨hf.isLSC, hg.isLSC⟩
  have hcov : f ⊔ g ≤ Finset.univ.sup u := fun x ↦ by
    simp [u, Fin.univ_succ]
  refine (hφ.map_usc_le_sup_lsc (f ⊔ g) (hf.isUSC.sup hg.isUSC) 2 u hu hcov).trans ?_
  simp [u, Fin.univ_succ]

/-- Exact binary maxitivity of a weakly maxitive risk measure on continuous functions $C(E)$. -/
theorem map_sup_eq_of_isCont (hφ : IsWeaklyMaxitiveRiskMeasure φ) {f g : BorelBotFun E}
    (hf : f.IsCont) (hg : g.IsCont) : φ (f ⊔ g) = φ f ⊔ φ g :=
  le_antisymm (hφ.map_sup_le_of_isCont hf hg)
    (sup_le (hφ.mono le_sup_left) (hφ.mono le_sup_right))

/-- **Convexity on continuous real-valued functions (Examples 4.9(1))**: for any weakly maxitive
monetary risk measure `φ` on `[OpensMeasurableSpace E]`, the epigraph
`{(f, a) : C(E, ℝ) × ℝ | φ f ≤ a}` is convex over `ℝ`. -/
theorem convex_epigraph_ofContinuousMap [OpensMeasurableSpace E]
    (hφ : IsWeaklyMaxitiveRiskMeasure φ) :
    Convex ℝ {p : C(E, ℝ) × ℝ | φ (BorelBotFun.ofContinuousMap p.1) ≤ (p.2 : EReal)} := by
  rintro ⟨f, a⟩ (hfa : φ (BorelBotFun.ofContinuousMap f) ≤ (a : EReal))
    ⟨g, b⟩ (hgb : φ (BorelBotFun.ofContinuousMap g) ≤ (b : EReal)) t s ht hs hts
  change φ (BorelBotFun.ofContinuousMap (t • f + s • g)) ≤ ((t * a + s * b : ℝ) : EReal)
  let f₁ := (BorelBotFun.ofContinuousMap f).addConst (-a)
  let g₁ := (BorelBotFun.ofContinuousMap g).addConst (-b)
  have hf₁c : f₁.IsCont := BorelBotFun.isCont_iff_isUSC_and_isLSC.2
    ⟨(BorelBotFun.isCont_ofContinuousMap f).isUSC.addConst (-a),
      (BorelBotFun.isCont_ofContinuousMap f).isLSC.addConst (-a)⟩
  have hg₁c : g₁.IsCont := BorelBotFun.isCont_iff_isUSC_and_isLSC.2
    ⟨(BorelBotFun.isCont_ofContinuousMap g).isUSC.addConst (-b),
      (BorelBotFun.isCont_ofContinuousMap g).isLSC.addConst (-b)⟩
  have hf₁0 : φ f₁ ≤ 0 := by
    rw [hφ.map_addConst]; exact (add_le_add hfa le_rfl).trans_eq (by norm_cast; simp)
  have hg₁0 : φ g₁ ≤ 0 := by
    rw [hφ.map_addConst]; exact (add_le_add hgb le_rfl).trans_eq (by norm_cast; simp)
  have hpt : (BorelBotFun.ofContinuousMap (t • f + s • g)).addConst (-(t * a + s * b)) ≤
      f₁ ⊔ g₁ := fun x ↦ by
    simp only [BorelBotFun.addConst_apply, BorelBotFun.ofContinuousMap_apply,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, BorelBotFun.sup_apply, f₁, g₁]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    have h1 : f x + -a ≤ max (f x + -a) (g x + -b) := le_max_left _ _
    have h2 : g x + -b ≤ max (f x + -a) (g x + -b) := le_max_right _ _
    have hcomb : t * (f x + -a) + s * (g x + -b) ≤
        (t + s) * max (f x + -a) (g x + -b) := by nlinarith
    rw [hts, one_mul] at hcomb
    have hreal : t * f x + s * g x + -(t * a + s * b) ≤ max (f x + -a) (g x + -b) := by linarith
    rcases max_choice (f x + -a) (g x + -b) with hmax | hmax
    · rw [hmax] at hreal; exact (EReal.coe_le_coe_iff.2 hreal).trans le_sup_left
    · rw [hmax] at hreal; exact (EReal.coe_le_coe_iff.2 hreal).trans le_sup_right
  have hcomb0 : φ ((BorelBotFun.ofContinuousMap (t • f + s • g)).addConst (-(t * a + s * b))) ≤
      0 :=
    (hφ.mono hpt).trans ((hφ.map_sup_le_of_isCont hf₁c hg₁c).trans (sup_le hf₁0 hg₁0))
  rw [hφ.map_addConst] at hcomb0
  have hadd := add_le_add hcomb0 (le_refl ((t * a + s * b : ℝ) : EReal))
  have hcancel : ((-(t * a + s * b) : ℝ) : EReal) + ((t * a + s * b : ℝ) : EReal) = 0 := by
    norm_cast; ring
  rwa [add_assoc, hcancel, add_zero, zero_add] at hadd

end IsWeaklyMaxitiveRiskMeasure

end RiskMeasures

/-! ### 2. Induced Concentration and Bounded-Above Integral Representations -/

section BoundedRepresentation

/-- The concentration $J_A = \phi(-\infty 1_{A^c})$ induced by a functional
`φ : BorelBotFun E → EReal`, extended by `⊥` outside measurable sets. -/
def riskConcentration {E : Type*} [MeasurableSpace E] (φ : BorelBotFun E → EReal)
    (A : Set E) : EReal :=
  @dite _ (MeasurableSet A) (Classical.propDecidable _)
    (fun hA ↦ φ (BorelBotFun.complIndicatorBot E A hA)) (fun _ ↦ ⊥)

/-- Definitional unfolding of `riskConcentration`. -/
theorem riskConcentration_def {E : Type*} [MeasurableSpace E] (φ : BorelBotFun E → EReal)
    (A : Set E) :
    riskConcentration φ A =
      @dite _ (MeasurableSet A) (Classical.propDecidable _)
        (fun hA ↦ φ (BorelBotFun.complIndicatorBot E A hA)) (fun _ ↦ ⊥) := by rfl

@[simp, grind =]
theorem riskConcentration_of_measurableSet {E : Type*} [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) {A : Set E} (hA : MeasurableSet A) :
    riskConcentration φ A = φ (BorelBotFun.complIndicatorBot E A hA) := by
  classical simp [riskConcentration_def, hA]

@[simp, grind =]
theorem riskConcentration_of_not_measurableSet {E : Type*} [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) {A : Set E} (hA : ¬ MeasurableSet A) :
    riskConcentration φ A = ⊥ := by
  classical simp [riskConcentration_def, hA]

/-- Evaluation of a monetary risk measure on a constant indicator:
$\phi(c 1_A - \infty 1_{A^c}) = c + J_A$. -/
theorem riskConcentration_constIndicatorBot {E : Type*} [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} (hφ : IsBorelMonetaryRiskMeasure φ) (c : ℝ) {A : Set E}
    (hA : MeasurableSet A) :
    φ (BorelBotFun.constIndicatorBot E c A hA) = (c : EReal) + riskConcentration φ A := by
  rw [BorelBotFun.constIndicatorBot_def, hφ.map_addConst, riskConcentration_of_measurableSet φ hA,
    add_comm]

/-- For any monetary risk measure `φ`, `riskConcentration φ` is a concentration. -/
theorem IsBorelMonetaryRiskMeasure.isConcentration_riskConcentration {E : Type*}
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} (hφ : IsBorelMonetaryRiskMeasure φ) :
    IsConcentration (riskConcentration φ) where
  map_empty := by simp [hφ.map_bot]
  map_univ := by simp [hφ.map_zero]
  mono A B hA hB hAB := by
    rw [riskConcentration_of_measurableSet φ hA, riskConcentration_of_measurableSet φ hB]
    exact hφ.mono (BorelBotFun.complIndicatorBot_mono hA hB hAB)

/-- Universal lower bound $\phi_J(f) \le \phi(f)$ for any monetary risk measure `φ` and any
$f \in B(E)$. -/
theorem convexIntegral_riskConcentration_le {E : Type*} [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} (hφ : IsBorelMonetaryRiskMeasure φ) (f : BorelBotFun E) :
    convexIntegral (riskConcentration φ) f ≤ φ f := by
  rw [convexIntegral_def]
  refine iSup_le fun c ↦ ?_
  have hA : MeasurableSet {x : E | (c : EReal) < f x} := f.measurableSet_gt (c : EReal)
  have hle : BorelBotFun.constIndicatorBot E c {x | (c : EReal) < f x} hA ≤ f := fun x ↦ by
    classical by_cases hx : (c : EReal) < f x
    · rw [BorelBotFun.constIndicatorBot_apply]; simp only [Set.mem_ofPred_eq, hx, ↓reduceIte]
      exact hx.le
    · rw [BorelBotFun.constIndicatorBot_apply]; simp [Set.mem_ofPred_eq, hx]
  exact (riskConcentration_constIndicatorBot hφ c hA).symm.trans_le (hφ.mono hle)

private lemma le_const_sup_constIndicatorBot_grid {E : Type*} [MeasurableSpace E]
    {f : BorelBotFun E} {L M : ℝ} (hfM : ∀ x, f x ≤ (M : EReal)) (hLM : L < M) {N : ℕ}
    (hN : 1 ≤ N) :
    f ≤ BorelBotFun.const E L ⊔
      Finset.univ.sup (fun k : Fin N ↦
        BorelBotFun.constIndicatorBot E (L + ((k : ℝ) + 1) * ((M - L) / N))
          {x | ((L + (k : ℝ) * ((M - L) / N) : ℝ) : EReal) < f x}
          (f.measurableSet_gt _)) := fun x ↦ by
  rw [BorelBotFun.sup_apply, BorelBotFun.const_apply, BorelBotFun.finset_sup_apply]
  rcases le_or_gt (f x) (L : EReal) with hxL | hLx
  · exact hxL.trans le_sup_left
  · cases hfx : f x with
    | bot => rw [hfx] at hLx; exact (not_lt_bot hLx).elim
    | top => exact (f.apply_ne_top x hfx).elim
    | coe r =>
      rw [hfx] at hLx
      have hLr : L < r := EReal.coe_lt_coe_iff.1 hLx
      have hrM : r ≤ M := EReal.coe_le_coe_iff.1 (hfx ▸ hfM x)
      let δ : ℝ := (M - L) / N
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      have hδ : 0 < δ := div_pos (sub_pos.2 hLM) hNpos
      let u : ℝ := (r - L) / δ
      have hu0 : 0 < u := div_pos (sub_pos.2 hLr) hδ
      have huN : u ≤ N := by
        have hEq : (M - L) / δ = N := by
          dsimp [δ]
          rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (sub_ne_zero.2 hLM.ne')]
        exact hEq ▸ div_le_div_of_nonneg_right (by linarith) hδ.le
      have hc_pos : 1 ≤ ⌈u⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hu0).ne'
      have hc_le : ⌈u⌉₊ ≤ N := Nat.ceil_le.2 huN
      let k : Fin N := ⟨⌈u⌉₊ - 1, by omega⟩
      have hk_lt : (k : ℝ) < u := by
        have hlt_nat : (k : ℕ) < ⌈u⌉₊ := by dsimp [k]; omega
        exact Nat.lt_ceil.1 hlt_nat
      have hu_le : u ≤ (k : ℝ) + 1 := by
        have hk1 : (k : ℝ) + 1 = (⌈u⌉₊ : ℝ) := by
          dsimp [k]; exact_mod_cast Nat.sub_add_cancel hc_pos
        exact hk1 ▸ Nat.le_ceil u
      have hak : L + (k : ℝ) * δ < r := by
        have hmul : (k : ℝ) * δ < r - L := (lt_div_iff₀ hδ).1 hk_lt
        linarith
      have hbk : r ≤ L + ((k : ℝ) + 1) * δ := by
        have hmul : r - L ≤ ((k : ℝ) + 1) * δ := (div_le_iff₀ hδ).1 hu_le
        linarith
      refine le_sup_of_le_right ?_
      refine (EReal.coe_le_coe_iff.2 hbk).trans ?_
      refine (Finset.le_sup (f := fun j : Fin N ↦
        BorelBotFun.constIndicatorBot E (L + ((j : ℝ) + 1) * δ)
          {y | ((L + (j : ℝ) * δ : ℝ) : EReal) < f y} (f.measurableSet_gt _) x)
          (Finset.mem_univ k)).trans_eq' ?_
      have hmem : x ∈ {y | ((L + (k : ℝ) * δ : ℝ) : EReal) < f y} := by
        change ((L + (k : ℝ) * δ : ℝ) : EReal) < f x
        rw [hfx]; exact EReal.coe_lt_coe_iff.2 hak
      rw [BorelBotFun.constIndicatorBot_apply, ite_eq_left hmem]

private lemma le_of_forall_grid_bound {a b : EReal} {M : ℝ}
    (h : ∀ L : ℝ, L < M → ∀ N : ℕ, 1 ≤ N →
      a ≤ (L : EReal) ⊔ (b + (((M - L) / N : ℝ) : EReal))) : a ≤ b := by
  by_contra! hba
  obtain ⟨r, hbr, hra⟩ := EReal.lt_iff_exists_real_btwn.1 hba
  obtain ⟨r₁, hbr₁, hr₁r⟩ := EReal.lt_iff_exists_real_btwn.1 hbr
  have hε : 0 < r - r₁ := sub_pos.2 (EReal.coe_lt_coe_iff.1 hr₁r)
  let L : ℝ := min r (M - 1)
  have hLM : L < M := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hLr : (L : EReal) ≤ (r : EReal) := EReal.coe_le_coe_iff.2 (min_le_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((M - L) / (r - r₁)))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast this.le
  have hδ : (M - L) / N < r - r₁ := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hlt : (M - L) / (r - r₁) < N := lt_of_le_of_lt (le_max_right _ _) hN
    exact (div_lt_iff₀ hNpos).2 ((div_lt_iff₀ hε).1 hlt |>.trans_eq (mul_comm _ _))
  have hterm : b + (((M - L) / N : ℝ) : EReal) ≤ (r : EReal) :=
    (add_le_add hbr₁.le (EReal.coe_le_coe_iff.2 hδ.le)).trans_eq (by norm_cast; ring)
  exact hra.not_ge ((h L hLM N hN1).trans (sup_le hLr hterm))

/-- If `φ` is a maxitive monetary risk measure, `riskConcentration φ` is a maxitive
concentration. -/
theorem IsMaxitiveRiskMeasure.isMaxitiveConcentration_riskConcentration {E : Type*}
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} (hφ : IsMaxitiveRiskMeasure φ) :
    IsMaxitiveConcentration (riskConcentration φ) where
  toIsConcentration := hφ.toIsBorelMonetaryRiskMeasure.isConcentration_riskConcentration
  map_union_le A B hA hB := by
    rw [riskConcentration_of_measurableSet φ (hA.union hB),
      riskConcentration_of_measurableSet φ hA, riskConcentration_of_measurableSet φ hB,
      BorelBotFun.complIndicatorBot_union A B hA hB (hA.union hB)]
    exact hφ.map_sup_le _ _

/-- **Bounded-above maxitive integral representation**: for any maxitive
monetary risk measure `φ` and bounded-above $f \in \bar{B}(E)$,
$\phi(f) = \phi_J(f)$ where $J = \mathrm{riskConcentration}\,\phi$. -/
theorem IsMaxitiveRiskMeasure.eq_convexIntegral_of_isBoundedAbove {E : Type*} [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} (hφ : IsMaxitiveRiskMeasure φ) {f : BorelBotFun E}
    (hf : f.IsBoundedAbove) :
    φ f = convexIntegral (riskConcentration φ) f := by
  refine le_antisymm ?_ (convexIntegral_riskConcentration_le hφ.toIsBorelMonetaryRiskMeasure f)
  obtain ⟨M, hfM⟩ := BorelBotFun.isBoundedAbove_iff.1 hf
  refine le_of_forall_grid_bound (M := M) fun L hLM N hN ↦ ?_
  let δ : ℝ := (M - L) / N
  let g : Fin N → BorelBotFun E := fun k ↦
    BorelBotFun.constIndicatorBot E (L + ((k : ℝ) + 1) * δ)
      {x | ((L + (k : ℝ) * δ : ℝ) : EReal) < f x} (f.measurableSet_gt _)
  refine (hφ.mono (le_const_sup_constIndicatorBot_grid hfM hLM hN)).trans ?_
  refine (hφ.map_sup_le _ _).trans (sup_le ((hφ.map_const L).le.trans le_sup_left) ?_)
  refine le_sup_of_le_right ((hφ.map_finset_sup_le Finset.univ g).trans
    (Finset.sup_le fun k _ ↦ ?_))
  rw [riskConcentration_constIndicatorBot hφ.toIsBorelMonetaryRiskMeasure]
  have hd : ((L + ((k : ℝ) + 1) * δ : ℝ) : EReal) =
      ((L + (k : ℝ) * δ : ℝ) : EReal) + (δ : EReal) := by
    rw [← EReal.coe_add]; congr 1; ring
  have hrew : ((L + ((k : ℝ) + 1) * δ : ℝ) : EReal) +
      riskConcentration φ {x | ((L + (k : ℝ) * δ : ℝ) : EReal) < f x} =
      (((L + (k : ℝ) * δ : ℝ) : EReal) +
        riskConcentration φ {x | ((L + (k : ℝ) * δ : ℝ) : EReal) < f x}) + (δ : EReal) := by
    rw [hd]; abel
  rw [hrew, convexIntegral_def]
  exact add_le_add
    (le_iSup (fun c : ℝ ↦ (c : EReal) + riskConcentration φ {x | (c : EReal) < f x})
      (L + (k : ℝ) * δ)) le_rfl

/-- If `φ` is a weakly maxitive monetary risk measure on `[OpensMeasurableSpace E]`, then
`riskConcentration φ` is a weakly maxitive concentration. -/
theorem IsWeaklyMaxitiveRiskMeasure.isWeaklyMaxitiveConcentration_riskConcentration {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ : BorelBotFun E → EReal} (hφ : IsWeaklyMaxitiveRiskMeasure φ) :
    IsWeaklyMaxitiveConcentration (riskConcentration φ) where
  toIsConcentration := hφ.toIsBorelMonetaryRiskMeasure.isConcentration_riskConcentration
  map_closed_le_sup_open C hC N O hO hcov := by
    have hCm : MeasurableSet C := hC.measurableSet
    let g : Fin N → BorelBotFun E := fun i ↦
      BorelBotFun.complIndicatorBot E (O i) (hO i).measurableSet
    have hcov_fn : BorelBotFun.complIndicatorBot E C hCm ≤ Finset.univ.sup g := fun x ↦ by
      classical by_cases hx : x ∈ C
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
        rw [BorelBotFun.complIndicatorBot_apply_of_mem hCm hx, BorelBotFun.finset_sup_apply]
        exact (BorelBotFun.complIndicatorBot_apply_of_mem (hO i).measurableSet hi).symm.trans_le
          (Finset.le_sup (f := fun j ↦ g j x) (Finset.mem_univ i))
      · simp [BorelBotFun.complIndicatorBot_apply_of_notMem hCm hx]
    rw [riskConcentration_of_measurableSet φ hCm]
    refine (hφ.map_usc_le_sup_lsc _ (BorelBotFun.isUSC_complIndicatorBot_of_isClosed hCm hC) N g
      (fun i ↦ BorelBotFun.isLSC_complIndicatorBot_of_isOpen (hO i).measurableSet (hO i))
      hcov_fn).trans_eq ?_
    exact Finset.sup_congr rfl fun i _ ↦
      (riskConcentration_of_measurableSet φ (hO i).measurableSet).symm

/-- **Bounded-above continuous weakly maxitive integral representation**:
for any weakly maxitive monetary risk measure `φ` and $f \in \bar{C}(E)$ (`f.IsBoundedAboveCont`),
$\phi(f) = \phi_J(f)$ where $J = \mathrm{riskConcentration}\,\phi$. -/
theorem IsWeaklyMaxitiveRiskMeasure.eq_convexIntegral_of_isBoundedAboveCont {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} (hφ : IsWeaklyMaxitiveRiskMeasure φ) {f : BorelBotFun E}
    (hf : f.IsBoundedAboveCont) :
    φ f = convexIntegral (riskConcentration φ) f := by
  refine le_antisymm ?_ (convexIntegral_riskConcentration_le hφ.toIsBorelMonetaryRiskMeasure f)
  obtain ⟨hfCont, hfBdd⟩ := BorelBotFun.isBoundedAboveCont_iff.1 hf
  obtain ⟨M, hfM⟩ := BorelBotFun.isBoundedAbove_iff.1 hfBdd
  refine le_of_forall_grid_bound (M := M) fun L hLM N hN ↦ ?_
  let δ : ℝ := (M - L) / N
  let g : Option (Fin N) → BorelBotFun E := Option.elim' (BorelBotFun.const E L) fun k ↦
    BorelBotFun.constIndicatorBot E (L + ((k : ℝ) + 1) * δ)
      {x | ((L + (k : ℝ) * δ : ℝ) : EReal) < f x} (f.measurableSet_gt _)
  have hgLSC : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), (g o).IsLSC := fun o _ ↦ by
    cases o with
    | none => exact (BorelBotFun.isCont_const L).isLSC
    | some k =>
      exact BorelBotFun.isLSC_constIndicatorBot_of_isOpen _ (f.measurableSet_gt _)
        ((BorelBotFun.isLSC_iff.1 hfCont.isLSC).isOpen_preimage _)
  have hcov : f ≤ (Finset.univ : Finset (Option (Fin N))).sup g := fun x ↦ by
    refine (le_const_sup_constIndicatorBot_grid hfM hLM hN x).trans ?_
    rw [BorelBotFun.sup_apply, BorelBotFun.finset_sup_apply, BorelBotFun.finset_sup_apply]
    refine sup_le ?_ (Finset.sup_le fun k _ ↦ ?_)
    · exact Finset.le_sup (f := fun o : Option (Fin N) ↦ g o x) (Finset.mem_univ none)
    · exact Finset.le_sup (f := fun o : Option (Fin N) ↦ g o x) (Finset.mem_univ (some k))
  refine (hφ.map_usc_le_finset_sup_lsc hfCont.isUSC Finset.univ hgLSC hcov).trans
    (Finset.sup_le fun o _ ↦ ?_)
  cases o with
  | none => exact (hφ.map_const L).le.trans le_sup_left
  | some k =>
    refine le_sup_of_le_right ?_
    change φ (BorelBotFun.constIndicatorBot E (L + ((k : ℝ) + 1) * δ) _ _) ≤ _
    rw [riskConcentration_constIndicatorBot hφ.toIsBorelMonetaryRiskMeasure]
    have hd : ((L + ((k : ℝ) + 1) * δ : ℝ) : EReal) =
        ((L + (k : ℝ) * δ : ℝ) : EReal) + (δ : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    have hrew : ((L + ((k : ℝ) + 1) * δ : ℝ) : EReal) +
        riskConcentration φ {x | ((L + (k : ℝ) * δ : ℝ) : EReal) < f x} =
        (((L + (k : ℝ) * δ : ℝ) : EReal) +
          riskConcentration φ {x | ((L + (k : ℝ) * δ : ℝ) : EReal) < f x}) + (δ : EReal) := by
      rw [hd]; abel
    rw [hrew, convexIntegral_def]
    exact add_le_add
      (le_iSup (fun c : ℝ ↦ (c : EReal) + riskConcentration φ {x | (c : EReal) < f x})
        (L + (k : ℝ) * δ)) le_rfl

end BoundedRepresentation

/-! ### 3. Unbounded Domains $B_\phi(E)$ and $C_\phi(E)$, Tail Decay, and Theorem 3.5 -/

section UnboundedRepresentation

/-- Membership in $B_\phi(E)$: there exists a real $t > 1$ such that $\phi(t f) < \infty$. -/
def InExpDomain {E : Type*} [MeasurableSpace E] (φ : BorelBotFun E → EReal)
    (f : BorelBotFun E) : Prop :=
  ∃ (t : ℝ) (ht : 1 < t), φ (f.posSMul t (zero_le_one.trans ht.le)) < ⊤

/-- Definitional unfolding of `InExpDomain`. -/
theorem inExpDomain_def {E : Type*} [MeasurableSpace E] (φ : BorelBotFun E → EReal)
    (f : BorelBotFun E) :
    InExpDomain φ f ↔ ∃ (t : ℝ) (ht : 1 < t), φ (f.posSMul t (zero_le_one.trans ht.le)) < ⊤ :=
  Iff.rfl

@[grind =] theorem inExpDomain_iff {E : Type*} [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} {f : BorelBotFun E} :
    InExpDomain φ f ↔ ∃ (t : ℝ) (ht : 1 < t), φ (f.posSMul t (zero_le_one.trans ht.le)) < ⊤ :=
  Iff.rfl

/-- Membership in $C_\phi(E) = C(E) \cap B_\phi(E)$: `f` is continuous into `EReal` and belongs to
`InExpDomain φ`. -/
def InContExpDomain {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) (f : BorelBotFun E) : Prop :=
  f.IsCont ∧ InExpDomain φ f

/-- Definitional unfolding of `InContExpDomain`. -/
theorem inContExpDomain_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ : BorelBotFun E → EReal) (f : BorelBotFun E) :
    InContExpDomain φ f ↔ f.IsCont ∧ InExpDomain φ f := Iff.rfl

@[grind =] theorem inContExpDomain_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} {f : BorelBotFun E} :
    InContExpDomain φ f ↔ f.IsCont ∧ InExpDomain φ f := Iff.rfl

/-- Every bounded-above function $f \in \bar{B}(E)$ belongs to $B_\phi(E)$ for any monetary risk
measure `φ`. -/
theorem BorelBotFun.IsBoundedAbove.inExpDomain {E : Type*} [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} {f : BorelBotFun E} (hf : f.IsBoundedAbove)
    (hφ : IsBorelMonetaryRiskMeasure φ) : InExpDomain φ f := by
  obtain ⟨M, hM⟩ := BorelBotFun.isBoundedAbove_iff.1 hf
  refine ⟨2, one_lt_two, lt_top_iff_ne_top.2 (hφ.ne_top_of_isBoundedAbove ?_)⟩
  refine BorelBotFun.isBoundedAbove_iff.2 ⟨2 * M, fun x ↦ ?_⟩
  rw [BorelBotFun.posSMul_apply]
  exact (mul_le_mul_of_nonneg_left (hM x) (EReal.coe_nonneg.2 zero_le_two)).trans_eq
    (by norm_cast)

/-- Every bounded-above continuous function $f \in \bar{C}(E)$ belongs to $C_\phi(E)$ for any
monetary risk measure `φ`. -/
theorem BorelBotFun.IsBoundedAboveCont.inContExpDomain {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} {f : BorelBotFun E}
    (hf : f.IsBoundedAboveCont) (hφ : IsBorelMonetaryRiskMeasure φ) : InContExpDomain φ f := by
  obtain ⟨hfc, hfb⟩ := BorelBotFun.isBoundedAboveCont_iff.1 hf
  exact ⟨hfc, hfb.inExpDomain hφ⟩

/-- For a weakly maxitive monetary risk measure `φ`, every $f \in C_\phi(E)$ satisfies
$\phi(f) < \infty$ (`φ f < ⊤`). -/
theorem IsWeaklyMaxitiveRiskMeasure.lt_top_of_inContExpDomain {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} (hφ : IsWeaklyMaxitiveRiskMeasure φ)
    {f : BorelBotFun E} (hf : InContExpDomain φ f) : φ f < ⊤ := by
  obtain ⟨hfCont, t, ht1, hφt⟩ := inContExpDomain_iff.1 hf
  have ht0 : 0 ≤ t := zero_le_one.trans ht1.le
  have hle : f ≤ (0 : BorelBotFun E) ⊔ f.posSMul t ht0 := fun x ↦ by
    rw [BorelBotFun.sup_apply, BorelBotFun.zero_apply, BorelBotFun.posSMul_apply]
    rcases le_or_gt (f x) 0 with hx0 | hxpos
    · exact hx0.trans le_sup_left
    · cases hfx : f x with
      | bot => rw [hfx] at hxpos; exact (not_lt_bot hxpos).elim
      | top => exact (f.apply_ne_top x hfx).elim
      | coe r =>
        have hr0 : 0 < r := EReal.coe_pos.1 (hfx ▸ hxpos)
        refine le_sup_of_le_right ?_
        rw [← EReal.coe_mul]
        exact EReal.coe_le_coe_iff.2 (by nlinarith)
  have hsup : φ ((0 : BorelBotFun E) ⊔ f.posSMul t ht0) ≤ 0 ⊔ φ (f.posSMul t ht0) := by
    refine (hφ.map_sup_le_of_isCont BorelBotFun.isCont_zero (hfCont.posSMul ht0)).trans ?_
    rw [hφ.map_zero]
  exact lt_of_le_of_lt ((hφ.mono hle).trans hsup) (sup_lt_iff.2 ⟨EReal.zero_lt_top, hφt⟩)

/-- **Tail decay for non-strict superlevels**: if `φ` is a monetary risk
measure and $f \in B_\phi(E)$, then
$\lim_{m \to \infty} \phi(f 1_{\{f \ge m\}} - \infty 1_{\{f < m\}}) = -\infty$. -/
theorem IsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_ge_bot {E : Type*}
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} (hφ : IsBorelMonetaryRiskMeasure φ)
    {f : BorelBotFun E} (hf : InExpDomain φ f)
    (hmeas : ∀ m : ℕ, MeasurableSet {x : E | ((m : ℝ) : EReal) ≤ f x} :=
      fun m ↦ f.measurableSet_ge ((m : ℝ) : EReal)) :
    Tendsto (fun m : ℕ ↦ φ (f.indicatorBot {x | ((m : ℝ) : EReal) ≤ f x} (hmeas m)))
      atTop (𝓝 ⊥) := by
  obtain ⟨t, ht1, hφt⟩ := inExpDomain_iff.1 hf
  have ht0 : 0 ≤ t := zero_le_one.trans ht1.le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, φ (f.posSMul t ht0) ≤ (C : EReal) := by
    cases h : φ (f.posSMul t ht0) with
    | bot => exact ⟨0, bot_le⟩
    | coe r => exact ⟨r, le_rfl⟩
    | top => exact absurd (h ▸ hφt) (lt_irrefl ⊤)
  have hpt : ∀ m : ℕ,
      φ (f.indicatorBot {x | ((m : ℝ) : EReal) ≤ f x} (hmeas m)) ≤
        ((C + (1 - t) * m : ℝ) : EReal) := fun m ↦ by
    have hdom : (f.indicatorBot {x | ((m : ℝ) : EReal) ≤ f x} (hmeas m)).addConst (-(m : ℝ)) ≤
        (f.posSMul t ht0).addConst (-(t * m)) := fun x ↦ by
      rw [BorelBotFun.addConst_apply, BorelBotFun.addConst_apply, BorelBotFun.posSMul_apply]
      classical by_cases hx : ((m : ℝ) : EReal) ≤ f x
      · rw [BorelBotFun.indicatorBot_apply_of_mem _ _ hx]
        cases hfx : f x with
        | bot =>
          rw [hfx] at hx
          exact absurd hx (not_le_of_gt (EReal.bot_lt_coe _))
        | top => exact (f.apply_ne_top x hfx).elim
        | coe r =>
          have hmr : (m : ℝ) ≤ r := EReal.coe_le_coe_iff.1 (hfx ▸ hx)
          rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add]
          exact EReal.coe_le_coe_iff.2 (by nlinarith)
      · rw [BorelBotFun.indicatorBot_apply_of_notMem _ _ hx]; simp
    have h1 := hφ.mono hdom
    rw [hφ.map_addConst, hφ.map_addConst] at h1
    have h2 : φ (f.indicatorBot {x | ((m : ℝ) : EReal) ≤ f x} (hmeas m)) + (-(m : ℝ) : EReal) ≤
        ((C - t * m : ℝ) : EReal) :=
      h1.trans ((add_le_add hC le_rfl).trans_eq
        (by rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring))
    have h3 := add_le_add h2 (le_refl ((m : ℝ) : EReal))
    have hcancel : (-(m : ℝ) : EReal) + ((m : ℝ) : EReal) = 0 := by norm_cast; ring
    have hrhs : ((C - t * m : ℝ) : EReal) + ((m : ℝ) : EReal) =
        ((C + (1 - t) * m : ℝ) : EReal) := by norm_cast; ring
    rwa [add_assoc, hcancel, add_zero, hrhs] at h3
  rw [EReal.tendsto_nhds_bot_iff_real]; intro B
  have hlin : Tendsto (fun m : ℕ ↦ C + (1 - t) * (m : ℝ)) atTop atBot :=
    tendsto_atBot_add_const_left _ C
      (tendsto_const_nhds.neg_mul_atTop (by linarith) tendsto_natCast_atTop_atTop)
  filter_upwards [hlin.eventually (eventually_lt_atBot B)] with m hm
  exact (hpt m).trans_lt (EReal.coe_lt_coe_iff.2 hm)

/-- **Tail decay for strict superlevels**: if `φ` is a monetary risk measure
and $f \in B_\phi(E)$, then
$\lim_{m \to \infty} \phi(f 1_{\{f > m\}} - \infty 1_{\{f \le m\}}) = -\infty$. -/
theorem IsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_gt_bot {E : Type*}
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} (hφ : IsBorelMonetaryRiskMeasure φ)
    {f : BorelBotFun E} (hf : InExpDomain φ f)
    (hmeas : ∀ m : ℕ, MeasurableSet {x : E | ((m : ℝ) : EReal) < f x} :=
      fun m ↦ f.measurableSet_gt ((m : ℝ) : EReal)) :
    Tendsto (fun m : ℕ ↦ φ (f.indicatorBot {x | ((m : ℝ) : EReal) < f x} (hmeas m)))
      atTop (𝓝 ⊥) := by
  have hge := hφ.tendsto_map_indicatorBot_ge_bot hf
  rw [EReal.tendsto_nhds_bot_iff_real] at hge ⊢
  intro B
  filter_upwards [hge B] with m hm
  have hle : f.indicatorBot {x | ((m : ℝ) : EReal) < f x} (hmeas m) ≤
      f.indicatorBot {x | ((m : ℝ) : EReal) ≤ f x} (f.measurableSet_ge _) :=
    BorelBotFun.indicatorBot_mono le_rfl (hmeas m) (f.measurableSet_ge _)
      fun _ (hx : ((m : ℝ) : EReal) < _) ↦ hx.le
  exact (hφ.mono hle).trans_lt hm

private lemma le_minConst_sup_indicatorBot_gt {E : Type*} [MeasurableSpace E]
    (f : BorelBotFun E) (n : ℕ) :
    f ≤ f.minConst n ⊔
      f.indicatorBot {x | ((n : ℝ) : EReal) < f x} (f.measurableSet_gt _) := fun x ↦ by
  rw [BorelBotFun.sup_apply, BorelBotFun.minConst_apply]
  rcases le_or_gt (f x) ((n : ℝ) : EReal) with hxn | hnx
  · exact (le_inf le_rfl hxn).trans le_sup_left
  · exact (BorelBotFun.indicatorBot_apply_of_mem f (f.measurableSet_gt _) hnx).symm.trans_le
      le_sup_right

private lemma le_of_forall_sup_tendsto_bot {a b : EReal} {u : ℕ → EReal}
    (hle : ∀ n : ℕ, a ≤ b ⊔ u n) (hu : Tendsto u atTop (𝓝 ⊥)) : a ≤ b := by
  by_contra! hlt
  obtain ⟨r, hbr, hra⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨n, hn⟩ := ((EReal.tendsto_nhds_bot_iff_real.1 hu) r).exists
  exact hra.not_ge ((hle n).trans (sup_lt_iff.2 ⟨hbr, hn⟩).le)

/-- **Unbounded maxitive integral representation (`\label{thm:repII}`, Part 1)**: if `φ` is a
maxitive monetary risk measure, then $\phi(f) = \phi_J(f)$ for all $f \in B_\phi(E)$. -/
theorem IsMaxitiveRiskMeasure.eq_convexIntegral_of_inExpDomain {E : Type*} [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} (hφ : IsMaxitiveRiskMeasure φ) {f : BorelBotFun E}
    (hf : InExpDomain φ f) :
    φ f = convexIntegral (riskConcentration φ) f := by
  have hJ := hφ.toIsBorelMonetaryRiskMeasure.isConcentration_riskConcentration
  refine le_antisymm ?_ (convexIntegral_riskConcentration_le hφ.toIsBorelMonetaryRiskMeasure f)
  refine le_of_forall_sup_tendsto_bot (fun n ↦ ?_)
    (hφ.toIsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_gt_bot hf)
  refine (hφ.mono (le_minConst_sup_indicatorBot_gt f n)).trans
    ((hφ.map_sup_le _ _).trans (sup_le_sup_right ?_ _))
  rw [hφ.eq_convexIntegral_of_isBoundedAbove (BorelBotFun.isBoundedAbove_minConst f n)]
  exact convexIntegral_mono hJ (f.minConst_le n)

/-- **Unbounded weakly maxitive integral representation (`\label{thm:repII}`, Part 2)**:
if `φ` is a weakly maxitive monetary risk measure, then $\phi(f) = \phi_J(f)$ for all
$f \in C_\phi(E)$. -/
theorem IsWeaklyMaxitiveRiskMeasure.eq_convexIntegral_of_inContExpDomain {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    {φ : BorelBotFun E → EReal} (hφ : IsWeaklyMaxitiveRiskMeasure φ) {f : BorelBotFun E}
    (hf : InContExpDomain φ f) :
    φ f = convexIntegral (riskConcentration φ) f := by
  obtain ⟨hfCont, hfExp⟩ := inContExpDomain_iff.1 hf
  have hJ := hφ.toIsBorelMonetaryRiskMeasure.isConcentration_riskConcentration
  refine le_antisymm ?_ (convexIntegral_riskConcentration_le hφ.toIsBorelMonetaryRiskMeasure f)
  refine le_of_forall_sup_tendsto_bot (fun n ↦ ?_)
    (hφ.toIsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_gt_bot hfExp)
  let g : Fin 2 → BorelBotFun E :=
    ![f.minConst n, f.indicatorBot {x | ((n : ℝ) : EReal) < f x} (f.measurableSet_gt _)]
  have hgLSC : ∀ i, (g i).IsLSC := Fin.forall_fin_two.2
    ⟨(hfCont.minConst n).isLSC, BorelBotFun.isLSC_indicatorBot_gt hfCont.isLSC n⟩
  have hcov : f ≤ Finset.univ.sup g := fun x ↦ by
    simpa [g, Fin.univ_succ] using le_minConst_sup_indicatorBot_gt f n x
  refine (hφ.map_usc_le_sup_lsc f hfCont.isUSC 2 g hgLSC hcov).trans
    (Finset.sup_le fun i _ ↦ ?_)
  fin_cases i
  · refine le_sup_of_le_left ?_
    change φ (f.minConst n) ≤ convexIntegral (riskConcentration φ) f
    rw [hφ.eq_convexIntegral_of_isBoundedAboveCont (hfCont.isBoundedAboveCont_minConst n)]
    exact convexIntegral_mono hJ (f.minConst_le n)
  · exact le_sup_right
end UnboundedRepresentation

/-! ### 4. LDP and LP for Pairs of Monetary Risk Measures and Appendix A -/

section RiskPairLDPAndLP

/-- A pair `(φ_low, φ_up)` of functionals on `BorelBotFun E` satisfies the *large deviation
principle* (LDP) with rate function `I : E → ℝ≥0∞` if for every measurable set `A`,
$-\inf_{x \in \mathrm{int}(A)} I(x) \le \underline{J}_A \le \overline{J}_A \le
-\inf_{x \in \mathrm{cl}(A)} I(x)$. -/
def HasRiskPairLDP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ_low φ_up : BorelBotFun E → EReal) (I : E → ℝ≥0∞) : Prop :=
  ∀ A : Set E, MeasurableSet A →
    -((⨅ x ∈ interior A, I x : ℝ≥0∞) : EReal) ≤ riskConcentration φ_low A ∧
      riskConcentration φ_low A ≤ riskConcentration φ_up A ∧
      riskConcentration φ_up A ≤ -((⨅ x ∈ closure A, I x : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `HasRiskPairLDP`. -/
theorem hasRiskPairLDP_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ_low φ_up : BorelBotFun E → EReal) (I : E → ℝ≥0∞) :
    HasRiskPairLDP φ_low φ_up I ↔
      ∀ A : Set E, MeasurableSet A →
        -((⨅ x ∈ interior A, I x : ℝ≥0∞) : EReal) ≤ riskConcentration φ_low A ∧
          riskConcentration φ_low A ≤ riskConcentration φ_up A ∧
          riskConcentration φ_up A ≤ -((⨅ x ∈ closure A, I x : ℝ≥0∞) : EReal) := Iff.rfl

@[grind =] theorem hasRiskPairLDP_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} {I : E → ℝ≥0∞} :
    HasRiskPairLDP φ_low φ_up I ↔
      ∀ A : Set E, MeasurableSet A →
        -((⨅ x ∈ interior A, I x : ℝ≥0∞) : EReal) ≤ riskConcentration φ_low A ∧
          riskConcentration φ_low A ≤ riskConcentration φ_up A ∧
          riskConcentration φ_up A ≤ -((⨅ x ∈ closure A, I x : ℝ≥0∞) : EReal) := Iff.rfl

/-- Equivalent open-lower / closed-upper characterization of `HasRiskPairLDP` for a pair of
monetary risk measures on `[OpensMeasurableSpace E]`. -/
theorem hasRiskPairLDP_iff_open_closed {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ_low φ_up : BorelBotFun E → EReal}
    (h_low : IsBorelMonetaryRiskMeasure φ_low) (h_up : IsBorelMonetaryRiskMeasure φ_up)
    (I : E → ℝ≥0∞) :
    HasRiskPairLDP φ_low φ_up I ↔
      (∀ O : Set E, IsOpen O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ riskConcentration φ_low O) ∧
        (∀ A : Set E, MeasurableSet A → riskConcentration φ_low A ≤ riskConcentration φ_up A) ∧
        (∀ C : Set E, IsClosed C →
          riskConcentration φ_up C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) := by
  have hJ_low := h_low.isConcentration_riskConcentration
  have hJ_up := h_up.isConcentration_riskConcentration
  constructor
  · intro h
    refine ⟨fun O hO ↦ ?_, fun A hA ↦ (h A hA).2.1, fun C hC ↦ ?_⟩
    · simpa only [hO.interior_eq] using (h O hO.measurableSet).1
    · simpa only [hC.closure_eq] using (h C hC.measurableSet).2.2
  · rintro ⟨hO, hle, hC⟩ A hA
    refine ⟨(hO (interior A) isOpen_interior).trans
      (hJ_low.mono isOpen_interior.measurableSet hA interior_subset), hle A hA,
      (hJ_up.mono hA isClosed_closure.measurableSet subset_closure).trans
        (hC (closure A) isClosed_closure)⟩

/-- A pair `(φ_low, φ_up)` satisfies the *Laplace principle* (LP) with rate function
`I : E → ℝ≥0∞` if $\underline{\phi}(f) = \overline{\phi}(f) = \sup_{x \in E} \{f(x) - I(x)\}$ for
all $f \in C_{\overline{\phi}}(E)$. -/
def HasRiskPairLP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ_low φ_up : BorelBotFun E → EReal) (I : E → ℝ≥0∞) : Prop :=
  ∀ f : BorelBotFun E, InContExpDomain φ_up f →
    φ_low f = (⨆ x : E, (f x - (I x : EReal))) ∧
      φ_up f = (⨆ x : E, (f x - (I x : EReal)))

/-- Definitional unfolding of `HasRiskPairLP`. -/
theorem hasRiskPairLP_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ_low φ_up : BorelBotFun E → EReal) (I : E → ℝ≥0∞) :
    HasRiskPairLP φ_low φ_up I ↔
      ∀ f : BorelBotFun E, InContExpDomain φ_up f →
        φ_low f = (⨆ x : E, (f x - (I x : EReal))) ∧
          φ_up f = (⨆ x : E, (f x - (I x : EReal))) := Iff.rfl

@[grind =] theorem hasRiskPairLP_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} {I : E → ℝ≥0∞} :
    HasRiskPairLP φ_low φ_up I ↔
      ∀ f : BorelBotFun E, InContExpDomain φ_up f →
        φ_low f = (⨆ x : E, (f x - (I x : EReal))) ∧
          φ_up f = (⨆ x : E, (f x - (I x : EReal))) := Iff.rfl

/-- **LDP implies LP for pairs of monetary risk measures**: on
`[OpensMeasurableSpace E]`, if `φ_low` is a monetary risk measure, `φ_up` is a weakly maxitive
monetary risk measure, `φ_low f ≤ φ_up f` for all `f`, and `(φ_low, φ_up)` satisfies the LDP with
rate function `I`, then `(φ_low, φ_up)` satisfies the LP with rate function `I`. -/
theorem HasRiskPairLDP.hasRiskPairLP {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ_low φ_up : BorelBotFun E → EReal} {I : E → ℝ≥0∞}
    (h_low : IsBorelMonetaryRiskMeasure φ_low) (h_up : IsWeaklyMaxitiveRiskMeasure φ_up)
    (h_le : ∀ f : BorelBotFun E, φ_low f ≤ φ_up f)
    (hLDP : HasRiskPairLDP φ_low φ_up I) :
    HasRiskPairLP φ_low φ_up I := by
  have hJ_low := h_low.isConcentration_riskConcentration
  have hJ_up := h_up.toIsBorelMonetaryRiskMeasure.isConcentration_riskConcentration
  obtain ⟨hO, -, hC⟩ :=
    (hasRiskPairLDP_iff_open_closed h_low h_up.toIsBorelMonetaryRiskMeasure I).1 hLDP
  intro f hf
  obtain ⟨hfCont, _⟩ := inContExpDomain_iff.1 hf
  have hlow_ge : (⨆ x : E, (f x - (I x : EReal))) ≤ φ_low f :=
    ((duality_lower_iff hJ_low I).1 hO f hfCont.isLSC).trans
      (convexIntegral_riskConcentration_le h_low f)
  have hup_le : φ_up f ≤ (⨆ x : E, (f x - (I x : EReal))) := by
    rw [h_up.eq_convexIntegral_of_inContExpDomain hf]
    exact (duality_upper_iff hJ_up I).1 hC f hfCont.isUSC
  exact ⟨le_antisymm ((h_le f).trans hup_le) hlow_ge,
    le_antisymm hup_le (hlow_ge.trans (h_le f))⟩

end RiskPairLDPAndLP

end Papers.arxiv_2207_05982

end

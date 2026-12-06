module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.BranchingProcess.ContinuousTime.Semigroup

/-!
# Core Definitions and Flow-Invariance Identities for Conditioned Markov Branching Processes

This module defines the paper-specific predicates, generating-function remainders, auxiliary
integral transforms, and norming functions for Azam A. Imomov's paper
*"On conditioned limit structure of the Markov Branching Process without finite second moment"*
(`arXiv:2201.01941v1`), built directly on `ProbabilityTheory.IsMarkovBranchingRates`,
`ProbabilityTheory.HasFiniteBranchingMean`, `ProbabilityTheory.mbpInfinitesimalPGF`,
`ProbabilityTheory.mbpPGF`, `ProbabilityTheory.mbpTransitionProb`, and
`Asymptotics.IsSlowlyVarying`.

## Main declarations

- `Papers.arxiv_2201_01941.HasCriticalRegularVariation`: Karamata regular variation condition
  $f(s) = (1 - s)^{1 + \nu} L(1 / (1 - s))$ on $[0, 1)$ with $0 < \nu \le 1$ and slowly varying
  $L$ (Eq. (1.7)).
- `Papers.arxiv_2201_01941.HasXLogXCondition`: $x \log x$ integrability condition
  $\sum_{j=0}^\infty a_j j \ln j < \infty$ in the non-critical regime (Eq. (2.12)).
- `Papers.arxiv_2201_01941.IsCriticalNormingSeq`,
  `Papers.arxiv_2201_01941.mbpCriticalNorming`: asymptotic inverse norming property
  $\mathcal{N}(t) L^{1/\nu}((\nu t)^{1/\nu} / \mathcal{N}(t)) \to 1$ (Eq. (2.3)) and canonical
  construction $\mathcal{N}(t) = (\nu t)^{1/\nu} q(t)$.
- `Papers.arxiv_2201_01941.mbpRemainder`, `Papers.arxiv_2201_01941.mbpSurvivalProb`,
  `Papers.arxiv_2201_01941.mbpAsymptoticFactorTime`,
  `Papers.arxiv_2201_01941.mbpAsymptoticFactor`,
  `Papers.arxiv_2201_01941.mbpIntegralTransform`,
  `Papers.arxiv_2201_01941.mbpInvSlowlyVarying`: remainder $R(t; s) = q - F(t; s)$, survival
  probability $q(t) = R(t; 0)$, non-critical factors $\mathcal{A}(t; s)$ and $\mathcal{A}(s)$
  (Eqs. (2.1), (2.10)), integral transform $\mathcal{M}(s)$ (Eqs. (2.4), (2.6)), and reciprocal
  slowly varying function $L_\mu(x) = 1 / L(x)$.
- `Papers.arxiv_2201_01941.mbpTransitionProb_pos`,
  `Papers.arxiv_2201_01941.mbpPGF_lt_one_of_lt_one`,
  `Papers.arxiv_2201_01941.mbpPGF_lt_extinctionProb`,
  `Papers.arxiv_2201_01941.extinctionProb_lt_mbpPGF`,
  `Papers.arxiv_2201_01941.mbpPGF_mem_Ico_and_ne_extinctionProb`,
  `Papers.arxiv_2201_01941.integral_inv_mbpInfinitesimalPGF_eq`,
  `Papers.arxiv_2201_01941.hasDerivAt_mbpPGF_right`: strict positivity $P_{ij}(t) > 0$,
  order-preserving flow invariance of $F(t; s)$ relative to $q$, separation-of-variables
  integral identity (Eq. (2.5)), and spatial derivative $\partial_s F(t; s) = f(F(t; s)) / f(s)$.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`):
  - Section 1 (`\label{MySec:1}`, Eq. (1.7)): `HasCriticalRegularVariation`.
  - Section 2 (Eqs. (2.1), (2.3), (2.5)–(2.6), (2.10), (2.12)): `mbpRemainder`,
    `mbpAsymptoticFactorTime`, `IsCriticalNormingSeq`, `mbpCriticalNorming`,
    `mbpIntegralTransform`, `mbpSurvivalProb`, `mbpAsymptoticFactor`, `HasXLogXCondition`,
    `mbpTransitionProb_pos`, `mbpPGF_lt_one_of_lt_one`, `mbpPGF_lt_extinctionProb`,
    `extinctionProb_lt_mbpPGF`, `mbpPGF_mem_Ico_and_ne_extinctionProb`,
    `integral_inv_mbpInfinitesimalPGF_eq`, `hasDerivAt_mbpPGF_right`.
  - Section 3 (Eq. (3.8)): `mbpInvSlowlyVarying`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Regularity conditions and auxiliary transforms -/

section CoreDefs

/-- Karamata regular variation condition (1.7) in the critical regime: $0 < \nu \le 1$, $L$ is
Borel measurable and slowly varying at $+\infty$, and $f(s) = (1 - s)^{1 + \nu} L(1 / (1 - s))$
for all $s \in [0, 1)$. -/
@[expose] def HasCriticalRegularVariation (a : ℕ → ℝ) (ν : ℝ) (L : ℝ → ℝ) : Prop :=
  0 < ν ∧ ν ≤ 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
    ∀ s ∈ Ico (0 : ℝ) 1,
      mbpInfinitesimalPGF a s = (1 - s) ^ (1 + ν) * L (1 / (1 - s))

/-- Definitional unfolding of `HasCriticalRegularVariation`. -/
theorem hasCriticalRegularVariation_def (a : ℕ → ℝ) (ν : ℝ) (L : ℝ → ℝ) :
    HasCriticalRegularVariation a ν L =
      (0 < ν ∧ ν ≤ 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
        ∀ s ∈ Ico (0 : ℝ) 1,
          mbpInfinitesimalPGF a s = (1 - s) ^ (1 + ν) * L (1 / (1 - s))) := rfl

@[simp, grind =]
theorem hasCriticalRegularVariation_iff (a : ℕ → ℝ) (ν : ℝ) (L : ℝ → ℝ) :
    HasCriticalRegularVariation a ν L ↔
      0 < ν ∧ ν ≤ 1 ∧ Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧
        ∀ s ∈ Ico (0 : ℝ) 1,
          mbpInfinitesimalPGF a s = (1 - s) ^ (1 + ν) * L (1 / (1 - s)) := Iff.rfl

/-- Non-critical $x \log x$ summability condition (2.12):
$\sum_{j=0}^\infty a_j j \ln j < \infty$. -/
@[expose] def HasXLogXCondition (a : ℕ → ℝ) : Prop :=
  Summable (fun j : ℕ ↦ a j * (j : ℝ) * Real.log j)

/-- Definitional unfolding of `HasXLogXCondition`. -/
theorem hasXLogXCondition_def (a : ℕ → ℝ) :
    HasXLogXCondition a = Summable (fun j : ℕ ↦ a j * (j : ℝ) * Real.log j) := rfl

@[simp, grind =]
theorem hasXLogXCondition_iff (a : ℕ → ℝ) :
    HasXLogXCondition a ↔ Summable (fun j : ℕ ↦ a j * (j : ℝ) * Real.log j) := Iff.rfl

/-- Asymptotic inverse property (2.3) for a critical norming function $\mathcal{N}(t) > 0$:
$(\nu t)^{1/\nu} / \mathcal{N}(t) \to +\infty$ and
$\mathcal{N}(t) \cdot L^{1/\nu}((\nu t)^{1/\nu} / \mathcal{N}(t)) \to 1$ as $t \to +\infty$. -/
@[expose] def IsCriticalNormingSeq (L : ℝ → ℝ) (ν : ℝ) (N : ℝ → ℝ) : Prop :=
  (∀ᶠ t in atTop, 0 < N t) ∧
    Tendsto (fun t : ℝ ↦ (ν * t) ^ (1 / ν) / N t) atTop atTop ∧
    Tendsto (fun t : ℝ ↦ N t * (L ((ν * t) ^ (1 / ν) / N t)) ^ (1 / ν)) atTop (𝓝 1)

/-- Definitional unfolding of `IsCriticalNormingSeq`. -/
theorem isCriticalNormingSeq_def (L : ℝ → ℝ) (ν : ℝ) (N : ℝ → ℝ) :
    IsCriticalNormingSeq L ν N =
      ((∀ᶠ t in atTop, 0 < N t) ∧
        Tendsto (fun t : ℝ ↦ (ν * t) ^ (1 / ν) / N t) atTop atTop ∧
        Tendsto (fun t : ℝ ↦ N t * (L ((ν * t) ^ (1 / ν) / N t)) ^ (1 / ν)) atTop (𝓝 1)) := rfl

@[simp, grind =]
theorem isCriticalNormingSeq_iff (L : ℝ → ℝ) (ν : ℝ) (N : ℝ → ℝ) :
    IsCriticalNormingSeq L ν N ↔
      (∀ᶠ t in atTop, 0 < N t) ∧
        Tendsto (fun t : ℝ ↦ (ν * t) ^ (1 / ν) / N t) atTop atTop ∧
        Tendsto (fun t : ℝ ↦ N t * (L ((ν * t) ^ (1 / ν) / N t)) ^ (1 / ν)) atTop (𝓝 1) := Iff.rfl

/-- Generating-function extinction remainder $R(t; s) = q - F(t; s)$. -/
noncomputable def mbpRemainder (a : ℕ → ℝ) (t s : ℝ) : ℝ :=
  mbpExtinctionProb a - mbpPGF a t s

/-- Definitional unfolding of `mbpRemainder`. -/
theorem mbpRemainder_def (a : ℕ → ℝ) (t s : ℝ) :
    mbpRemainder a t s = mbpExtinctionProb a - mbpPGF a t s := by rfl

/-- Single-ancestor survival probability $q(t) = R(t; 0) = q - F(t; 0)$ (equal to
$\mathbb{P}_1\{Z(t) > 0\}$ when $q = 1$). -/
noncomputable def mbpSurvivalProb (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  mbpRemainder a t 0

/-- Definitional unfolding of `mbpSurvivalProb`. -/
theorem mbpSurvivalProb_def (a : ℕ → ℝ) (t : ℝ) :
    mbpSurvivalProb a t = mbpExtinctionProb a - mbpPGF a t 0 := by rfl

/-- Canonical critical norming function $\mathcal{N}(t) = (\nu t)^{1/\nu} q(t)$ satisfying
property (2.3). -/
noncomputable def mbpCriticalNorming (a : ℕ → ℝ) (ν t : ℝ) : ℝ :=
  (ν * t) ^ (1 / ν) * mbpSurvivalProb a t

/-- Definitional unfolding of `mbpCriticalNorming`. -/
theorem mbpCriticalNorming_def (a : ℕ → ℝ) (ν t : ℝ) :
    mbpCriticalNorming a ν t = (ν * t) ^ (1 / ν) * mbpSurvivalProb a t := by rfl

/-- Time-dependent non-critical prefactor $\mathcal{A}(t; s)$ in Eq. (2.1):
$\mathcal{A}(t; s) = (q - s) \exp(\int_s^{F(t; s)} [\frac{1}{u - q} - \frac{f'(q)}{f(u)}]\,du)$. -/
noncomputable def mbpAsymptoticFactorTime (a : ℕ → ℝ) (t s : ℝ) : ℝ :=
  (mbpExtinctionProb a - s) * Real.exp (∫ u in s..(mbpPGF a t s),
    (1 / (u - mbpExtinctionProb a) -
      mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u))

/-- Definitional unfolding of `mbpAsymptoticFactorTime`. -/
theorem mbpAsymptoticFactorTime_def (a : ℕ → ℝ) (t s : ℝ) :
    mbpAsymptoticFactorTime a t s =
      (mbpExtinctionProb a - s) * Real.exp (∫ u in s..(mbpPGF a t s),
        (1 / (u - mbpExtinctionProb a) -
          mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u)) := by rfl

/-- Limiting non-critical factor $\mathcal{A}(s)$ in Eq. (2.10):
$\mathcal{A}(s) = (q - s) \exp(\int_s^q [\frac{1}{u - q} - \frac{f'(q)}{f(u)}]\,du)$. -/
noncomputable def mbpAsymptoticFactor (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  (mbpExtinctionProb a - s) * Real.exp (∫ u in s..(mbpExtinctionProb a),
    (1 / (u - mbpExtinctionProb a) -
      mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u))

/-- Definitional unfolding of `mbpAsymptoticFactor`. -/
theorem mbpAsymptoticFactor_def (a : ℕ → ℝ) (s : ℝ) :
    mbpAsymptoticFactor a s =
      (mbpExtinctionProb a - s) * Real.exp (∫ u in s..(mbpExtinctionProb a),
        (1 / (u - mbpExtinctionProb a) -
          mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a u)) := by rfl

/-- Auxiliary integral transform $\mathcal{M}(s) = \int_0^s \frac{dx}{f(x)}$ (Eqs. (2.4), (2.6)). -/
noncomputable def mbpIntegralTransform (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..s, 1 / mbpInfinitesimalPGF a x

/-- Definitional unfolding of `mbpIntegralTransform`. -/
theorem mbpIntegralTransform_def (a : ℕ → ℝ) (s : ℝ) :
    mbpIntegralTransform a s = ∫ x in (0 : ℝ)..s, 1 / mbpInfinitesimalPGF a x := by rfl

@[simp]
theorem mbpIntegralTransform_zero (a : ℕ → ℝ) : mbpIntegralTransform a 0 = 0 := by
  simp [mbpIntegralTransform_def]

/-- Reciprocal slowly varying function $L_\mu(x) = 1 / L(x)$ appearing in Theorems 8, 11, and 17
(Eq. (3.8)), satisfying $L(x) L_\mu(x) \to 1$ as $x \to +\infty$. -/
noncomputable def mbpInvSlowlyVarying (L : ℝ → ℝ) (x : ℝ) : ℝ :=
  (L x)⁻¹

/-- Definitional unfolding of `mbpInvSlowlyVarying`. -/
theorem mbpInvSlowlyVarying_def (L : ℝ → ℝ) (x : ℝ) : mbpInvSlowlyVarying L x = (L x)⁻¹ := by rfl

end CoreDefs

/-! ### 2. Strict positivity of transition probabilities and flow invariance -/

section FlowAndIntegrals

/-- Branching lower bound for $P_{m, j}(h)$ from $P_{10}(h), P_{11}(h), P_{1, k_0}(h)$:
for $m \ge 1$ and $0 \le r \le m$, $P_{m, r}(h) \ge P_{11}(h)^r P_{10}(h)^{m - r}$, and for
$k_0 \ge 2$, $P_{m, m + k_0 - 1}(h) \ge P_{1, k_0}(h) P_{11}(h)^{m - 1}$. -/
private lemma mbpTransitionProb_branching_lower {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    (h : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (∀ r ≤ m, mbpTransitionProb a 1 1 h ^ r * mbpTransitionProb a 1 0 h ^ (m - r) ≤
      mbpTransitionProb a m r h) ∧
    (∀ k₀ ≥ 2, mbpTransitionProb a 1 k₀ h * mbpTransitionProb a 1 1 h ^ (m - 1) ≤
      mbpTransitionProb a m (m + k₀ - 1) h) := by
  refine ⟨fun r hr ↦ ?_, fun k₀ hk₀ ↦ ?_⟩
  · conv_rhs => rw [mbpTransitionProb_eq_sum_antidiagonalTuple ha]
    let x₀ : Fin m → ℕ := fun idx ↦ if idx.1 < r then 1 else 0
    have hcard_lt : (Finset.univ.filter (fun idx : Fin m ↦ idx.1 < r)).card = r := by
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
      have heq : (Finset.univ.filter (fun idx : Fin m ↦ idx.1 < r)).map
          ⟨Fin.val, Fin.val_injective⟩ = Finset.range r := by
        ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_range]
        exact ⟨fun ⟨idx, hlt, heq⟩ ↦ heq ▸ hlt, fun hlt ↦ ⟨⟨k, hlt.trans_le hr⟩, hlt, rfl⟩⟩
      rw [heq, Finset.card_range]
    have hx₀_mem : x₀ ∈ Finset.Nat.antidiagonalTuple m r := by
      rw [Finset.Nat.mem_antidiagonalTuple]
      dsimp only [x₀]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hcard_lt]
    have hprod : ∏ idx : Fin m, mbpTransitionProb a 1 (x₀ idx) h =
        mbpTransitionProb a 1 1 h ^ r * mbpTransitionProb a 1 0 h ^ (m - r) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun idx : Fin m ↦ idx.1 < r)]
      have h1 : ∏ idx ∈ Finset.univ.filter (fun idx : Fin m ↦ idx.1 < r),
          mbpTransitionProb a 1 (x₀ idx) h = mbpTransitionProb a 1 1 h ^ r := by
        have hcongr : ∏ idx ∈ Finset.univ.filter (fun idx : Fin m ↦ idx.1 < r),
            mbpTransitionProb a 1 (x₀ idx) h =
            ∏ _idx ∈ Finset.univ.filter (fun idx : Fin m ↦ idx.1 < r),
              mbpTransitionProb a 1 1 h :=
          Finset.prod_congr rfl fun idx hidx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx; simp [x₀, hidx]
        rw [hcongr, Finset.prod_const, hcard_lt]
      have h2 : ∏ idx ∈ Finset.univ.filter (fun idx : Fin m ↦ ¬ idx.1 < r),
          mbpTransitionProb a 1 (x₀ idx) h = mbpTransitionProb a 1 0 h ^ (m - r) := by
        have hcongr : ∏ idx ∈ Finset.univ.filter (fun idx : Fin m ↦ ¬ idx.1 < r),
            mbpTransitionProb a 1 (x₀ idx) h =
            ∏ _idx ∈ Finset.univ.filter (fun idx : Fin m ↦ ¬ idx.1 < r),
              mbpTransitionProb a 1 0 h :=
          Finset.prod_congr rfl fun idx hidx ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx; simp [x₀, hidx]
        have htot : (Finset.univ.filter (fun idx : Fin m ↦ idx.1 < r)).card +
            (Finset.univ.filter (fun idx : Fin m ↦ ¬ idx.1 < r)).card = m := by
          simpa [Finset.card_univ, Fintype.card_fin] using
            (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
              (p := fun idx : Fin m ↦ idx.1 < r))
        rw [hcongr, Finset.prod_const,
          show (Finset.univ.filter fun idx : Fin m ↦ ¬ idx.1 < r).card = m - r by omega]
      rw [h1, h2]
    have hsingle := Finset.single_le_sum
      (f := fun x : Fin m → ℕ ↦ ∏ idx : Fin m, mbpTransitionProb a 1 (x idx) h)
      (fun x _ ↦ Finset.prod_nonneg fun _ _ ↦ mbpTransitionProb_nonneg a 1 _ h) hx₀_mem
    exact hprod.symm.le.trans hsingle
  · conv_rhs => rw [mbpTransitionProb_eq_sum_antidiagonalTuple ha]
    let i₀ : Fin m := ⟨0, by omega⟩
    let x₁ : Fin m → ℕ := fun idx ↦ if idx = i₀ then k₀ else 1
    have hx₁_mem : x₁ ∈ Finset.Nat.antidiagonalTuple m (m + k₀ - 1) := by
      rw [Finset.Nat.mem_antidiagonalTuple,
        ← Finset.add_sum_erase Finset.univ x₁ (Finset.mem_univ i₀)]
      have herase : ∑ idx ∈ Finset.univ.erase i₀, x₁ idx = ∑ _idx ∈ Finset.univ.erase i₀, 1 :=
        Finset.sum_congr rfl fun idx hidx ↦ by
          simp only [Finset.mem_erase] at hidx; simp [x₁, hidx.1]
      rw [herase, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      simp only [x₁, ↓reduceIte]; omega
    have hprod : ∏ idx : Fin m, mbpTransitionProb a 1 (x₁ idx) h =
        mbpTransitionProb a 1 k₀ h * mbpTransitionProb a 1 1 h ^ (m - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have herase : ∏ idx ∈ Finset.univ.erase i₀, mbpTransitionProb a 1 (x₁ idx) h =
          ∏ _idx ∈ Finset.univ.erase i₀, mbpTransitionProb a 1 1 h :=
        Finset.prod_congr rfl fun idx hidx ↦ by
          simp only [Finset.mem_erase] at hidx; simp [x₁, hidx.1]
      rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
      simp [x₁]
    have hsingle := Finset.single_le_sum
      (f := fun x : Fin m → ℕ ↦ ∏ idx : Fin m, mbpTransitionProb a 1 (x idx) h)
      (fun x _ ↦ Finset.prod_nonneg fun _ _ ↦ mbpTransitionProb_nonneg a 1 _ h) hx₁_mem
    exact hprod.symm.le.trans hsingle

/-- Single-step Duhamel positivity via `mbpTransitionProb_one_eq_duhamel`: $P_{10}(h) > 0$,
$P_{11}(h) > 0$, and there exists $k_0 \ge 2$ with $P_{1, k_0}(h) > 0$ for every $h > 0$ under
`HasFiniteBranchingMean a`. -/
private lemma exists_mbpTransitionProb_one_pos_step {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {h : ℝ} (hh : 0 < h) :
    0 < mbpTransitionProb a 1 0 h ∧ 0 < mbpTransitionProb a 1 1 h ∧
      ∃ k₀ ≥ 2, 0 < mbpTransitionProb a 1 k₀ h := by
  have har := ha.isMarkovBranchingRates
  have hp_le_one : ∀ k j u, 0 ≤ u → mbpTransitionProb a k j u ≤ 1 := fun k j u hu ↦ by
    have : IsProbabilityMeasure (mbpTransitionMeasure a k u) :=
      isProbabilityMeasure_mbpTransitionMeasure ha k hu
    rw [mbpTransitionProb_def]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have h11 : ∀ u ≥ 0, Real.exp (a 1 * u) ≤ mbpTransitionProb a 1 1 u := fun u hu ↦ by
    rw [mbpTransitionProb_one_ancestor har]
    have h0 := mbpDuhamelSeq_le_mbpSingleProb har 0 u 1
    rw [mbpDuhamelSeq_zero, max_eq_left hu] at h0; simp only [↓reduceIte] at h0; exact h0
  have h11_pos : 0 < mbpTransitionProb a 1 1 h := (Real.exp_pos _).trans_le (h11 h hh.le)
  have hdom : ∀ j : ℕ, IntervalIntegrable (fun u : ℝ ↦ Real.exp (a 1 * (h - u)) *
      ((if j = 0 then a 0 else 0) +
        ∑' k : ℕ, if k < 2 then 0 else a k * mbpTransitionProb a k j u)) volume 0 h := fun j ↦ by
    have hmeas_p : ∀ k : ℕ, Measurable (fun u : ℝ ↦ mbpTransitionProb a k j u) := fun k ↦ by
      have heq_p : (fun u : ℝ ↦ mbpTransitionProb a k j u) =
          fun u : ℝ ↦ ∑ x ∈ Finset.Nat.antidiagonalTuple k j,
            ∏ r : Fin k, mbpSingleProb a u (x r) := by
        ext u
        rw [mbpTransitionProb_eq_sum_antidiagonalTuple har]
        simp_rw [mbpTransitionProb_one_ancestor har]
      rw [heq_p]
      refine Finset.measurable_sum _ fun x _ ↦ Finset.measurable_prod _ fun r _ ↦ ?_
      simp_rw [mbpSingleProb_def]
      exact Measurable.iSup fun n ↦ (continuous_mbpDuhamelSeq har n _).measurable
    have hmeas_g : Measurable (fun u : ℝ ↦ (if j = 0 then a 0 else 0) +
        ∑' k : ℕ, if k < 2 then 0 else a k * mbpTransitionProb a k j u) :=
      measurable_const.add (measurable_of_tendsto_metrizable
        (f := fun N u ↦ ∑ k ∈ Finset.range N, if k < 2 then 0 else a k * mbpTransitionProb a k j u)
        (fun N ↦ Finset.measurable_sum _ fun k _ ↦ by
          by_cases hk : k < 2
          · simp [hk]
          · simp only [hk, ↓reduceIte]; exact measurable_const.mul (hmeas_p k))
        (tendsto_pi_nhds.mpr fun u ↦ by
          refine (Summable.of_norm_bounded har.summable_abs fun k ↦ ?_).hasSum.tendsto_sum_nat
          split_ifs
          · simp
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mbpTransitionProb_nonneg a k j u)]
            by_cases hu : 0 ≤ u
            · exact mul_le_of_le_one_right (abs_nonneg _) (hp_le_one k j u hu)
            · have : IsProbabilityMeasure (mbpTransitionMeasure a k u) := by
                rw [mbpTransitionMeasure_def, mbpSingleMeasure_of_nonpos a (not_le.mp hu).le]
                infer_instance
              have hle1 : mbpTransitionProb a k j u ≤ 1 := by
                rw [mbpTransitionProb_def]
                exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
              exact mul_le_of_le_one_right (abs_nonneg _) hle1))
    refine IntervalIntegrable.mono_fun'
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun _ : ℝ ↦ -a 1) 0 h)
      ((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (a 1 * (h - u))).mul
        hmeas_g).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hh.le] at hu
    have htail_le : ∑' k : ℕ, (if k < 2 then 0 else a k * mbpTransitionProb a k j u) ≤
        ∑' k : ℕ, if k < 2 then 0 else a k := by
      have hs_rhs : Summable (fun k : ℕ ↦ if k < 2 then 0 else a k) :=
        Summable.of_norm_bounded har.summable_abs fun k ↦ by
          split_ifs <;> simp [Real.norm_eq_abs]
      refine (Summable.of_nonneg_of_le (fun k ↦ by
          split_ifs with hk
          · exact le_rfl
          · exact mul_nonneg (har.nonneg_of_ne_one (by omega)) (mbpTransitionProb_nonneg a k j u))
        (fun k ↦ ?_) hs_rhs).tsum_le_tsum (fun k ↦ ?_) hs_rhs
      · split_ifs with hk
        · exact le_rfl
        · exact mul_le_of_le_one_right (har.nonneg_of_ne_one (by omega)) (hp_le_one k j u hu.1.le)
      · split_ifs with hk
        · exact le_rfl
        · exact mul_le_of_le_one_right (har.nonneg_of_ne_one (by omega)) (hp_le_one k j u hu.1.le)
    have hsum0_eq : (if j = 0 then a 0 else 0) + (∑' k : ℕ, if k < 2 then 0 else a k) ≤ -a 1 := by
      have h0 : HasSum (fun k : ℕ ↦ if k = 0 then a 0 else 0) (a 0) := by
        simpa using
          hasSum_single (f := fun k : ℕ ↦ if k = 0 then a 0 else 0) 0 fun k hk ↦ by simp [hk]
      have hs2 : Summable (fun k : ℕ ↦ if k < 2 then 0 else a k) :=
        Summable.of_norm_bounded har.summable_abs fun k ↦ by
          split_ifs <;> simp [Real.norm_eq_abs]
      have hcomb := h0.add hs2.hasSum
      have heq : (fun k : ℕ ↦ (if k = 0 then a 0 else 0) + (if k < 2 then 0 else a k)) =
          fun k : ℕ ↦ if k = 1 then 0 else a k := by ext k; rcases k with _ | _ | k <;> simp
      rw [heq] at hcomb
      have htot := hcomb.tsum_eq; rw [har.tsum_ite_ne_one] at htot
      split_ifs <;> linarith [har.a_zero_pos]
    have hnn : 0 ≤ (if j = 0 then a 0 else 0) +
        ∑' k : ℕ, if k < 2 then 0 else a k * mbpTransitionProb a k j u :=
      add_nonneg (by split_ifs <;> linarith [har.a_zero_pos]) (tsum_nonneg fun k ↦ by
        split_ifs with hk
        · exact le_rfl
        · exact mul_nonneg (har.nonneg_of_ne_one (by omega)) (mbpTransitionProb_nonneg a k j u))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    exact (mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg har.a_one_lt_zero.le (sub_nonneg.mpr hu.2)))).trans
      ((add_le_add_right htail_le _).trans hsum0_eq)
  have h10_pos : 0 < mbpTransitionProb a 1 0 h := by
    rw [mbpTransitionProb_one_eq_duhamel har hh.le 0]
    simp only [Nat.zero_ne_one, ↓reduceIte, zero_add]
    have hge : ∫ u in (0 : ℝ)..h, Real.exp (a 1 * (h - u)) * a 0 ≤
        ∫ u in (0 : ℝ)..h, Real.exp (a 1 * (h - u)) *
          (a 0 + ∑' k : ℕ, if k < 2 then 0 else a k * mbpTransitionProb a k 0 u) :=
      intervalIntegral.integral_mono_on hh.le (Continuous.intervalIntegrable (by fun_prop) 0 h)
        (hdom 0) fun u _ ↦ mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (tsum_nonneg fun k ↦ by
            split_ifs with hk
            · exact le_rfl
            · exact mul_nonneg (har.nonneg_of_ne_one (by omega))
                (mbpTransitionProb_nonneg a k 0 u)))
          (Real.exp_pos _).le
    have hpos : 0 < ∫ u in (0 : ℝ)..h, Real.exp (a 1 * (h - u)) * a 0 := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun u ↦ by have := har.a_zero_pos; positivity)
        (Continuous.intervalIntegrable (by fun_prop) 0 h)]
      have hsub : Ioo (0 : ℝ) h ⊆ Function.support (fun u : ℝ ↦ Real.exp (a 1 * (h - u)) * a 0) ∩
          Ioc 0 h := fun u hu ↦
        ⟨Function.mem_support.mpr (by have := har.a_zero_pos; positivity), ⟨hu.1, hu.2.le⟩⟩
      exact ⟨hh, (measure_mono hsub).trans_lt'
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hh))⟩
    exact hpos.trans_le hge
  obtain ⟨k₀, hk₀2, hak₀⟩ := har.exists_ge_two_pos
  have hk₀_ne1 : k₀ ≠ 1 := by omega
  have hk₀_ne0 : k₀ ≠ 0 := by omega
  have hk₀_not_lt2 : ¬ k₀ < 2 := by omega
  refine ⟨h10_pos, h11_pos, k₀, hk₀2, ?_⟩
  rw [mbpTransitionProb_one_eq_duhamel har hh.le k₀]
  simp only [hk₀_ne1, hk₀_ne0, ↓reduceIte, zero_add]
  have hdom_k₀ : IntervalIntegrable (fun u : ℝ ↦ Real.exp (a 1 * (h - u)) *
      ∑' k : ℕ, if k < 2 then 0 else a k * mbpTransitionProb a k k₀ u) volume 0 h := by
    simpa [hk₀_ne0] using hdom k₀
  have hge : ∫ u in (0 : ℝ)..h, Real.exp (a 1 * (h - u)) * (a k₀ * (Real.exp (a 1 * u)) ^ k₀) ≤
      ∫ u in (0 : ℝ)..h, Real.exp (a 1 * (h - u)) *
        ∑' k : ℕ, if k < 2 then 0 else a k * mbpTransitionProb a k k₀ u := by
    refine intervalIntegral.integral_mono_on hh.le
      (Continuous.intervalIntegrable (by fun_prop) 0 h) hdom_k₀ fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hs_summ : Summable (fun k : ℕ ↦ if k < 2 then 0 else a k * mbpTransitionProb a k k₀ u) :=
      Summable.of_norm_bounded har.summable_abs fun k ↦ by
        split_ifs
        · simp
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mbpTransitionProb_nonneg a k k₀ u)]
          exact mul_le_of_le_one_right (abs_nonneg _) (hp_le_one k k₀ u hu.1)
    have hle_term := hs_summ.le_tsum k₀ fun k _ ↦ by
      split_ifs with hk
      · exact le_rfl
      · exact mul_nonneg (har.nonneg_of_ne_one (by omega)) (mbpTransitionProb_nonneg a k k₀ u)
    simp only [hk₀_not_lt2, ↓reduceIte] at hle_term
    have hp_k₀ : (Real.exp (a 1 * u)) ^ k₀ ≤ mbpTransitionProb a k₀ k₀ u := by
      have hbr := (mbpTransitionProb_branching_lower har u k₀ (by omega)).1 k₀ le_rfl
      simp only [Nat.sub_self, pow_zero, mul_one] at hbr
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (h11 u hu.1) k₀).trans hbr
    exact (mul_le_mul_of_nonneg_left hp_k₀ hak₀.le).trans hle_term
  have hpos : 0 < ∫ u in (0 : ℝ)..h,
      Real.exp (a 1 * (h - u)) * (a k₀ * (Real.exp (a 1 * u)) ^ k₀) := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun u ↦ by positivity)
      (Continuous.intervalIntegrable (by fun_prop) 0 h)]
    have hsub : Ioo (0 : ℝ) h ⊆ Function.support (fun u : ℝ ↦
        Real.exp (a 1 * (h - u)) * (a k₀ * (Real.exp (a 1 * u)) ^ k₀)) ∩ Ioc 0 h := fun u hu ↦
      ⟨Function.mem_support.mpr (by positivity), ⟨hu.1, hu.2.le⟩⟩
    exact ⟨hh, (measure_mono hsub).trans_lt'
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hh))⟩
  exact hpos.trans_le hge

/-- Strict positivity $P_{ij}(t) > 0$ for all $i \ge 1$, $j \in \mathbb{N}$, and $t > 0$ under
`HasFiniteBranchingMean a`. -/
theorem mbpTransitionProb_pos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i)
    (j : ℕ) {t : ℝ} (ht : 0 < t) : 0 < mbpTransitionProb a i j t := by
  have har := ha.isMarkovBranchingRates
  have hp_le_one : ∀ k m u, 0 ≤ u → mbpTransitionProb a k m u ≤ 1 := fun k m u hu ↦ by
    have : IsProbabilityMeasure (mbpTransitionMeasure a k u) :=
      isProbabilityMeasure_mbpTransitionMeasure ha k hu
    rw [mbpTransitionProb_def]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hsumm_row : ∀ k u, 0 ≤ u → Summable (fun m : ℕ ↦ mbpTransitionProb a k m u) :=
    fun k u hu ↦ by
    have : IsProbabilityMeasure (mbpTransitionMeasure a k u) :=
      isProbabilityMeasure_mbpTransitionMeasure ha k hu
    have hpgf := (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a k u)
      (t := 1) (by norm_num)).summable
    simpa [mbpTransitionProb_def] using hpgf
  let N : ℕ := j + 1
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos ht (by positivity)
  obtain ⟨h10, h11, k₀, hk₀, h1k₀⟩ := exists_mbpTransitionProb_one_pos_step ha hh
  let m : ℕ → ℕ := fun r ↦ i + r * (k₀ - 1)
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r ↦ by dsimp [m]; omega
  have hstep_pos : ∀ r : ℕ, 0 < mbpTransitionProb a (m r) (m (r + 1)) h := fun r ↦ by
    have heq : m (r + 1) = m r + k₀ - 1 := by
      dsimp [m]
      have h1 : 1 ≤ k₀ - 1 := by omega
      have hmul : (r + 1) * (k₀ - 1) = r * (k₀ - 1) + (k₀ - 1) := Nat.succ_mul r (k₀ - 1)
      omega
    rw [heq]
    exact (mul_pos h1k₀ (pow_pos h11 (m r - 1))).trans_le
      ((mbpTransitionProb_branching_lower har h (m r) (hm_ge1 r)).2 k₀ hk₀)
  have hchain : ∀ r : ℕ, 0 < mbpTransitionProb a i (m r) ((r : ℝ) * h) := by
    intro r; induction r with
    | zero =>
      simp only [m, zero_mul, add_zero, Nat.cast_zero, mbpTransitionProb_zero_time, ↓reduceIte,
        zero_lt_one]
    | succ r ih =>
      have hck := mbpTransitionProb_eq_tsum_mul ha i (m (r + 1))
        (u := (r : ℝ) * h) (t := ((r + 1 : ℕ) : ℝ) * h) (by positivity)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast r.le_succ) hh.le)
      have hsub : ((r + 1 : ℕ) : ℝ) * h - (r : ℝ) * h = h := by push_cast; ring
      rw [hsub] at hck
      have hsumm : Summable (fun k : ℕ ↦
          mbpTransitionProb a i k ((r : ℝ) * h) * mbpTransitionProb a k (m (r + 1)) h) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mbpTransitionProb_nonneg a i k _)
          (mbpTransitionProb_nonneg a k (m (r + 1)) h))
          (fun k ↦ mul_le_of_le_one_right (mbpTransitionProb_nonneg a i k _)
            (hp_le_one k (m (r + 1)) h hh.le))
          (hsumm_row i ((r : ℝ) * h) (by positivity))
      rw [hck]
      exact (mul_pos ih (hstep_pos r)).trans_le (hsumm.le_tsum (m r) fun k _ ↦
        mul_nonneg (mbpTransitionProb_nonneg a i k _) (mbpTransitionProb_nonneg a k (m (r + 1)) h))
  have hj_le : j ≤ m N := by
    dsimp [m, N]
    have h1 : 1 ≤ k₀ - 1 := by omega
    nlinarith
  have hlast_pos : 0 < mbpTransitionProb a (m N) j h :=
    (mul_pos (pow_pos h11 j) (pow_pos h10 (m N - j))).trans_le
      ((mbpTransitionProb_branching_lower har h (m N) (hm_ge1 N)).1 j hj_le)
  have hfinal := mbpTransitionProb_eq_tsum_mul ha i j
    (u := (N : ℝ) * h) (t := ((N + 1 : ℕ) : ℝ) * h) (by positivity)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast N.le_succ) hh.le)
  have ht_eq : ((N + 1 : ℕ) : ℝ) * h = t := by
    dsimp [h]; exact mul_div_cancel₀ t (by positivity)
  have hsub_eq : ((N + 1 : ℕ) : ℝ) * h - (N : ℝ) * h = h := by push_cast; ring
  rw [hsub_eq, ht_eq] at hfinal
  have hsumm : Summable (fun k : ℕ ↦
      mbpTransitionProb a i k ((N : ℝ) * h) * mbpTransitionProb a k j h) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mbpTransitionProb_nonneg a i k _)
      (mbpTransitionProb_nonneg a k j h))
      (fun k ↦ mul_le_of_le_one_right (mbpTransitionProb_nonneg a i k _) (hp_le_one k j h hh.le))
      (hsumm_row i ((N : ℝ) * h) (by positivity))
  rw [hfinal]
  exact (mul_pos (hchain N) hlast_pos).trans_le (hsumm.le_tsum (m N) fun k _ ↦
    mul_nonneg (mbpTransitionProb_nonneg a i k _) (mbpTransitionProb_nonneg a k j h))

/-- Under `HasFiniteBranchingMean a`, $F(t; s) < 1$ for every $t \ge 0$ and $s \in [0, 1)$. -/
theorem mbpPGF_lt_one_of_lt_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) : mbpPGF a t s < 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rwa [mbpPGF_zero_time]
  · have : IsFiniteMeasure (mbpSingleMeasure a t) :=
      isFiniteMeasure_mbpSingleMeasure ha.isMarkovBranchingRates t
    have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1.le⟩
    have hsum1 := (TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) habs).summable
    have hsum2 :=
      (TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) (t := 1) (by norm_num)).summable
    rw [mbpPGF_eq_tsum ha.isMarkovBranchingRates t habs]
    have h1 := mbpPGF_one ha ht
    rw [mbpPGF_eq_tsum ha.isMarkovBranchingRates t (by norm_num)] at h1
    simp_rw [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor] at hsum1 hsum2 h1 ⊢
    rw [← h1]
    refine hsum1.tsum_lt_tsum (i := 1) (fun j ↦ ?_) ?_ hsum2
    · exact mul_le_mul_of_nonneg_left ((pow_le_one₀ hs0 hs1.le).trans_eq (one_pow j).symm)
        measureReal_nonneg
    · simp only [pow_one, mul_one]
      have hp11 : 0 < mbpTransitionProb a 1 1 t := mbpTransitionProb_pos ha le_rfl 1 hpos
      rw [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor] at hp11
      exact mul_lt_of_lt_one_right hp11 hs1

/-- Under `IsMarkovBranchingRates a`, $f(s) \ne 0$ for every $s \in [0, 1) \setminus \{q\}$. -/
theorem mbpInfinitesimalPGF_ne_zero_of_ne_extinctionProb {a : ℕ → ℝ}
    (ha : IsMarkovBranchingRates a) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hsq : s ≠ mbpExtinctionProb a) : mbpInfinitesimalPGF a s ≠ 0 := by
  intro hf0
  rcases (mbpInfinitesimalPGF_eq_zero_iff_of_mem_Icc ha ⟨hs0, hs1.le⟩).mp hf0 with rfl | rfl
  · exact hsq rfl
  · exact lt_irrefl 1 hs1

/-- Order-preserving flow invariance of $t \mapsto F(t; s)$ relative to $q$:
if $0 \le s < q$ and $t \ge 0$, then $0 \le F(t; s) < q$. -/
theorem mbpPGF_lt_extinctionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hsq : s < mbpExtinctionProb a) :
    mbpPGF a t s < mbpExtinctionProb a := by
  have har := ha.isMarkovBranchingRates
  have hs1 : s < 1 := hsq.trans_le (mbpExtinctionProb_le_one har)
  obtain ⟨L, hL_pos, hL⟩ := exists_lipschitz_mbpInfinitesimalPGF_Icc ha
  let φ : ℝ → ℝ := fun u ↦ (mbpExtinctionProb a - mbpPGF a u s) * Real.exp (L * u)
  have hφ_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt φ
      ((-mbpInfinitesimalPGF a (mbpPGF a u s) + L * (mbpExtinctionProb a - mbpPGF a u s)) *
        Real.exp (L * u)) (Ici (0 : ℝ)) u := fun u hu ↦ by
    have hd1 : HasDerivWithinAt (fun v ↦ mbpExtinctionProb a - mbpPGF a v s)
        (-mbpInfinitesimalPGF a (mbpPGF a u s)) (Ici (0 : ℝ)) u :=
      ((hasDerivWithinAt_const u (Ici 0) (mbpExtinctionProb a)).sub
        (hasDerivWithinAt_mbpPGF_Ici har hu ⟨by linarith, hs1.le⟩)).congr_deriv (by ring)
    have hd2 : HasDerivWithinAt (fun v ↦ Real.exp (L * v)) (L * Real.exp (L * u)) (Ici (0 : ℝ)) u :=
      ((((hasDerivAt_id' u).const_mul L).exp).congr_deriv (by ring)).hasDerivWithinAt
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hφ_nonneg : ∀ u ∈ Ici (0 : ℝ),
      0 ≤ (-mbpInfinitesimalPGF a (mbpPGF a u s) + L * (mbpExtinctionProb a - mbpPGF a u s)) *
        Real.exp (L * u) := fun u hu ↦ by
    have hle_q : mbpPGF a u s ≤ mbpExtinctionProb a := by
      have hm := monotoneOn_mbpPGF har u ⟨hs0, hs1.le⟩
        ⟨(mbpExtinctionProb_pos har).le, mbpExtinctionProb_le_one har⟩ hsq.le
      rwa [mbpPGF_mbpExtinctionProb ha hu] at hm
    have hlip := hL (mbpPGF a u s)
      ⟨by linarith [mbpPGF_nonneg har u ⟨hs0, hs1.le⟩], mbpPGF_le_one har u ⟨hs0, hs1.le⟩⟩
      (mbpExtinctionProb a) ⟨by linarith [mbpExtinctionProb_pos har], mbpExtinctionProb_le_one har⟩
    rw [mbpInfinitesimalPGF_mbpExtinctionProb har, sub_zero,
      abs_of_nonpos (sub_nonpos.mpr hle_q), neg_sub] at hlip
    have hf_le : mbpInfinitesimalPGF a (mbpPGF a u s) ≤ L * (mbpExtinctionProb a - mbpPGF a u s) :=
      (le_abs_self _).trans hlip
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun u hu ↦ (hφ_deriv u hu).continuousWithinAt)
    (fun u hu ↦ (hφ_deriv u (interior_subset hu)).mono interior_subset)
    (fun u hu ↦ hφ_nonneg u (interior_subset hu))
  have h0_le := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [φ, mbpPGF_zero_time, mul_zero, Real.exp_zero, mul_one] at h0_le
  have hpos : 0 < (mbpExtinctionProb a - mbpPGF a t s) * Real.exp (L * t) :=
    (sub_pos.mpr hsq).trans_le h0_le
  exact sub_pos.mp ((mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hpos)

/-- Dual flow invariance: if $q < s < 1$ and $t \ge 0$, then $q < F(t; s) < 1$. -/
theorem extinctionProb_lt_mbpPGF {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hqs : mbpExtinctionProb a < s) (hs1 : s < 1) :
    mbpExtinctionProb a < mbpPGF a t s := by
  have har := ha.isMarkovBranchingRates
  have hs0 : 0 ≤ s := (mbpExtinctionProb_pos har).le.trans hqs.le
  obtain ⟨L, hL_pos, hL⟩ := exists_lipschitz_mbpInfinitesimalPGF_Icc ha
  let φ : ℝ → ℝ := fun u ↦ (mbpPGF a u s - mbpExtinctionProb a) * Real.exp (L * u)
  have hφ_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt φ
      ((mbpInfinitesimalPGF a (mbpPGF a u s) + L * (mbpPGF a u s - mbpExtinctionProb a)) *
        Real.exp (L * u)) (Ici (0 : ℝ)) u := fun u hu ↦ by
    have hd1 : HasDerivWithinAt (fun v ↦ mbpPGF a v s - mbpExtinctionProb a)
        (mbpInfinitesimalPGF a (mbpPGF a u s)) (Ici (0 : ℝ)) u :=
      ((hasDerivWithinAt_mbpPGF_Ici har hu ⟨by linarith, hs1.le⟩).sub
        (hasDerivWithinAt_const u (Ici 0) (mbpExtinctionProb a))).congr_deriv (by ring)
    have hd2 : HasDerivWithinAt (fun v ↦ Real.exp (L * v)) (L * Real.exp (L * u)) (Ici (0 : ℝ)) u :=
      ((((hasDerivAt_id' u).const_mul L).exp).congr_deriv (by ring)).hasDerivWithinAt
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hφ_nonneg : ∀ u ∈ Ici (0 : ℝ),
      0 ≤ (mbpInfinitesimalPGF a (mbpPGF a u s) + L * (mbpPGF a u s - mbpExtinctionProb a)) *
        Real.exp (L * u) := fun u hu ↦ by
    have hq_le : mbpExtinctionProb a ≤ mbpPGF a u s := by
      have hm := monotoneOn_mbpPGF har u
        ⟨(mbpExtinctionProb_pos har).le, mbpExtinctionProb_le_one har⟩ ⟨hs0, hs1.le⟩ hqs.le
      rwa [mbpPGF_mbpExtinctionProb ha hu] at hm
    have hlip := hL (mbpPGF a u s)
      ⟨by linarith [mbpPGF_nonneg har u ⟨hs0, hs1.le⟩], mbpPGF_le_one har u ⟨hs0, hs1.le⟩⟩
      (mbpExtinctionProb a) ⟨by linarith [mbpExtinctionProb_pos har], mbpExtinctionProb_le_one har⟩
    rw [mbpInfinitesimalPGF_mbpExtinctionProb har, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hq_le)] at hlip
    have hf_ge : -(L * (mbpPGF a u s - mbpExtinctionProb a)) ≤
        mbpInfinitesimalPGF a (mbpPGF a u s) := neg_le_of_abs_le hlip
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun u hu ↦ (hφ_deriv u hu).continuousWithinAt)
    (fun u hu ↦ (hφ_deriv u (interior_subset hu)).mono interior_subset)
    (fun u hu ↦ hφ_nonneg u (interior_subset hu))
  have h0_le := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [φ, mbpPGF_zero_time, mul_zero, Real.exp_zero, mul_one] at h0_le
  have hpos : 0 < (mbpPGF a t s - mbpExtinctionProb a) * Real.exp (L * t) :=
    (sub_pos.mpr hqs).trans_le h0_le
  exact sub_pos.mp ((mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hpos)

/-- Trajectory invariance on $[0, 1) \setminus \{q\}$: for $s \in [0, 1) \setminus \{q\}$ and
$t \ge 0$, $F(t; s) \in [0, 1) \setminus \{q\}$. -/
theorem mbpPGF_mem_Ico_and_ne_extinctionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsq : s ≠ mbpExtinctionProb a) :
    mbpPGF a t s ∈ Ico (0 : ℝ) 1 ∧ mbpPGF a t s ≠ mbpExtinctionProb a := by
  refine ⟨⟨mbpPGF_nonneg ha.isMarkovBranchingRates t ⟨hs0, hs1.le⟩,
    mbpPGF_lt_one_of_lt_one ha ht hs0 hs1⟩, ?_⟩
  rcases lt_or_gt_of_ne hsq with hlt | hgt
  · exact (mbpPGF_lt_extinctionProb ha ht hs0 hlt).ne
  · exact (extinctionProb_lt_mbpPGF ha ht hgt hs1).ne'

private lemma isOpen_mbpNonzeroOpen {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    IsOpen (Ioo (-1 : ℝ) 1 ∩ {x : ℝ | mbpInfinitesimalPGF a x ≠ 0}) := by
  have hcont_Ioo : ContinuousOn (mbpInfinitesimalPGF a) (Ioo (-1 : ℝ) 1) :=
    (continuousOn_mbpInfinitesimalPGF ha).mono Ioo_subset_Icc_self
  have heq : Ioo (-1 : ℝ) 1 ∩ {x : ℝ | mbpInfinitesimalPGF a x ≠ 0} =
      Ioo (-1 : ℝ) 1 ∩ mbpInfinitesimalPGF a ⁻¹' {0}ᶜ := by
    ext x; simp only [mem_inter_iff, mem_Ioo, Set.mem_ofPred_eq, mem_preimage, mem_compl_iff,
      mem_singleton_iff]
  rw [heq]
  exact hcont_Ioo.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton

/-- Separation-of-variables integral identity (2.5): for $t \ge 0$ and
$s \in [0, 1) \setminus \{q\}$, $\int_s^{F(t; s)} \frac{dx}{f(x)} = t$. -/
theorem integral_inv_mbpInfinitesimalPGF_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsq : s ≠ mbpExtinctionProb a) :
    ∫ x in s..(mbpPGF a t s), 1 / mbpInfinitesimalPGF a x = t := by
  have har := ha.isMarkovBranchingRates
  let U : Set ℝ := Ioo (-1 : ℝ) 1 ∩ {x : ℝ | mbpInfinitesimalPGF a x ≠ 0}
  have hU_open : IsOpen U := isOpen_mbpNonzeroOpen har
  have hIco_sub : Ico (0 : ℝ) 1 \ {mbpExtinctionProb a} ⊆ U := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], hx.1.2⟩,
      mbpInfinitesimalPGF_ne_zero_of_ne_extinctionProb har hx.1.1 hx.1.2 hx.2⟩
  have hcont_U : ContinuousOn (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) U :=
    continuousOn_const.div ((continuousOn_mbpInfinitesimalPGF har).mono
      (fun x hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩)) (fun _ hx ↦ hx.2)
  have huIcc_sub : ∀ τ ≥ 0, uIcc s (mbpPGF a τ s) ⊆ U := by
    intro τ hτ x hx
    refine hIco_sub ?_
    rcases lt_or_gt_of_ne hsq with hlt | hgt
    · have hF_lt := mbpPGF_lt_extinctionProb ha hτ hs0 hlt
      have hF_nn := mbpPGF_nonneg har τ ⟨hs0, hs1.le⟩
      have hx_mem : x ∈ Icc (min s (mbpPGF a τ s)) (max s (mbpPGF a τ s)) := hx
      have hx0 : 0 ≤ x := (le_min hs0 hF_nn).trans hx_mem.1
      have hxq : x < mbpExtinctionProb a := hx_mem.2.trans_lt (max_lt hlt hF_lt)
      exact ⟨⟨hx0, hxq.trans_le (mbpExtinctionProb_le_one har)⟩, hxq.ne⟩
    · have hF_gt := extinctionProb_lt_mbpPGF ha hτ hgt hs1
      have hF_lt1 := mbpPGF_lt_one_of_lt_one ha hτ hs0 hs1
      have hx_mem : x ∈ Icc (min s (mbpPGF a τ s)) (max s (mbpPGF a τ s)) := hx
      have hxq : mbpExtinctionProb a < x := (lt_min hgt hF_gt).trans_le hx_mem.1
      have hx1 : x < 1 := hx_mem.2.trans_lt (max_lt hs1 hF_lt1)
      exact ⟨⟨(mbpExtinctionProb_pos har).le.trans hxq.le, hx1⟩, hxq.ne'⟩
  let φ : ℝ → ℝ := fun τ ↦ ∫ x in s..(mbpPGF a τ s), 1 / mbpInfinitesimalPGF a x
  have hφ_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt φ 1 (Ici (0 : ℝ)) τ := fun τ hτ ↦ by
    obtain ⟨hF_mem, hF_neq⟩ := mbpPGF_mem_Ico_and_ne_extinctionProb ha hτ hs0 hs1 hsq
    have hF_U : mbpPGF a τ s ∈ U := hIco_sub ⟨hF_mem, hF_neq⟩
    have hcont_at : ContinuousAt (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) (mbpPGF a τ s) :=
      hcont_U.continuousAt (hU_open.mem_nhds hF_U)
    have hprim : HasDerivAt (fun y : ℝ ↦ ∫ x in s..y, 1 / mbpInfinitesimalPGF a x)
        (1 / mbpInfinitesimalPGF a (mbpPGF a τ s)) (mbpPGF a τ s) :=
      intervalIntegral.integral_hasDerivAt_right
        ((hcont_U.mono (huIcc_sub τ hτ)).intervalIntegrable)
        (hcont_U.stronglyMeasurableAtFilter hU_open _ hF_U) hcont_at
    have hcomp := hprim.comp_hasDerivWithinAt τ
      (hasDerivWithinAt_mbpPGF_Ici har hτ ⟨by linarith, hs1.le⟩)
    rw [one_div_mul_cancel hF_U.2] at hcomp
    exact hcomp
  have hdiff_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ φ u - u) 0 (Ici (0 : ℝ)) τ :=
    fun τ hτ ↦ ((hφ_deriv τ hτ).sub (hasDerivWithinAt_id τ (Ici 0))).congr_deriv (by ring)
  have hmono1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun τ hτ ↦ (hdiff_deriv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hdiff_deriv τ (interior_subset hτ)).mono interior_subset)
    (fun _ _ ↦ le_rfl)
  have hanti1 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun τ hτ ↦ (hdiff_deriv τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hdiff_deriv τ (interior_subset hτ)).mono interior_subset)
    (fun _ _ ↦ le_rfl)
  have hle1 := hmono1 (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  have hge1 := hanti1 (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [φ, mbpPGF_zero_time, intervalIntegral.integral_same, sub_zero] at hle1 hge1
  linarith

/-- Spatial differentiability of $F(t; s)$ on $[0, 1) \setminus \{q\}$: for $t \ge 0$ and
$s \in [0, 1) \setminus \{q\}$, $\frac{\partial F}{\partial s}(t; s) = \frac{f(F(t; s))}{f(s)}$. -/
theorem hasDerivAt_mbpPGF_right {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsq : s ≠ mbpExtinctionProb a) :
    HasDerivAt (fun u : ℝ ↦ mbpPGF a t u)
      (mbpInfinitesimalPGF a (mbpPGF a t s) / mbpInfinitesimalPGF a s) s := by
  have har := ha.isMarkovBranchingRates
  let U : Set ℝ := Ioo (-1 : ℝ) 1 ∩ {x : ℝ | mbpInfinitesimalPGF a x ≠ 0}
  have hU_open : IsOpen U := isOpen_mbpNonzeroOpen har
  have hIco_sub : Ico (0 : ℝ) 1 \ {mbpExtinctionProb a} ⊆ U := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], hx.1.2⟩,
      mbpInfinitesimalPGF_ne_zero_of_ne_extinctionProb har hx.1.1 hx.1.2 hx.2⟩
  have hcont_U : ContinuousOn (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) U :=
    continuousOn_const.div ((continuousOn_mbpInfinitesimalPGF har).mono
      (fun x hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩)) (fun _ hx ↦ hx.2)
  have hs_U : s ∈ U := hIco_sub ⟨⟨hs0, hs1⟩, hsq⟩
  obtain ⟨hF_mem, hF_neq⟩ := mbpPGF_mem_Ico_and_ne_extinctionProb ha ht hs0 hs1 hsq
  have hF_U : mbpPGF a t s ∈ U := hIco_sub ⟨hF_mem, hF_neq⟩
  have huIcc_s : uIcc s s ⊆ U := by rw [uIcc_self]; exact singleton_subset_iff.mpr hs_U
  have hcont_at_s : ContinuousAt (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) s :=
    hcont_U.continuousAt (hU_open.mem_nhds hs_U)
  have h_inv_s : HasDerivAt (fun u : ℝ ↦ ∫ x in s..u, 1 / mbpInfinitesimalPGF a x)
      (1 / mbpInfinitesimalPGF a s) s :=
    intervalIntegral.integral_hasDerivAt_right ((hcont_U.mono huIcc_s).intervalIntegrable)
      (hcont_U.stronglyMeasurableAtFilter hU_open _ hs_U) hcont_at_s
  have hd_pgf : HasDerivAt (fun u : ℝ ↦ mbpPGF a t u)
      (deriv (fun u : ℝ ↦ mbpPGF a t u) s) s := by
    have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure har t
    have hana : AnalyticAt ℝ (fun u : ℝ ↦ mbpPGF a t u) s := by
      simpa [mbpPGF_def] using TauCeti.Probability.analyticOnNhd_pgf (mbpSingleMeasure a t) s
        ⟨by linarith, hs1⟩
    exact hana.differentiableAt.hasDerivAt
  set L : ℝ := deriv (fun u : ℝ ↦ mbpPGF a t u) s
  have hsub_F : uIcc s (mbpPGF a t s) ⊆ U := by
    intro x hx
    refine hIco_sub ?_
    rcases lt_or_gt_of_ne hsq with hlt | hgt
    · have hF_lt := mbpPGF_lt_extinctionProb ha ht hs0 hlt
      have hF_nn := mbpPGF_nonneg har t ⟨hs0, hs1.le⟩
      have hx_mem : x ∈ Icc (min s (mbpPGF a t s)) (max s (mbpPGF a t s)) := hx
      exact ⟨⟨(le_min hs0 hF_nn).trans hx_mem.1,
        (hx_mem.2.trans_lt (max_lt hlt hF_lt)).trans_le (mbpExtinctionProb_le_one har)⟩,
        (hx_mem.2.trans_lt (max_lt hlt hF_lt)).ne⟩
    · have hF_gt := extinctionProb_lt_mbpPGF ha ht hgt hs1
      have hF_lt1 := mbpPGF_lt_one_of_lt_one ha ht hs0 hs1
      have hx_mem : x ∈ Icc (min s (mbpPGF a t s)) (max s (mbpPGF a t s)) := hx
      exact ⟨⟨(mbpExtinctionProb_pos har).le.trans ((lt_min hgt hF_gt).trans_le hx_mem.1).le,
        hx_mem.2.trans_lt (max_lt hs1 hF_lt1)⟩,
        ((lt_min hgt hF_gt).trans_le hx_mem.1).ne'⟩
  have hcont_at_F : ContinuousAt (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) (mbpPGF a t s) :=
    hcont_U.continuousAt (hU_open.mem_nhds hF_U)
  have h_int_F : HasDerivAt (fun y : ℝ ↦ ∫ x in s..y, 1 / mbpInfinitesimalPGF a x)
      (1 / mbpInfinitesimalPGF a (mbpPGF a t s)) (mbpPGF a t s) :=
    intervalIntegral.integral_hasDerivAt_right ((hcont_U.mono hsub_F).intervalIntegrable)
      (hcont_U.stronglyMeasurableAtFilter hU_open _ hF_U) hcont_at_F
  have hcomp_chain := (h_int_F.comp s hd_pgf).sub h_inv_s
  have hev_const : (fun u : ℝ ↦ (∫ x in s..(mbpPGF a t u), 1 / mbpInfinitesimalPGF a x) -
      (∫ x in s..u, 1 / mbpInfinitesimalPGF a x)) =ᶠ[𝓝[>] s] fun _ ↦ t := by
    rcases lt_or_gt_of_ne hsq with hlt | hgt
    · filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
      have hu0 : 0 ≤ u := hs0.trans hu.1.le
      have hu1 : u < 1 := hu.2.trans_le (mbpExtinctionProb_le_one har)
      have h1 := integral_inv_mbpInfinitesimalPGF_eq ha ht hu0 hu1 hu.2.ne
      have h_su : uIcc s u ⊆ U := by
        rw [uIcc_of_le hu.1.le]; intro x hx
        exact hIco_sub
          ⟨⟨hs0.trans hx.1, (hx.2.trans_lt hu.2).trans_le (mbpExtinctionProb_le_one har)⟩,
            (hx.2.trans_lt hu.2).ne⟩
      have h_uF : uIcc u (mbpPGF a t u) ⊆ U := by
        intro x hx
        have hFu_lt := mbpPGF_lt_extinctionProb ha ht hu0 hu.2
        have hFu_nn := mbpPGF_nonneg har t ⟨hu0, hu1.le⟩
        have hx_mem : x ∈ Icc (min u (mbpPGF a t u)) (max u (mbpPGF a t u)) := hx
        exact hIco_sub ⟨⟨(le_min hu0 hFu_nn).trans hx_mem.1,
          (hx_mem.2.trans_lt (max_lt hu.2 hFu_lt)).trans_le (mbpExtinctionProb_le_one har)⟩,
          (hx_mem.2.trans_lt (max_lt hu.2 hFu_lt)).ne⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont_U.mono h_su).intervalIntegrable) ((hcont_U.mono h_uF).intervalIntegrable)
      linarith
    · filter_upwards [Ioo_mem_nhdsGT hs1] with u hu
      have hu0 : 0 ≤ u := hs0.trans hu.1.le
      have huq : mbpExtinctionProb a < u := hgt.trans hu.1
      have h1 := integral_inv_mbpInfinitesimalPGF_eq ha ht hu0 hu.2 huq.ne'
      have h_su : uIcc s u ⊆ U := by
        rw [uIcc_of_le hu.1.le]; intro x hx
        exact hIco_sub ⟨⟨hs0.trans hx.1, hx.2.trans_lt hu.2⟩,
          ((hgt.trans_le hx.1)).ne'⟩
      have h_uF : uIcc u (mbpPGF a t u) ⊆ U := by
        intro x hx
        have hFu_gt := extinctionProb_lt_mbpPGF ha ht huq hu.2
        have hFu_lt1 := mbpPGF_lt_one_of_lt_one ha ht hu0 hu.2
        have hx_mem : x ∈ Icc (min u (mbpPGF a t u)) (max u (mbpPGF a t u)) := hx
        exact hIco_sub
          ⟨⟨(mbpExtinctionProb_pos har).le.trans ((lt_min huq hFu_gt).trans_le hx_mem.1).le,
            hx_mem.2.trans_lt (max_lt hu.2 hFu_lt1)⟩,
            ((lt_min huq hFu_gt).trans_le hx_mem.1).ne'⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont_U.mono h_su).intervalIntegrable) ((hcont_U.mono h_uF).intervalIntegrable)
      linarith
  have hev_const' : ((fun y ↦ ∫ x in s..y, 1 / mbpInfinitesimalPGF a x) ∘ mbpPGF a t -
      fun u ↦ ∫ x in s..u, 1 / mbpInfinitesimalPGF a x) =ᶠ[𝓝[>] s] fun _ ↦ t := hev_const
  have hd_within :=
    (hcomp_chain.hasDerivWithinAt (s := Ioi s)).congr_of_eventuallyEq hev_const'.symm
    (by
      dsimp only [Function.comp_apply, Pi.sub_apply]
      rw [intervalIntegral.integral_same, sub_zero]
      exact (integral_inv_mbpInfinitesimalPGF_eq ha ht hs0 hs1 hsq).symm)
  have hzero := (uniqueDiffWithinAt_Ioi s).eq_deriv _ (hasDerivWithinAt_const s (Ioi s) t) hd_within
  have hf_s : mbpInfinitesimalPGF a s ≠ 0 :=
    mbpInfinitesimalPGF_ne_zero_of_ne_extinctionProb har hs0 hs1 hsq
  have hf_F : mbpInfinitesimalPGF a (mbpPGF a t s) ≠ 0 := hF_U.2
  have hL_eq : L = mbpInfinitesimalPGF a (mbpPGF a t s) / mbpInfinitesimalPGF a s := by
    have h1 : 1 / mbpInfinitesimalPGF a (mbpPGF a t s) * L = 1 / mbpInfinitesimalPGF a s :=
      sub_eq_zero.mp hzero.symm
    field_simp [hf_F, hf_s] at h1 ⊢
    linarith
  rwa [← hL_eq]

end FlowAndIntegrals

end Papers.arxiv_2201_01941

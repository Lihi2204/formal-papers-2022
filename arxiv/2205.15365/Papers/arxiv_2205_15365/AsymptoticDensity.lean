module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Cdf
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Preliminaries: Asymptotic Density and Averages

Formalization of Section 2 (lines 131–205) of Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), under standard
Lean axioms.

## Main declarations

- `cesaroAvg`, `hasMeanVal`, `meanVal`, `dispersion`: Cesàro averages, mean value, and
  dispersion.
- `upperAsymptoticDensity`, `lowerAsymptoticDensity`, `asymptoticDensitySystem`,
  `asymptoticDensity`: asymptotic density and the system $\mathcal{D}$.
- `IsQAlgebra`, `IsDensityOn`: abstract q-algebras and densities.
- `upperAsymptoticDensity_univ`, `upperAsymptoticDensity_eq_zero_of_finite`,
  `upperAsymptoticDensity_union_le`: normalization and subadditivity.
- `mem_asymptoticDensitySystem_iff_tendsto`, `mem_asymptoticDensitySystem_iff_add_le_one`,
  `isQAlgebra_asymptoticDensitySystem`, `isDensityOn_asymptoticDensitySystem`: Point 1 and
  `\ref{sub1}`.

## Source correspondence

- `main.tex` (Section 2, lines 131–205):
  - Eq. (1): `upperAsymptoticDensity_univ`, `upperAsymptoticDensity_eq_zero_of_finite`.
  - Eq. (`\ref{sub}`): `upperAsymptoticDensity_union_le`.
  - q-algebra and density definitions: `IsQAlgebra`, `IsDensityOn`.
  - Point 1: `mem_asymptoticDensitySystem_iff_tendsto`, `isQAlgebra_asymptoticDensitySystem`,
    `isDensityOn_asymptoticDensitySystem`.
  - Point `\ref{sub1}`: `mem_asymptoticDensitySystem_iff_add_le_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_15365

/-! ### Averages and Cesàro Means -/

/-- The $N$-th Cesàro average $E_N(v) = \frac{1}{N} \sum_{n=1}^N v(n)$ of a sequence
`v : ℕ+ → ℝ`. -/
def cesaroAvg (v : ℕ+ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, v ⟨k + 1, Nat.succ_pos k⟩

/-- Definitional unfolding of `cesaroAvg`. -/
lemma cesaroAvg_def (v : ℕ+ → ℝ) (N : ℕ) :
    cesaroAvg v N = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, v ⟨k + 1, Nat.succ_pos k⟩ :=
  rfl

/-- A sequence `v : ℕ+ → ℝ` has mean value `m` if its Cesàro averages converge to `m`. -/
def hasMeanVal (v : ℕ+ → ℝ) (m : ℝ) : Prop :=
  Tendsto (cesaroAvg v) atTop (𝓝 m)

/-- Definitional unfolding of `hasMeanVal`. -/
lemma hasMeanVal_def (v : ℕ+ → ℝ) (m : ℝ) :
    hasMeanVal v m ↔ Tendsto (cesaroAvg v) atTop (𝓝 m) :=
  Iff.rfl

/-- The mean value $E(v) = \lim_{N \to \infty} E_N(v)$ of a sequence `v : ℕ+ → ℝ`. -/
def meanVal (v : ℕ+ → ℝ) : ℝ :=
  limUnder atTop (cesaroAvg v)

/-- If `hasMeanVal v m`, then `meanVal v = m`. -/
lemma hasMeanVal.meanVal_eq {v : ℕ+ → ℝ} {m : ℝ} (h : hasMeanVal v m) :
    meanVal v = m :=
  h.limUnder_eq

/-- The dispersion $D^2(v) = E((v - E(v))^2)$ of a sequence `v : ℕ+ → ℝ`. -/
def dispersion (v : ℕ+ → ℝ) : ℝ :=
  meanVal (fun n ↦ (v n - meanVal v) ^ 2)

/-- If `v n ≥ 0` for all `n`, then `cesaroAvg v N ≥ 0`. -/
lemma cesaroAvg_nonneg {v : ℕ+ → ℝ} (hv : ∀ n, 0 ≤ v n) (N : ℕ) :
    0 ≤ cesaroAvg v N :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ hv _)

/-- If `v n ≤ c` for all `n` and `0 ≤ c`, then `cesaroAvg v N ≤ c`. -/
lemma cesaroAvg_le_const {v : ℕ+ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hv : ∀ n, v n ≤ c) (N : ℕ) :
    cesaroAvg v N ≤ c := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [cesaroAvg_def, hc]
  · rw [cesaroAvg_def]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, v ⟨k + 1, Nat.succ_pos k⟩
        ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, c := by
          gcongr with k _; exact hv _
      _ = c := by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']

/-- Monotonicity of `cesaroAvg` in the sequence. -/
lemma cesaroAvg_mono {u v : ℕ+ → ℝ} (huv : ∀ n, u n ≤ v n) (N : ℕ) :
    cesaroAvg u N ≤ cesaroAvg v N := by
  rw [cesaroAvg_def, cesaroAvg_def]; gcongr with k _; exact huv _

/-- Additivity of `cesaroAvg`. -/
lemma cesaroAvg_add (u v : ℕ+ → ℝ) (N : ℕ) :
    cesaroAvg (fun n ↦ u n + v n) N = cesaroAvg u N + cesaroAvg v N := by
  simp only [cesaroAvg_def, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `cesaroAvg`. -/
lemma cesaroAvg_sub (u v : ℕ+ → ℝ) (N : ℕ) :
    cesaroAvg (fun n ↦ u n - v n) N = cesaroAvg u N - cesaroAvg v N := by
  simp only [cesaroAvg_def, Finset.sum_sub_distrib, mul_sub]

/-- Scaling of `cesaroAvg`. -/
lemma cesaroAvg_smul (c : ℝ) (v : ℕ+ → ℝ) (N : ℕ) :
    cesaroAvg (fun n ↦ c * v n) N = c * cesaroAvg v N := by
  simp only [cesaroAvg_def, ← Finset.mul_sum]; ring

/-- The Cesàro average of a constant sequence for `N ≥ 1`. -/
lemma cesaroAvg_const {c : ℝ} {N : ℕ} (hN : 0 < N) :
    cesaroAvg (fun _ ↦ c) N = c := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [cesaroAvg_def, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne]

lemma tendsto_cesaroAvg_iff_succ (u : ℕ+ → ℝ) (l : ℝ) :
    Tendsto (cesaroAvg u) atTop (𝓝 l) ↔
      Tendsto (fun n ↦ cesaroAvg u (n + 1)) atTop (𝓝 l) :=
  (tendsto_add_atTop_iff_nat 1).symm

private lemma cesaroAvg_indicator_nonneg (S : Set ℕ+) (N : ℕ) :
    0 ≤ cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N :=
  cesaroAvg_nonneg (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n) N

private lemma cesaroAvg_indicator_le_one (S : Set ℕ+) (N : ℕ) :
    cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N ≤ 1 :=
  cesaroAvg_le_const zero_le_one (fun n ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) n) N

private lemma cesaroAvg_indicator_compl {S : Set ℕ+} {N : ℕ} (hN : 0 < N) :
    cesaroAvg (Sᶜ.indicator (fun _ ↦ (1 : ℝ))) N =
      1 - cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N := by
  have hsum : ∀ n : ℕ+, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) n =
      (1 : ℝ) - S.indicator (fun _ ↦ (1 : ℝ)) n := by
    intro n; by_cases hn : n ∈ S <;> simp [hn]
  rw [cesaroAvg_def]
  have hsum_k : (∑ k ∈ Finset.range N, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ⟨k + 1, Nat.succ_pos k⟩) =
      ∑ k ∈ Finset.range N, (1 - S.indicator (fun _ ↦ (1 : ℝ)) ⟨k + 1, Nat.succ_pos k⟩) :=
    Finset.sum_congr rfl fun k _ ↦ hsum ⟨k + 1, Nat.succ_pos k⟩
  rw [hsum_k, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, mul_sub]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [inv_mul_cancel₀ hN_ne, cesaroAvg_def]

private lemma cesaroAvg_indicator_union_le (S₁ S₂ : Set ℕ+) (N : ℕ) :
    cesaroAvg ((S₁ ∪ S₂).indicator (fun _ ↦ (1 : ℝ))) N ≤
      cesaroAvg (S₁.indicator (fun _ ↦ (1 : ℝ))) N +
        cesaroAvg (S₂.indicator (fun _ ↦ (1 : ℝ))) N := by
  rw [← cesaroAvg_add]
  refine cesaroAvg_mono (fun n ↦ ?_) N
  by_cases h1 : n ∈ S₁ <;> by_cases h2 : n ∈ S₂ <;> simp [h1, h2]

private lemma cesaroAvg_indicator_union_of_disjoint {S₁ S₂ : Set ℕ+}
    (hdisj : Disjoint S₁ S₂) (N : ℕ) :
    cesaroAvg ((S₁ ∪ S₂).indicator (fun _ ↦ (1 : ℝ))) N =
      cesaroAvg (S₁.indicator (fun _ ↦ (1 : ℝ))) N +
        cesaroAvg (S₂.indicator (fun _ ↦ (1 : ℝ))) N := by
  rw [← cesaroAvg_add]; congr 1; ext n
  by_cases h1 : n ∈ S₁
  · have h2 : n ∉ S₂ := Set.disjoint_left.mp hdisj h1
    simp [h1, h2]
  · by_cases h2 : n ∈ S₂ <;> simp [h1, h2]

/-! ### Asymptotic Density, q-Algebras, and Densities -/

/-- The upper asymptotic density $\overline{d}(S) = \limsup_{N \to \infty} E_N(\chi_S)$
of a set `S : Set ℕ+`. -/
def upperAsymptoticDensity (S : Set ℕ+) : ℝ :=
  limsup (fun N ↦ cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N) atTop

/-- The lower asymptotic density $\underline{d}(S) = \liminf_{N \to \infty} E_N(\chi_S)$
of a set `S : Set ℕ+`. -/
def lowerAsymptoticDensity (S : Set ℕ+) : ℝ :=
  liminf (fun N ↦ cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N) atTop

/-- The system $\mathcal{D}$ of subsets of $\mathbb{N}^+$ having asymptotic density:
$A \in \mathcal{D} \iff \overline{d}(A) + \overline{d}(A^c) = 1$. -/
def asymptoticDensitySystem : Set (Set ℕ+) :=
  {A | upperAsymptoticDensity A + upperAsymptoticDensity Aᶜ = 1}

/-- The asymptotic density $d(A)$ of a set `A : Set ℕ+`, defined as `upperAsymptoticDensity A`
(agreeing with the Cesàro limit when `A ∈ asymptoticDensitySystem`). -/
def asymptoticDensity (A : Set ℕ+) : ℝ :=
  upperAsymptoticDensity A

/-- Definitional unfolding of `asymptoticDensity`. -/
lemma asymptoticDensity_def (A : Set ℕ+) :
    asymptoticDensity A = upperAsymptoticDensity A :=
  rfl

/-- A family `Y` of subsets of `α` is a *q-algebra* if it contains `Set.univ` and is closed under
complements and disjoint binary unions. -/
structure IsQAlgebra {α : Type*} (Y : Set (Set α)) : Prop where
  univ_mem : Set.univ ∈ Y
  compl_mem : ∀ ⦃S⦄, S ∈ Y → Sᶜ ∈ Y
  union_mem_of_disjoint : ∀ ⦃S₁ S₂⦄, S₁ ∈ Y → S₂ ∈ Y → Disjoint S₁ S₂ → S₁ ∪ S₂ ∈ Y

/-- Every q-algebra contains the empty set. -/
lemma IsQAlgebra.empty_mem {α : Type*} {Y : Set (Set α)} (hY : IsQAlgebra Y) : ∅ ∈ Y :=
  compl_univ ▸ hY.compl_mem hY.univ_mem

/-- Every q-algebra is closed under differences `B \ A` when `A ⊆ B`. -/
lemma IsQAlgebra.sdiff_mem_of_subset {α : Type*} {Y : Set (Set α)} (hY : IsQAlgebra Y)
    {A B : Set α} (hA : A ∈ Y) (hB : B ∈ Y) (hAB : A ⊆ B) : B \ A ∈ Y := by
  have hdisj : Disjoint Bᶜ A := Set.disjoint_left.mpr fun _ hxBc hxA ↦ hxBc (hAB hxA)
  have hcomp : B \ A = (Bᶜ ∪ A)ᶜ := by ext x; simp [and_comm]
  rw [hcomp]
  exact hY.compl_mem (hY.union_mem_of_disjoint (hY.compl_mem hB) hA hdisj)

/-- A finitely additive probability function `π` on a q-algebra `Y` is a *density* if
`Y` satisfies the Jordan-type inner/outer approximation condition. -/
structure IsDensityOn {α : Type*} (Y : Set (Set α)) (π : Set α → ℝ) : Prop where
  isQAlgebra : IsQAlgebra Y
  apply_univ : π Set.univ = 1
  apply_nonneg : ∀ ⦃S⦄, S ∈ Y → 0 ≤ π S
  apply_union_of_disjoint : ∀ ⦃S₁ S₂⦄, S₁ ∈ Y → S₂ ∈ Y → Disjoint S₁ S₂ →
    π (S₁ ∪ S₂) = π S₁ + π S₂
  mem_iff_approx : ∀ S : Set α, S ∈ Y ↔
    ∀ ε > 0, ∃ S₁ ∈ Y, ∃ S₂ ∈ Y, S₁ ⊆ S ∧ S ⊆ S₂ ∧ π S₂ - π S₁ < ε

private lemma indicator_bounded_atTop (S : Set ℕ+) :
    atTop.IsBoundedUnder (· ≤ ·) (fun N ↦ cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N) ∧
      atTop.IsBoundedUnder (· ≥ ·) (fun N ↦ cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N) :=
  ⟨⟨1, eventually_atTop.mpr ⟨0, fun N _ ↦ cesaroAvg_indicator_le_one S N⟩⟩,
    ⟨0, eventually_atTop.mpr ⟨0, fun N _ ↦ cesaroAvg_indicator_nonneg S N⟩⟩⟩

/-- Upper asymptotic density is nonnegative. -/
lemma upperAsymptoticDensity_nonneg (S : Set ℕ+) : 0 ≤ upperAsymptoticDensity S :=
  le_limsup_of_le (indicator_bounded_atTop S).1 fun _ hb ↦
    le_trans (cesaroAvg_indicator_nonneg S _) hb.exists.choose_spec

/-- Upper asymptotic density is at most `1`. -/
lemma upperAsymptoticDensity_le_one (S : Set ℕ+) : upperAsymptoticDensity S ≤ 1 :=
  limsup_le_of_le (indicator_bounded_atTop S).2.isCoboundedUnder_le
    (Eventually.of_forall (cesaroAvg_indicator_le_one S))

/-- Upper asymptotic density is monotone under set inclusion. -/
lemma upperAsymptoticDensity_mono {S₁ S₂ : Set ℕ+} (h : S₁ ⊆ S₂) :
    upperAsymptoticDensity S₁ ≤ upperAsymptoticDensity S₂ := by
  refine limsup_le_limsup (Eventually.of_forall fun N ↦ cesaroAvg_mono (fun n ↦ ?_) N)
    (indicator_bounded_atTop S₁).2.isCoboundedUnder_le (indicator_bounded_atTop S₂).1
  by_cases hn : n ∈ S₁
  · simp [hn, h hn]
  · simp [hn, Set.indicator_nonneg]

/-- Eq. (1): $\overline{d}(\mathbb{N}^+) = 1$. -/
theorem upperAsymptoticDensity_univ : upperAsymptoticDensity (Set.univ : Set ℕ+) = 1 := by
  have hev : (fun N ↦ cesaroAvg ((Set.univ : Set ℕ+).indicator (fun _ ↦ (1 : ℝ))) N) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    simpa [Set.indicator_univ] using cesaroAvg_const (c := (1 : ℝ)) hN
  rw [upperAsymptoticDensity, limsup_congr hev, limsup_const]

/-- Upper asymptotic density of the empty set is `0`. -/
lemma upperAsymptoticDensity_empty : upperAsymptoticDensity (∅ : Set ℕ+) = 0 := by
  have heq : (fun N ↦ cesaroAvg ((∅ : Set ℕ+).indicator (fun _ ↦ (1 : ℝ))) N) = fun _ ↦ 0 := by
    ext N; simp [cesaroAvg_def]
  rw [upperAsymptoticDensity, heq, limsup_const]

/-- Eq. (1): Every finite subset of $\mathbb{N}^+$ has upper asymptotic density `0`. -/
theorem upperAsymptoticDensity_eq_zero_of_finite {S : Set ℕ+} (hS : S.Finite) :
    upperAsymptoticDensity S = 0 := by
  have htend : Tendsto (fun N ↦ cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N) atTop (𝓝 0) := by
    let F : Finset ℕ+ := hS.toFinset
    let g : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
    have hupper : ∀ N : ℕ, 0 < N →
        cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N ≤ (F.card : ℝ) / (N : ℝ) := by
      intro N _
      rw [cesaroAvg_def, div_eq_inv_mul]
      gcongr
      calc ∑ k ∈ Finset.range N, S.indicator (fun _ ↦ (1 : ℝ)) (g k)
          ≤ ∑ k ∈ Finset.range N, if g k ∈ F then (1 : ℝ) else 0 := by
            gcongr with k _
            by_cases hk : g k ∈ S
            · have hkF : g k ∈ F := hS.mem_toFinset.mpr hk
              simp [hk, hkF]
            · have hkF : g k ∉ F := by simpa [F] using hk
              simp [hk, hkF]
        _ = ((Finset.range N).filter (fun k ↦ g k ∈ F)).card := by
            rw [Finset.sum_boole]
        _ ≤ F.card := by
            norm_cast
            refine Finset.card_le_card_of_injOn g (fun k hk ↦ ?_) (fun a _ b _ hab ↦ ?_)
            · exact (Finset.mem_filter.mp hk).2
            · simpa [g] using congrArg PNat.val hab
    have hdiv : Tendsto (fun N : ℕ ↦ (F.card : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Eventually.of_forall (cesaroAvg_indicator_nonneg S))
      (eventually_atTop.mpr ⟨1, hupper⟩)
  exact htend.limsup_eq

/-- Subadditivity of upper asymptotic density (`\ref{sub}`):
$\overline{d}(S_1 \cup S_2) \le \overline{d}(S_1) + \overline{d}(S_2)$. -/
theorem upperAsymptoticDensity_union_le (S₁ S₂ : Set ℕ+) :
    upperAsymptoticDensity (S₁ ∪ S₂) ≤
      upperAsymptoticDensity S₁ + upperAsymptoticDensity S₂ := by
  have hb₁ := indicator_bounded_atTop S₁
  have hb₂ := indicator_bounded_atTop S₂
  calc upperAsymptoticDensity (S₁ ∪ S₂)
      ≤ limsup (fun N ↦ cesaroAvg (S₁.indicator (fun _ ↦ (1 : ℝ))) N +
          cesaroAvg (S₂.indicator (fun _ ↦ (1 : ℝ))) N) atTop := by
        refine limsup_le_limsup (Eventually.of_forall (cesaroAvg_indicator_union_le S₁ S₂))
          (indicator_bounded_atTop (S₁ ∪ S₂)).2.isCoboundedUnder_le ?_
        refine ⟨(2 : ℝ), eventually_map.mpr (Eventually.of_forall fun N : ℕ ↦ ?_)⟩
        dsimp only
        linarith [cesaroAvg_indicator_le_one S₁ N, cesaroAvg_indicator_le_one S₂ N]
    _ ≤ upperAsymptoticDensity S₁ + upperAsymptoticDensity S₂ :=
        limsup_add_le hb₁.2 hb₁.1 hb₂.2.isCoboundedUnder_le hb₂.1

/-- Relation between lower asymptotic density and the upper asymptotic density of the
complement: $\underline{d}(S) = 1 - \overline{d}(S^c)$. -/
lemma lowerAsymptoticDensity_eq_one_sub_upperAsymptoticDensity_compl (S : Set ℕ+) :
    lowerAsymptoticDensity S = 1 - upperAsymptoticDensity Sᶜ := by
  have hev : (fun N ↦ cesaroAvg (S.indicator (fun _ ↦ (1 : ℝ))) N) =ᶠ[atTop]
      fun N ↦ 1 - cesaroAvg (Sᶜ.indicator (fun _ ↦ (1 : ℝ))) N := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    linarith [cesaroAvg_indicator_compl (S := S) hN]
  rw [lowerAsymptoticDensity, liminf_congr hev, upperAsymptoticDensity]
  have hb := indicator_bounded_atTop Sᶜ
  have hmap := Antitone.map_limsSup_of_continuousAt
    (F := atTop.map (fun N ↦ cesaroAvg (Sᶜ.indicator (fun _ ↦ (1 : ℝ))) N))
    (f := fun x : ℝ ↦ 1 - x) (fun _ _ h ↦ sub_le_sub_left h 1)
    (continuous_sub_left 1).continuousAt hb.1 hb.2.isCoboundedUnder_le
  simpa [limsup, liminf, Filter.map_map, Function.comp_def] using hmap.symm

/-- Lower asymptotic density is at most upper asymptotic density. -/
lemma lowerAsymptoticDensity_le_upperAsymptoticDensity (S : Set ℕ+) :
    lowerAsymptoticDensity S ≤ upperAsymptoticDensity S :=
  liminf_le_limsup (indicator_bounded_atTop S).1 (indicator_bounded_atTop S).2

/-- A set `A` has asymptotic density iff its Cesàro indicator averages converge (Point 1). -/
theorem mem_asymptoticDensitySystem_iff_tendsto (A : Set ℕ+) :
    A ∈ asymptoticDensitySystem ↔
      ∃ d : ℝ, Tendsto (fun N ↦ cesaroAvg (A.indicator (fun _ ↦ (1 : ℝ))) N) atTop (𝓝 d) := by
  constructor
  · intro hA
    refine ⟨asymptoticDensity A, ?_⟩
    have hlow : lowerAsymptoticDensity A = upperAsymptoticDensity A := by
      have h1 : upperAsymptoticDensity A + upperAsymptoticDensity Aᶜ = 1 := hA
      rw [lowerAsymptoticDensity_eq_one_sub_upperAsymptoticDensity_compl]
      linarith
    have hb := indicator_bounded_atTop A
    exact tendsto_of_le_liminf_of_limsup_le (le_of_eq hlow.symm) le_rfl hb.1 hb.2
  · rintro ⟨d, hd⟩
    have hupper : upperAsymptoticDensity A = d := hd.limsup_eq
    have hlower : lowerAsymptoticDensity A = d := hd.liminf_eq
    change upperAsymptoticDensity A + upperAsymptoticDensity Aᶜ = 1
    rw [lowerAsymptoticDensity_eq_one_sub_upperAsymptoticDensity_compl] at hlower
    linarith

/-- If `A ∈ asymptoticDensitySystem`, then its Cesàro indicator averages converge to
`asymptoticDensity A`. -/
lemma tendsto_cesaroAvg_of_mem_asymptoticDensitySystem {A : Set ℕ+}
    (hA : A ∈ asymptoticDensitySystem) :
    Tendsto (fun N ↦ cesaroAvg (A.indicator (fun _ ↦ (1 : ℝ))) N)
      atTop (𝓝 (asymptoticDensity A)) := by
  obtain ⟨d, hd⟩ := (mem_asymptoticDensitySystem_iff_tendsto A).mp hA
  have hEq : asymptoticDensity A = d := hd.limsup_eq
  rwa [hEq]

/-- If the Cesàro indicator averages of `A` converge to `d`, then `A ∈ asymptoticDensitySystem`
and `asymptoticDensity A = d`. -/
lemma mem_asymptoticDensitySystem_and_eq_of_tendsto {A : Set ℕ+} {d : ℝ}
    (hd : Tendsto (fun N ↦ cesaroAvg (A.indicator (fun _ ↦ (1 : ℝ))) N) atTop (𝓝 d)) :
    A ∈ asymptoticDensitySystem ∧ asymptoticDensity A = d :=
  ⟨(mem_asymptoticDensitySystem_iff_tendsto A).mpr ⟨d, hd⟩, hd.limsup_eq⟩

/-- Point `\ref{sub1}`: $A \in \mathcal{D} \iff \overline{d}(A) + \overline{d}(A^c) \le 1$. -/
theorem mem_asymptoticDensitySystem_iff_add_le_one (A : Set ℕ+) :
    A ∈ asymptoticDensitySystem ↔
      upperAsymptoticDensity A + upperAsymptoticDensity Aᶜ ≤ 1 := by
  constructor
  · exact fun hA ↦ le_of_eq hA
  · intro hle
    have hge : 1 ≤ upperAsymptoticDensity A + upperAsymptoticDensity Aᶜ := by
      calc (1 : ℝ) = upperAsymptoticDensity Set.univ := upperAsymptoticDensity_univ.symm
        _ = upperAsymptoticDensity (A ∪ Aᶜ) := by rw [Set.union_compl_self]
        _ ≤ upperAsymptoticDensity A + upperAsymptoticDensity Aᶜ :=
          upperAsymptoticDensity_union_le A Aᶜ
    exact le_antisymm hle hge

/-- Point 1: $\mathcal{D}$ (`asymptoticDensitySystem`) is a q-algebra. -/
theorem isQAlgebra_asymptoticDensitySystem : IsQAlgebra asymptoticDensitySystem where
  univ_mem := by
    change upperAsymptoticDensity Set.univ + upperAsymptoticDensity (Set.univ : Set ℕ+)ᶜ = 1
    rw [compl_univ, upperAsymptoticDensity_univ, upperAsymptoticDensity_empty, add_zero]
  compl_mem := by
    intro S hS
    change upperAsymptoticDensity Sᶜ + upperAsymptoticDensity Sᶜᶜ = 1
    rw [compl_compl, add_comm]
    exact hS
  union_mem_of_disjoint := by
    intro S₁ S₂ h₁ h₂ hdisj
    have ht₁ := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem h₁
    have ht₂ := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem h₂
    have ht : Tendsto (fun N ↦ cesaroAvg ((S₁ ∪ S₂).indicator (fun _ ↦ (1 : ℝ))) N)
        atTop (𝓝 (asymptoticDensity S₁ + asymptoticDensity S₂)) := by
      simp_rw [cesaroAvg_indicator_union_of_disjoint hdisj]
      exact ht₁.add ht₂
    exact (mem_asymptoticDensitySystem_iff_tendsto (S₁ ∪ S₂)).mpr ⟨_, ht⟩

/-- Point 1: `asymptoticDensity` is a density on `asymptoticDensitySystem`. -/
theorem isDensityOn_asymptoticDensitySystem :
    IsDensityOn asymptoticDensitySystem asymptoticDensity where
  isQAlgebra := isQAlgebra_asymptoticDensitySystem
  apply_univ := upperAsymptoticDensity_univ
  apply_nonneg _ _ := upperAsymptoticDensity_nonneg _
  apply_union_of_disjoint := by
    intro S₁ S₂ h₁ h₂ hdisj
    have ht₁ := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem h₁
    have ht₂ := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem h₂
    have ht : Tendsto (fun N ↦ cesaroAvg ((S₁ ∪ S₂).indicator (fun _ ↦ (1 : ℝ))) N)
        atTop (𝓝 (asymptoticDensity S₁ + asymptoticDensity S₂)) := by
      simp_rw [cesaroAvg_indicator_union_of_disjoint hdisj]
      exact ht₁.add ht₂
    exact (mem_asymptoticDensitySystem_and_eq_of_tendsto ht).2
  mem_iff_approx := by
    intro S
    constructor
    · intro hS ε hε
      exact ⟨S, hS, S, hS, Subset.rfl, Subset.rfl, by simpa using hε⟩
    · intro happrox
      rw [mem_asymptoticDensitySystem_iff_add_le_one]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨S₁, hS₁, S₂, hS₂, hsub₁, hsub₂, hdiff⟩ := happrox ε hε
      have h1 : upperAsymptoticDensity S ≤ asymptoticDensity S₂ :=
        upperAsymptoticDensity_mono hsub₂
      have h2 : upperAsymptoticDensity Sᶜ ≤ upperAsymptoticDensity S₁ᶜ :=
        upperAsymptoticDensity_mono (Set.compl_subset_compl.mpr hsub₁)
      have hS₁c : upperAsymptoticDensity S₁ᶜ = 1 - asymptoticDensity S₁ := by
        have hsum : upperAsymptoticDensity S₁ + upperAsymptoticDensity S₁ᶜ = 1 := hS₁
        have hdef : asymptoticDensity S₁ = upperAsymptoticDensity S₁ := rfl
        linarith
      linarith

lemma mem_asymptoticDensitySystem_sdiff {A B : Set ℕ+}
    (hA : A ∈ asymptoticDensitySystem) (hB : B ∈ asymptoticDensitySystem) (hAB : A ⊆ B) :
    B \ A ∈ asymptoticDensitySystem ∧
      asymptoticDensity (B \ A) = asymptoticDensity B - asymptoticDensity A := by
  have hmem := isQAlgebra_asymptoticDensitySystem.sdiff_mem_of_subset hA hB hAB
  have hdisj : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ hx hxs ↦ hxs.2 hx
  have hunion : A ∪ (B \ A) = B := Set.union_sdiff_cancel hAB
  have hadd := isDensityOn_asymptoticDensitySystem.apply_union_of_disjoint hA hmem hdisj
  rw [hunion] at hadd
  exact ⟨hmem, by linarith⟩

end Papers.arxiv_2205_15365

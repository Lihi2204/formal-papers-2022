module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Repeated Averages on Graphs: Core Definitions and Probability Space

Core definitions and probabilistic infrastructure for the averaging process on finite undirected
graphs from Movassagh–Szegedy–Wang (`arXiv:2205.04535`).

## Main declarations

- `avgStep`, `avgWalk`: single edge averaging step and `t`-step state vector on infinite edge
  sequences `ω : ℕ → G.edgeFinset`.
- `edgeSeqMeasurableSpace`, `edgeMeasure`, `avgMeasure`, `avgExpect`, `avgProb`: canonical i.i.d.
  uniform product probability space on `ℕ → G.edgeFinset` via `MeasureTheory.Measure.infinitePi`,
  with exact finite-horizon sum, Markov first-step, tower last-step, time-splitting, and graph
  isomorphism invariance identities.
- `vecMean`, `l1Norm`, `l2NormSq`, `l2Norm`, `lpNorm`, `avgMatrix`, `gammaParam`, `mixingTime`,
  `mixingTimeL2`, `mixingTimeL1`, `mixingTimeL21`, `mixingTimeInit`, `IsDelocalized`,
  `L1MixingConjecture`, `L21MixingConjecture`.

## Source correspondence

- Section 1.1 (`def:tpq`, `def:gamma`), Section 1.3 (`conj:L1 mixing`, `conj:L12 mixing`),
  Section 3.3 (`def:delocalization`), Section 6.1 (`eq:M_laplac`) of `arXiv:2205.04535`.

## Formalization Notes

None in the definitions (integer discretization and proof notes are documented in
`README.md#formalization-notes`).
-/

namespace Papers.arxiv_2205_04535

open MeasureTheory
open scoped ENNReal BigOperators

public section

variable {V W : Type*}

/-! ### Single-step and multi-step averaging dynamics -/

/-- One step of the averaging process along an undirected edge `e = s(i, j)`: replaces both
endpoints' values by `(v i + v j) / 2` and leaves all other coordinates unchanged. -/
noncomputable def avgStep [DecidableEq V] (e : Sym2 V) (v : V → ℝ) : V → ℝ :=
  Sym2.lift ⟨fun i j k ↦ if k = i ∨ k = j then (v i + v j) / 2 else v k, by
    intro i j
    funext k
    by_cases h : k = i ∨ k = j
    · simp only [h, or_comm, ↓reduceIte, add_comm]
    · have h' : ¬ (k = j ∨ k = i) := fun hc ↦ h hc.symm
      simp only [h, h', ↓reduceIte]⟩ e

lemma avgStep_def [DecidableEq V] (e : Sym2 V) (v : V → ℝ) :
    avgStep e v = Sym2.lift ⟨fun i j k ↦ if k = i ∨ k = j then (v i + v j) / 2 else v k, by
      intro i j; funext k; by_cases h : k = i ∨ k = j
      · simp only [h, or_comm, ↓reduceIte, add_comm]
      · have h' : ¬ (k = j ∨ k = i) := fun hc ↦ h hc.symm
        simp only [h, h', ↓reduceIte]⟩ e := by rfl

@[simp]
lemma avgStep_mk [DecidableEq V] (i j : V) (v : V → ℝ) (k : V) :
    avgStep s(i, j) v k = if k = i ∨ k = j then (v i + v j) / 2 else v k := by rfl

lemma avgStep_mk_left [DecidableEq V] (i j : V) (v : V → ℝ) :
    avgStep s(i, j) v i = (v i + v j) / 2 := by
  simp

lemma avgStep_mk_right [DecidableEq V] (i j : V) (v : V → ℝ) :
    avgStep s(i, j) v j = (v i + v j) / 2 := by
  simp

lemma avgStep_mk_of_ne [DecidableEq V] {i j k : V} (hi : k ≠ i) (hj : k ≠ j) (v : V → ℝ) :
    avgStep s(i, j) v k = v k := by
  simp [hi, hj]

lemma avgStep_diag [DecidableEq V] (i : V) (v : V → ℝ) :
    avgStep s(i, i) v = v := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma avgStep_add [DecidableEq V] (e : Sym2 V) (u v : V → ℝ) :
    avgStep e (u + v) = avgStep e u + avgStep e v := by
  induction e using Sym2.ind with
  | _ i j =>
    funext k
    simp only [avgStep_mk, Pi.add_apply]
    split_ifs <;> ring

lemma avgStep_smul [DecidableEq V] (e : Sym2 V) (c : ℝ) (v : V → ℝ) :
    avgStep e (c • v) = c • avgStep e v := by
  induction e using Sym2.ind with
  | _ i j =>
    funext k
    simp only [avgStep_mk, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

lemma avgStep_neg [DecidableEq V] (e : Sym2 V) (v : V → ℝ) :
    avgStep e (-v) = -avgStep e v := by
  have h : -v = (-1 : ℝ) • v := by ext k; simp
  rw [h, avgStep_smul]
  ext k; simp

lemma avgStep_sub [DecidableEq V] (e : Sym2 V) (u v : V → ℝ) :
    avgStep e (u - v) = avgStep e u - avgStep e v := by
  rw [sub_eq_add_neg, avgStep_add, avgStep_neg, ← sub_eq_add_neg]

lemma avgStep_const [DecidableEq V] (e : Sym2 V) (c : ℝ) :
    avgStep e (fun _ ↦ c) = fun _ ↦ c := by
  induction e using Sym2.ind with
  | _ i j =>
    funext k
    simp only [avgStep_mk]
    split_ifs <;> ring

lemma avgStep_nonneg [DecidableEq V] (e : Sym2 V) {v : V → ℝ} (hv : ∀ k, 0 ≤ v k) :
    ∀ k, 0 ≤ avgStep e v k := by
  induction e using Sym2.ind with
  | _ i j =>
    intro k
    simp only [avgStep_mk]
    split_ifs
    · linarith [hv i, hv j]
    · exact hv k

lemma sum_avgStep [Fintype V] [DecidableEq V] (e : Sym2 V) (v : V → ℝ) :
    ∑ k : V, avgStep e v k = ∑ k : V, v k := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij; rw [avgStep_diag]
    · have h1 : ∑ k : V, avgStep s(i, j) v k =
          avgStep s(i, j) v i + avgStep s(i, j) v j +
          ∑ k ∈ (Finset.univ.erase i).erase j, avgStep s(i, j) v k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj, add_assoc]
      have h2 : ∑ k : V, v k =
          v i + v j + ∑ k ∈ (Finset.univ.erase i).erase j, v k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj, add_assoc]
      rw [h1, h2, avgStep_mk_left, avgStep_mk_right]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, avgStep s(i, j) v k =
          ∑ k ∈ (Finset.univ.erase i).erase j, v k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        exact avgStep_mk_of_ne hk.2.1 hk.1 v
      rw [hrest]
      ring

lemma sum_sq_avgStep [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j) (v : V → ℝ) :
    ∑ k : V, avgStep s(i, j) v k ^ 2 = (∑ k : V, v k ^ 2) - (v i - v j) ^ 2 / 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have h1 : ∑ k : V, avgStep s(i, j) v k ^ 2 =
      avgStep s(i, j) v i ^ 2 + avgStep s(i, j) v j ^ 2 +
      ∑ k ∈ (Finset.univ.erase i).erase j, avgStep s(i, j) v k ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj, add_assoc]
  have h2 : ∑ k : V, v k ^ 2 =
      v i ^ 2 + v j ^ 2 + ∑ k ∈ (Finset.univ.erase i).erase j, v k ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj, add_assoc]
  rw [h1, h2, avgStep_mk_left, avgStep_mk_right]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, avgStep s(i, j) v k ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, v k ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [avgStep_mk_of_ne hk.2.1 hk.1 v]
  rw [hrest]
  ring

lemma avgStep_equiv [DecidableEq V] [DecidableEq W] (σ : V ≃ W) (e : Sym2 V) (v : V → ℝ) (k : V) :
    avgStep (Sym2.map σ e) (v ∘ σ.symm) (σ k) = avgStep e v k := by
  induction e using Sym2.ind with
  | _ i j =>
    change avgStep s(σ i, σ j) (v ∘ σ.symm) (σ k) = avgStep s(i, j) v k
    simp [avgStep_mk]

/-- State vector `v(t)` of the averaging process on `G` starting from `v₀` after applying the
first `t` edges `ω 0, …, ω (t - 1)` of an infinite edge sequence `ω : ℕ → G.edgeFinset`. -/
noncomputable def avgWalk [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) : ℕ → (ℕ → G.edgeFinset) → (V → ℝ)
  | 0, _ => v₀
  | t + 1, ω => avgStep (ω t).1 (avgWalk G v₀ t ω)

@[simp]
lemma avgWalk_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (ω : ℕ → G.edgeFinset) :
    avgWalk G v₀ 0 ω = v₀ := by rfl

@[simp]
lemma avgWalk_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G v₀ (t + 1) ω = avgStep (ω t).1 (avgWalk G v₀ t ω) := by rfl

lemma avgWalk_add_time [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (s t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G v₀ (s + t) ω = avgWalk G (avgWalk G v₀ s ω) t (fun k ↦ ω (s + k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, avgWalk_succ, ih, avgWalk_succ]

lemma avgWalk_succ_left [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G v₀ (t + 1) ω = avgWalk G (avgStep (ω 0).1 v₀) t (fun k ↦ ω (k + 1)) := by
  have h := avgWalk_add_time G v₀ 1 t ω
  rw [Nat.add_comm 1 t] at h
  simpa [Nat.add_comm] using h

lemma avgWalk_congr_prefix [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) {t : ℕ} {ω₁ ω₂ : ℕ → G.edgeFinset}
    (h : ∀ k < t, ω₁ k = ω₂ k) :
    avgWalk G v₀ t ω₁ = avgWalk G v₀ t ω₂ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [avgWalk_succ, avgWalk_succ, h t (Nat.lt_succ_self t),
      ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))]

lemma avgWalk_add [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G (u + v) t ω = avgWalk G u t ω + avgWalk G v t ω := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, avgStep_add]

lemma avgWalk_smul [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (v : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G (c • v) t ω = c • avgWalk G v t ω := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, avgStep_smul]

lemma avgWalk_neg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G (-v) t ω = -avgWalk G v t ω := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, avgStep_neg]

lemma avgWalk_sub [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G (u - v) t ω = avgWalk G u t ω - avgWalk G v t ω := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, avgStep_sub]

lemma avgWalk_const [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G (fun _ ↦ c) t ω = fun _ ↦ c := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, avgStep_const]

lemma avgWalk_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v₀ : V → ℝ} (hv : ∀ k, 0 ≤ v₀ k) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    ∀ k, 0 ≤ avgWalk G v₀ t ω k := by
  induction t with
  | zero => exact hv
  | succ t ih => exact avgStep_nonneg _ ih

lemma sum_avgWalk [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    ∑ k : V, avgWalk G v₀ t ω k = ∑ k : V, v₀ k := by
  induction t with
  | zero => rfl
  | succ t ih => rw [avgWalk_succ, sum_avgStep, ih]

/-- Finite-horizon walk applying a finite tuple `σ : Fin t → G.edgeFinset` of edges. -/
noncomputable def avgWalkFin [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) : {t : ℕ} → (Fin t → G.edgeFinset) → (V → ℝ)
  | 0, _ => v₀
  | _ + 1, σ => avgStep (σ (Fin.last _)).1 (avgWalkFin G v₀ (fun i ↦ σ i.castSucc))

@[simp]
lemma avgWalkFin_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (σ : Fin 0 → G.edgeFinset) :
    avgWalkFin G v₀ σ = v₀ := by rfl

lemma avgWalkFin_succ [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) {t : ℕ} (σ : Fin (t + 1) → G.edgeFinset) :
    avgWalkFin G v₀ σ =
      avgStep (σ (Fin.last t)).1 (avgWalkFin G v₀ (fun i : Fin t ↦ σ i.castSucc)) := by rfl

lemma avgWalk_eq_avgWalkFin [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    avgWalk G v₀ t ω = avgWalkFin G v₀ (fun i : Fin t ↦ ω i.val) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [avgWalk_succ, avgWalkFin, Fin.val_last, Fin.val_castSucc, ih]

/-! ### Canonical i.i.d. uniform product probability space on infinite edge sequences -/

/-- Discrete product σ-algebra on infinite edge sequences `ℕ → G.edgeFinset`. -/
@[expose, instance_reducible]
def edgeSeqMeasurableSpace [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : MeasurableSpace (ℕ → G.edgeFinset) :=
  @MeasurableSpace.pi ℕ (fun _ ↦ G.edgeFinset) (fun _ ↦ ⊤)

/-- Uniform probability mass function on the finite edge set `G.edgeFinset`. -/
noncomputable def edgePMF [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) : PMF G.edgeFinset :=
  PMF.ofFintype (fun _ ↦ (G.edgeFinset.card : ℝ≥0∞)⁻¹) (by
    have hcard_ne : (G.edgeFinset.card : ℝ≥0∞) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
    have hcard_top : (G.edgeFinset.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ENNReal.mul_inv_cancel hcard_ne hcard_top])

/-- Uniform probability measure on `G.edgeFinset` equipped with the discrete σ-algebra `⊤`. -/
noncomputable def edgeMeasure [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    @Measure G.edgeFinset ⊤ :=
  @PMF.toMeasure G.edgeFinset ⊤ (edgePMF G hE)

/-- Canonical i.i.d. uniform product probability measure on infinite edge sequences
`ℕ → G.edgeFinset`, constructed via `MeasureTheory.Measure.infinitePi`. -/
noncomputable def avgMeasure [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    @Measure (ℕ → G.edgeFinset) (edgeSeqMeasurableSpace G) :=
  @Measure.infinitePi ℕ (fun _ ↦ G.edgeFinset) (fun _ ↦ ⊤) (fun _ ↦ edgeMeasure G hE)

/-- Expectation of a real-valued random variable on infinite edge sequences `ℕ → G.edgeFinset`
under the i.i.d. uniform measure `avgMeasure G hE`. -/
noncomputable def avgExpect [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    (f : (ℕ → G.edgeFinset) → ℝ) : ℝ :=
  @MeasureTheory.integral (ℕ → G.edgeFinset) ℝ _ _ (edgeSeqMeasurableSpace G)
    (avgMeasure G hE) f

/-- Probability of an event `s ⊆ (ℕ → G.edgeFinset)` under `avgMeasure G hE`. -/
noncomputable def avgProb [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    (s : Set (ℕ → G.edgeFinset)) : ℝ :=
  (avgMeasure G hE s).toReal

lemma edgeMeasure_isProbability [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    @IsProbabilityMeasure G.edgeFinset ⊤ (edgeMeasure G hE) := by
  let _ : MeasurableSpace G.edgeFinset := ⊤
  exact PMF.toMeasure.isProbabilityMeasure (edgePMF G hE)

lemma avgMeasure_isProbability [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) :
    @IsProbabilityMeasure (ℕ → G.edgeFinset) (edgeSeqMeasurableSpace G) (avgMeasure G hE) := by
  let _ : MeasurableSpace G.edgeFinset := ⊤
  have _ : ∀ _ : ℕ, IsProbabilityMeasure (edgeMeasure G hE) := fun _ ↦
    edgeMeasure_isProbability G hE
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ edgeMeasure G hE))
  infer_instance

lemma avgExpect_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (f : (ℕ → G.edgeFinset) → ℝ) :
    avgExpect G hE f =
      @MeasureTheory.integral (ℕ → G.edgeFinset) ℝ _ _ (edgeSeqMeasurableSpace G)
        (avgMeasure G hE) f := by rfl

lemma avgProb_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (s : Set (ℕ → G.edgeFinset)) :
    avgProb G hE s = (avgMeasure G hE s).toReal := by rfl

/-- Exact reduction of expectation for a function depending only on the first `t` edges to the
uniform average over `Fin t → G.edgeFinset`. -/
theorem avgExpect_prefix_eq_finset_avg [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (t : ℕ)
    (g : (Fin t → G.edgeFinset) → ℝ) :
    avgExpect G hE (fun ω ↦ g (fun i : Fin t ↦ ω i.val)) =
      ((G.edgeFinset.card : ℝ)⁻¹ ^ t) * ∑ σ : Fin t → G.edgeFinset, g σ := by
  classical
  let _ : MeasurableSpace G.edgeFinset := ⊤
  have _ : DiscreteMeasurableSpace G.edgeFinset := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (edgeMeasure G hE) := edgeMeasure_isProbability G hE
  let I : Finset ℕ := Finset.range t
  let eI : Fin t ≃ I :=
    { toFun := fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩
      invFun := fun i ↦ ⟨i.val, Finset.mem_range.mp i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let gI : (I → G.edgeFinset) → ℝ := fun y ↦ g (fun i : Fin t ↦ y (eI i))
  have hcomp : (fun ω : ℕ → G.edgeFinset ↦ g (fun i : Fin t ↦ ω i.val)) =
      fun ω ↦ gI (I.restrict ω) := rfl
  rw [avgExpect_def, hcomp]
  have _ : MeasurableSingletonClass (I → G.edgeFinset) := inferInstance
  have _ : DiscreteMeasurableSpace (I → G.edgeFinset) :=
    ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  have hm : AEStronglyMeasurable gI (Measure.pi (fun _ : I ↦ edgeMeasure G hE)) :=
    (Measurable.of_discrete (f := gI)).aestronglyMeasurable
  have hmap : (Measure.infinitePi (fun _ : ℕ ↦ edgeMeasure G hE)).map I.restrict =
      Measure.pi (fun _ : I ↦ edgeMeasure G hE) :=
    Measure.infinitePi_map_restrict (fun _ : ℕ ↦ edgeMeasure G hE)
  change ∫ y, gI (I.restrict y) ∂(Measure.infinitePi (fun _ : ℕ ↦ edgeMeasure G hE)) = _
  rw [← integral_map (Finset.measurable_restrict I).aemeasurable (by rwa [hmap]), hmap]
  rw [integral_fintype (Integrable.of_finite)]
  have hpt : ∀ y : I → G.edgeFinset,
      (Measure.pi (fun _ : I ↦ edgeMeasure G hE)).real {y} = (G.edgeFinset.card : ℝ)⁻¹ ^ t := by
    intro y
    have hsing : ({y} : Set (I → G.edgeFinset)) = Set.univ.pi (fun i : I ↦ {y i}) := by
      ext z
      simp [funext_iff]
    rw [Measure.real, hsing, Measure.pi_pi]
    have hfac : ∀ i : I, edgeMeasure G hE {y i} = (G.edgeFinset.card : ℝ≥0∞)⁻¹ := by
      intro i
      rw [edgeMeasure, PMF.toMeasure_apply_singleton _ _ (by trivial)]
      simp [edgePMF, PMF.ofFintype_apply]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, I, Finset.card_range]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hpt, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr eI (Equiv.refl G.edgeFinset)).symm _ _ ?_
  intro y
  rfl

/-- Exact reduction of `avgExpect` of any function of `avgWalk G v₀ t ω` to the finite average
over `Fin t → G.edgeFinset`. -/
theorem avgExpect_state_eq_finset_avg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ)
    (φ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ φ (avgWalk G v₀ t ω)) =
      ((G.edgeFinset.card : ℝ)⁻¹ ^ t) *
        ∑ σ : Fin t → G.edgeFinset, φ (avgWalkFin G v₀ σ) := by
  have h : (fun ω ↦ φ (avgWalk G v₀ t ω)) =
      fun ω ↦ φ (avgWalkFin G v₀ (fun i : Fin t ↦ ω i.val)) := by
    funext ω; rw [avgWalk_eq_avgWalkFin]
  rw [h]
  exact avgExpect_prefix_eq_finset_avg G hE t (fun σ ↦ φ (avgWalkFin G v₀ σ))

theorem avgExpect_state_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (φ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ φ (avgWalk G v₀ 0 ω)) = φ v₀ := by
  rw [avgExpect_state_eq_finset_avg]
  simp

/-- First-step Markov property: conditioning on the first random edge `ω 0`. -/
theorem avgExpect_state_succ_first [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ)
    (φ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ φ (avgWalk G v₀ (t + 1) ω)) =
      (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e : G.edgeFinset, avgExpect G hE (fun ω ↦ φ (avgWalk G (avgStep e.1 v₀) t ω)) := by
  rw [avgExpect_state_eq_finset_avg]
  simp_rw [avgExpect_state_eq_finset_avg]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((G.edgeFinset.card : ℝ)⁻¹), ← pow_succ]
  congr 1
  have hcons : ∀ (e : G.edgeFinset) (σ : Fin t → G.edgeFinset),
      avgWalkFin G v₀ (Fin.cons e σ) = avgWalkFin G (avgStep e.1 v₀) σ := by
    intro e
    induction t with
    | zero =>
      intro σ
      simp [avgWalkFin, Fin.cons]
    | succ m ih =>
      intro σ
      have hlast : (Fin.cons e σ : Fin (m + 2) → G.edgeFinset) (Fin.last (m + 1)) =
          σ (Fin.last m) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      have hinit : (fun i : Fin (m + 1) ↦ (Fin.cons e σ : Fin (m + 2) → G.edgeFinset) i.castSucc) =
          Fin.cons e (fun j : Fin m ↦ σ j.castSucc) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      conv_lhs => rw [avgWalkFin_succ]
      conv_rhs => rw [avgWalkFin_succ]
      rw [hlast, hinit, ih]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) ↦ G.edgeFinset)).symm _ _ ?_
  intro σ
  have hrec : Fin.cons (σ 0) (Fin.tail σ) = σ := Fin.cons_self_tail σ
  have := hcons (σ 0) (Fin.tail σ)
  rw [hrec] at this
  simpa [Fin.consEquiv] using congrArg φ this

/-- Last-step tower property: conditioning on the state `v(t)` before the `(t + 1)`-th edge. -/
theorem avgExpect_state_succ_last [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ)
    (φ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ φ (avgWalk G v₀ (t + 1) ω)) =
      avgExpect G hE (fun ω ↦
        (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, φ (avgStep e.1 (avgWalk G v₀ t ω))) := by
  rw [avgExpect_state_eq_finset_avg,
    avgExpect_state_eq_finset_avg G hE v₀ t
      (fun w ↦ (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, φ (avgStep e.1 w))]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, mul_comm ((G.edgeFinset.card : ℝ)⁻¹ ^ t), ← pow_succ']
  congr 1
  rw [← Fintype.sum_prod_type_right (f := fun p : G.edgeFinset × (Fin t → G.edgeFinset) ↦
    φ (avgStep p.1.1 (avgWalkFin G v₀ p.2)))]
  refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ G.edgeFinset)).symm _ _ ?_
  intro σ
  simp only [Fin.snocEquiv, Equiv.coe_fn_symm_mk, avgWalkFin_succ]
  rfl

/-- General Markov time-splitting property at time `s + t`. -/
theorem avgExpect_state_split [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (s t : ℕ)
    (φ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ φ (avgWalk G v₀ (s + t) ω)) =
      avgExpect G hE (fun ω ↦
        avgExpect G hE (fun ω' ↦ φ (avgWalk G (avgWalk G v₀ s ω) t ω'))) := by
  induction s generalizing v₀ with
  | zero =>
    simp only [Nat.zero_add]
    exact (avgExpect_state_zero G hE v₀
      (fun w ↦ avgExpect G hE (fun ω' ↦ φ (avgWalk G w t ω')))).symm
  | succ s ih =>
    rw [Nat.succ_add, avgExpect_state_succ_first,
      avgExpect_state_succ_first G hE v₀ s
        (fun w ↦ avgExpect G hE (fun ω' ↦ φ (avgWalk G w t ω')))]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact ih (avgStep e.1 v₀)

/-- Prefix expectation linearity, monotonicity, and constants. -/
theorem avgExpect_prefix_add [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (t : ℕ)
    (g₁ g₂ : (Fin t → G.edgeFinset) → ℝ) :
    avgExpect G hE (fun ω ↦ g₁ (fun i : Fin t ↦ ω i.val) + g₂ (fun i : Fin t ↦ ω i.val)) =
      avgExpect G hE (fun ω ↦ g₁ (fun i : Fin t ↦ ω i.val)) +
      avgExpect G hE (fun ω ↦ g₂ (fun i : Fin t ↦ ω i.val)) := by
  have h1 := avgExpect_prefix_eq_finset_avg G hE t (fun σ ↦ g₁ σ + g₂ σ)
  have h2 := avgExpect_prefix_eq_finset_avg G hE t g₁
  have h3 := avgExpect_prefix_eq_finset_avg G hE t g₂
  rw [h1, h2, h3, Finset.sum_add_distrib, mul_add]

theorem avgExpect_prefix_smul [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (t : ℕ) (c : ℝ)
    (g : (Fin t → G.edgeFinset) → ℝ) :
    avgExpect G hE (fun ω ↦ c * g (fun i : Fin t ↦ ω i.val)) =
      c * avgExpect G hE (fun ω ↦ g (fun i : Fin t ↦ ω i.val)) := by
  have h1 := avgExpect_prefix_eq_finset_avg G hE t (fun σ ↦ c * g σ)
  have h2 := avgExpect_prefix_eq_finset_avg G hE t g
  rw [h1, h2, ← Finset.mul_sum]
  ring

theorem avgExpect_prefix_mono [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (t : ℕ)
    {g₁ g₂ : (Fin t → G.edgeFinset) → ℝ} (hle : ∀ σ, g₁ σ ≤ g₂ σ) :
    avgExpect G hE (fun ω ↦ g₁ (fun i : Fin t ↦ ω i.val)) ≤
      avgExpect G hE (fun ω ↦ g₂ (fun i : Fin t ↦ ω i.val)) := by
  rw [avgExpect_prefix_eq_finset_avg, avgExpect_prefix_eq_finset_avg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hle σ) (by positivity)

theorem avgExpect_state_add [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ)
    (φ₁ φ₂ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ φ₁ (avgWalk G v₀ t ω) + φ₂ (avgWalk G v₀ t ω)) =
      avgExpect G hE (fun ω ↦ φ₁ (avgWalk G v₀ t ω)) +
      avgExpect G hE (fun ω ↦ φ₂ (avgWalk G v₀ t ω)) := by
  rw [avgExpect_state_eq_finset_avg G hE v₀ t (fun v ↦ φ₁ v + φ₂ v),
    avgExpect_state_eq_finset_avg, avgExpect_state_eq_finset_avg,
    Finset.sum_add_distrib, mul_add]

theorem avgExpect_state_sub [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ)
    (φ₁ φ₂ : (V → ℝ) → ℝ) :
    avgExpect G hE (fun ω ↦ φ₁ (avgWalk G v₀ t ω) - φ₂ (avgWalk G v₀ t ω)) =
      avgExpect G hE (fun ω ↦ φ₁ (avgWalk G v₀ t ω)) -
      avgExpect G hE (fun ω ↦ φ₂ (avgWalk G v₀ t ω)) := by
  rw [avgExpect_state_eq_finset_avg G hE v₀ t (fun v ↦ φ₁ v - φ₂ v),
    avgExpect_state_eq_finset_avg, avgExpect_state_eq_finset_avg,
    Finset.sum_sub_distrib, mul_sub]

theorem avgExpect_const [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (c : ℝ) :
    avgExpect G hE (fun _ ↦ c) = c := by
  let _ : MeasurableSpace (ℕ → G.edgeFinset) := edgeSeqMeasurableSpace G
  have _ : IsProbabilityMeasure (avgMeasure G hE) := avgMeasure_isProbability G hE
  rw [avgExpect_def]
  exact integral_const c |>.trans (by simp)

theorem avgExpect_state_mono [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ)
    {φ₁ φ₂ : (V → ℝ) → ℝ} (hle : ∀ v, φ₁ v ≤ φ₂ v) :
    avgExpect G hE (fun ω ↦ φ₁ (avgWalk G v₀ t ω)) ≤
      avgExpect G hE (fun ω ↦ φ₂ (avgWalk G v₀ t ω)) := by
  rw [avgExpect_state_eq_finset_avg, avgExpect_state_eq_finset_avg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hle _) (by positivity)

theorem avgExpect_state_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (t : ℕ)
    {φ : (V → ℝ) → ℝ} (hφ : ∀ v, 0 ≤ φ v) :
    0 ≤ avgExpect G hE (fun ω ↦ φ (avgWalk G v₀ t ω)) := by
  rw [avgExpect_state_eq_finset_avg]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦ hφ _)

/-- Graph isomorphism invariance of finite-horizon expectations. -/
theorem avgExpect_state_iso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hEG : G.edgeFinset.Nonempty) (hEH : H.edgeFinset.Nonempty)
    (v₀ : V → ℝ) (t : ℕ) (φ : (W → ℝ) → ℝ) :
    avgExpect H hEH (fun ω ↦ φ (avgWalk H (v₀ ∘ e.symm) t ω)) =
      avgExpect G hEG (fun ω ↦ φ (avgWalk G v₀ t ω ∘ e.symm)) := by
  rw [avgExpect_state_eq_finset_avg,
    avgExpect_state_eq_finset_avg G hEG v₀ t (fun w ↦ φ (w ∘ e.symm))]
  let mapEdge : G.edgeFinset ≃ H.edgeFinset :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Sym2.map e.toEquiv x, by
        rw [SimpleGraph.mem_edgeFinset] at hx ⊢
        induction x using Sym2.ind with
        | _ a b =>
          change s(e a, e b) ∈ H.edgeSet
          rw [SimpleGraph.mem_edgeSet] at hx ⊢
          exact e.map_rel_iff.mpr hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Sym2.map e.toEquiv.symm y, by
        rw [SimpleGraph.mem_edgeFinset] at hy ⊢
        induction y using Sym2.ind with
        | _ a b =>
          change s(e.symm a, e.symm b) ∈ G.edgeSet
          rw [SimpleGraph.mem_edgeSet] at hy ⊢
          exact e.symm.map_rel_iff.mpr hy⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [Sym2.map_map]
        have hcomp : (e.toEquiv.symm ∘ e.toEquiv : V → V) = id := funext e.toEquiv.symm_apply_apply
        rw [hcomp, Sym2.map_id]; rfl
      right_inv := fun ⟨y, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        rw [Sym2.map_map]
        have hcomp : (e.toEquiv ∘ e.toEquiv.symm : W → W) = id := funext e.toEquiv.apply_symm_apply
        rw [hcomp, Sym2.map_id]; rfl }
  have hcard : H.edgeFinset.card = G.edgeFinset.card := by
    rw [← Fintype.card_coe H.edgeFinset, ← Fintype.card_coe G.edgeFinset]
    exact (Fintype.card_congr mapEdge).symm
  rw [hcard]
  congr 1
  have hwalk : ∀ (m : ℕ) (σ : Fin m → G.edgeFinset),
      avgWalkFin H (v₀ ∘ e.symm) (fun i ↦ mapEdge (σ i)) =
        avgWalkFin G v₀ σ ∘ e.symm := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro σ
      rw [avgWalkFin_succ, avgWalkFin_succ, ih (fun i ↦ σ i.castSucc)]
      funext w
      have h := avgStep_equiv e.toEquiv (σ (Fin.last m)).1 (avgWalkFin G v₀ (fun i ↦ σ i.castSucc))
        (e.symm w)
      have heq : e.toEquiv (e.symm w) = w := e.apply_symm_apply w
      rw [heq] at h
      exact h
  symm
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin t ↦ mapEdge) _ _ ?_
  intro σ
  have := hwalk t σ
  exact congrArg φ this.symm

/-! ### Vector means, norms, averaging matrix, spectral parameter, and mixing times -/

/-- Uniform mean vector `v̄ = (a, …, a)` where `a = (1 / n) ∑ᵢ vᵢ`. -/
noncomputable def vecMean [Fintype V] (v : V → ℝ) : V → ℝ :=
  fun _ ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, v i

lemma vecMean_def [Fintype V] (v : V → ℝ) :
    vecMean v = fun _ ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, v i := by rfl

@[simp]
lemma vecMean_apply [Fintype V] (v : V → ℝ) (k : V) :
    vecMean v k = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, v i := by rfl

lemma vecMean_add [Fintype V] (u v : V → ℝ) :
    vecMean (u + v) = vecMean u + vecMean v := by
  funext k; simp [Finset.sum_add_distrib, mul_add]

lemma vecMean_smul [Fintype V] (c : ℝ) (v : V → ℝ) :
    vecMean (c • v) = c • vecMean v := by
  funext k; simp [← Finset.mul_sum]; ring

lemma vecMean_neg [Fintype V] (v : V → ℝ) :
    vecMean (-v) = -vecMean v := by
  funext k; simp

lemma vecMean_const [Fintype V] [Nonempty V] (c : ℝ) :
    vecMean (fun _ : V ↦ c) = fun _ ↦ c := by
  funext k
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hn]

lemma vecMean_avgWalk [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V → ℝ) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    vecMean (avgWalk G v₀ t ω) = vecMean v₀ := by
  funext k
  simp [sum_avgWalk]

lemma sum_sub_vecMean [Fintype V] [Nonempty V] (v : V → ℝ) :
    ∑ i : V, (v i - vecMean v i) = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.sum_sub_distrib, hn]

/-- The `L¹` norm `‖v‖₁ = ∑ᵢ |vᵢ|` on `V → ℝ`. -/
def l1Norm [Fintype V] (v : V → ℝ) : ℝ :=
  ∑ i : V, |v i|

lemma l1Norm_def [Fintype V] (v : V → ℝ) :
    l1Norm v = ∑ i : V, |v i| := by rfl

lemma l1Norm_eq_piLp [Fintype V] (v : V → ℝ) :
    l1Norm v = ‖WithLp.toLp 1 v‖ := by
  rw [PiLp.norm_eq_of_L1]
  rfl

lemma l1Norm_nonneg [Fintype V] (v : V → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Norm_neg [Fintype V] (v : V → ℝ) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm]

lemma l1Norm_smul [Fintype V] (c : ℝ) (v : V → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

lemma l1Norm_add_le [Fintype V] (u v : V → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  calc l1Norm (u + v) = ∑ i, |u i + v i| := rfl
    _ ≤ ∑ i, (|u i| + |v i|) := Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)
    _ = l1Norm u + l1Norm v := Finset.sum_add_distrib

lemma l1Norm_equiv [Fintype V] [Fintype W] (σ : V ≃ W) (v : V → ℝ) :
    l1Norm (v ∘ σ.symm) = l1Norm v := by
  simp only [l1Norm, Function.comp_apply]
  exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl

/-- The squared `L²` norm `‖v‖₂² = ∑ᵢ vᵢ²` on `V → ℝ`. -/
def l2NormSq [Fintype V] (v : V → ℝ) : ℝ :=
  ∑ i : V, v i ^ 2

lemma l2NormSq_def [Fintype V] (v : V → ℝ) :
    l2NormSq v = ∑ i : V, v i ^ 2 := by rfl

lemma l2NormSq_nonneg [Fintype V] (v : V → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The `L²` norm `‖v‖₂ = √(∑ᵢ vᵢ²)` on `V → ℝ`. -/
noncomputable def l2Norm [Fintype V] (v : V → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

lemma l2Norm_def [Fintype V] (v : V → ℝ) :
    l2Norm v = Real.sqrt (l2NormSq v) := by rfl

lemma l2Norm_eq_piLp [Fintype V] (v : V → ℝ) :
    l2Norm v = ‖WithLp.toLp 2 v‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [l2Norm, l2NormSq]

lemma l2Norm_nonneg [Fintype V] (v : V → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2Norm_sq [Fintype V] (v : V → ℝ) : l2Norm v ^ 2 = l2NormSq v :=
  Real.sq_sqrt (l2NormSq_nonneg v)

/-- The `Lᵖ` norm `(∑ᵢ |vᵢ|ᵖ)^{1/p}` for `p > 0` (used in `def:tpq`). -/
noncomputable def lpNorm [Fintype V] (p : ℝ) (v : V → ℝ) : ℝ :=
  (∑ i : V, |v i| ^ p) ^ p⁻¹

lemma lpNorm_def [Fintype V] (p : ℝ) (v : V → ℝ) :
    lpNorm p v = (∑ i : V, |v i| ^ p) ^ p⁻¹ := by rfl

@[simp]
lemma lpNorm_one [Fintype V] (v : V → ℝ) : lpNorm 1 v = l1Norm v := by
  simp [lpNorm, l1Norm]

@[simp]
lemma lpNorm_two [Fintype V] (v : V → ℝ) : lpNorm 2 v = l2Norm v := by
  rw [lpNorm, l2Norm, l2NormSq, Real.sqrt_eq_rpow, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

lemma lpNorm_pow_eq [Fintype V] {p : ℝ} (hp : 0 < p) (v : V → ℝ) :
    lpNorm p v ^ p = ∑ i : V, |v i| ^ p := by
  rw [lpNorm, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Standard basis vector `eᵢ : V → ℝ` with `1` at `i` and `0` elsewhere. -/
def stdBasis [DecidableEq V] (i : V) : V → ℝ :=
  fun j ↦ if j = i then 1 else 0

@[simp]
lemma stdBasis_apply [DecidableEq V] (i j : V) :
    stdBasis i j = if j = i then 1 else 0 := by rfl

lemma l1Norm_stdBasis [Fintype V] [DecidableEq V] (i : V) :
    l1Norm (stdBasis i) = 1 := by
  rw [l1Norm_def]
  simp [stdBasis, apply_ite abs]

lemma l2Norm_stdBasis [Fintype V] [DecidableEq V] (i : V) :
    l2Norm (stdBasis i) = 1 := by
  simp [l2Norm, l2NormSq, stdBasis]

lemma vecMean_stdBasis [Fintype V] [DecidableEq V] (i : V) :
    vecMean (stdBasis i) = fun _ ↦ (Fintype.card V : ℝ)⁻¹ := by
  funext k; simp [vecMean, stdBasis]

/-- The averaging matrix `M = I - (1 / (2 |E|)) L` (`eq:M_laplac`). -/
noncomputable def avgMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 - (2 * (G.edgeFinset.card : ℝ))⁻¹ • G.lapMatrix ℝ

lemma avgMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgMatrix G = 1 - (2 * (G.edgeFinset.card : ℝ))⁻¹ • G.lapMatrix ℝ := by rfl

lemma isSymm_avgMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (avgMatrix G).IsSymm := by
  rw [avgMatrix_def]
  exact Matrix.IsSymm.sub Matrix.isSymm_one ((G.isSymm_lapMatrix (R := ℝ)).smul _)

/-- Spectral mixing parameter `γ(G) = |E(G)| / λ₂(G)` (`def:gamma`), using the canonical
algebraic connectivity `SimpleGraph.algebraicConnectivity`. -/
noncomputable def gammaParam [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (G.edgeFinset.card : ℝ) / G.algebraicConnectivity

lemma gammaParam_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    gammaParam G = (G.edgeFinset.card : ℝ) / G.algebraicConnectivity := by rfl

lemma gammaParam_pos [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    0 < gammaParam G := by
  rw [gammaParam_def]
  have hlam : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hconn
  have hE : 0 < G.edgeFinset.card := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact Finset.card_pos.mpr ⟨s(_, _), SimpleGraph.mem_edgeFinset.mpr hadj⟩
  exact div_pos (Nat.cast_pos.mpr hE) hlam

lemma edgeFinset_nonempty_of_connected [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.edgeFinset.Nonempty := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact ⟨s(_, _), SimpleGraph.mem_edgeFinset.mpr hadj⟩

/-- General `ε`-mixing time `t_{ε, p → q}(G)` (`def:tpq`): the minimum `t ∈ ℕ` such that for
every initialization `v(0)` with `‖v(0)‖_p = 1`, `(𝔼[‖v(t) - v̄‖_q^q])^{1/q} ≤ ε`. -/
noncomputable def mixingTime [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (p q ε : ℝ) : ℕ :=
  sInf {t : ℕ | ∀ v₀ : V → ℝ, lpNorm p v₀ = 1 →
    (avgExpect G hE (fun ω ↦ lpNorm q (avgWalk G v₀ t ω - vecMean v₀) ^ q)) ^ q⁻¹ ≤ ε}

lemma mixingTime_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (p q ε : ℝ) :
    mixingTime G hE p q ε =
      sInf {t : ℕ | ∀ v₀ : V → ℝ, lpNorm p v₀ = 1 →
        (avgExpect G hE (fun ω ↦ lpNorm q (avgWalk G v₀ t ω - vecMean v₀) ^ q)) ^ q⁻¹ ≤ ε} := by
  rfl

/-- `L²` mixing time `t_{ε, 2}(G) = t_{ε, 2 → 2}(G)`. -/
noncomputable def mixingTimeL2 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (ε : ℝ) : ℕ :=
  mixingTime G hE 2 2 ε

/-- `L¹` mixing time `t_{ε, 1}(G) = t_{ε, 1 → 1}(G)`. -/
noncomputable def mixingTimeL1 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (ε : ℝ) : ℕ :=
  mixingTime G hE 1 1 ε

/-- `L² → L¹` mixing time `t_{ε, 2 → 1}(G)`. -/
noncomputable def mixingTimeL21 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (ε : ℝ) : ℕ :=
  mixingTime G hE 2 1 ε

/-- Fixed-initialization `L¹` mixing time `t_{ε, 1}(G, v(0))` (`prop: flow`). -/
noncomputable def mixingTimeInit [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε}

lemma mixingTimeL2_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (ε : ℝ) :
    mixingTimeL2 G hE ε =
      sInf {t : ℕ | ∀ v₀ : V → ℝ, l2Norm v₀ = 1 →
        Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀))) ≤ ε} := by
  simp only [mixingTimeL2, mixingTime, lpNorm_two, Real.sqrt_eq_rpow, one_div]
  congr 1; ext t; constructor <;> intro h v₀ hv <;> simpa [Real.rpow_two, l2Norm_sq] using h v₀ hv

lemma mixingTimeL1_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (ε : ℝ) :
    mixingTimeL1 G hE ε =
      sInf {t : ℕ | ∀ v₀ : V → ℝ, l1Norm v₀ = 1 →
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε} := by
  simp only [mixingTimeL1, mixingTime, lpNorm_one, Real.rpow_one, inv_one]

lemma mixingTimeL21_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (ε : ℝ) :
    mixingTimeL21 G hE ε =
      sInf {t : ℕ | ∀ v₀ : V → ℝ, l2Norm v₀ = 1 →
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε} := by
  simp only [mixingTimeL21, mixingTime, lpNorm_two, lpNorm_one, Real.rpow_one, inv_one]

lemma mixingTimeInit_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (v₀ : V → ℝ) (ε : ℝ) :
    mixingTimeInit G hE v₀ ε =
      sInf {t : ℕ | avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) ≤ ε} := by rfl

/-- A vector `v ∈ ℝ^V` is `δ`-delocalized if `‖v‖₁ ≥ δ √n ‖v‖₂` (`def:delocalization`). -/
def IsDelocalized [Fintype V] (v : V → ℝ) (δ : ℝ) : Prop :=
  δ * Real.sqrt (Fintype.card V : ℝ) * l2Norm v ≤ l1Norm v

lemma isDelocalized_def [Fintype V] (v : V → ℝ) (δ : ℝ) :
    IsDelocalized v δ ↔ δ * Real.sqrt (Fintype.card V : ℝ) * l2Norm v ≤ l1Norm v := Iff.rfl

/-- Open Conjecture 1 (`conj:L1 mixing`): for every `ε ∈ (0, 1)`, there exist positive constants
`c_ε, C_ε` such that `t_{ε, 1}(G) = Θ_ε(max(γ(G), n log n))` over all connected graphs `G` on
`n ≥ 2` vertices. -/
def L1MixingConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (hconn : G.Connected),
        let hE := @edgeFinset_nonempty_of_connected (Fin n) _
          (Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)) G _ hconn
        let target := max (gammaParam G) ((n : ℝ) * Real.log (n : ℝ))
        c * target ≤ (mixingTimeL1 G hE ε : ℝ) ∧ (mixingTimeL1 G hE ε : ℝ) ≤ C * target

/-- Open Conjecture 2 (`conj:L12 mixing`): for every `ε ∈ (0, 1)`, there exist positive constants
`c_ε, C_ε` such that `t_{ε, 2 → 1}(G) = Θ_ε(γ(G) log n)` over all connected graphs `G` on `n ≥ 2`
vertices. -/
def L21MixingConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (hconn : G.Connected),
        let hE := @edgeFinset_nonempty_of_connected (Fin n) _
          (Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)) G _ hconn
        let target := gammaParam G * Real.log (n : ℝ)
        c * target ≤ (mixingTimeL21 G hE ε : ℝ) ∧ (mixingTimeL21 G hE ε : ℝ) ≤ C * target

end

end Papers.arxiv_2205_04535

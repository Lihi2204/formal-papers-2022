module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16100.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Sequential Uniform Encoding and $\Omega(\log n)$ Telescoping Lower Bound

Formalization of Section 2.3 of van den Berg and Don (`arXiv:2210.16100`): the sequential
conditional-CDF encoding $F^{\mu} : [0,1]^n \to \{0,1\}^n$ from Duminil-Copin, Raoufi, and
Tassion (2019), marginal preservation $F^{\mu}({\bf U}) \sim \mu$, the exact joint coupling law
for $(F^{P_{k,m}}({\bf U}), F^{P_{k+1,m}}({\bf U}))$ (Lemma 2.6), the DRT19 telescoping variance
bound, and the $\Omega(\log n)$ vs $O(1)$ separation for $A = \{\omega_{n-1} = \mathrm{true}\}$.

## Main declarations

- `Papers.arxiv_2210_16100.unitCubeMeasure`: product Lebesgue measure on $[0, 1]^n$.
- `Papers.arxiv_2210_16100.condFalseProb`, `Papers.arxiv_2210_16100.seqEncode`: sequential
  conditional-CDF encoder $F^{\mu}(u_0, \dots, u_{n-1})$.
- `Papers.arxiv_2210_16100.map_seqEncode_unitCubeMeasure`: marginal law
  $F^{\mu}({\bf U}) \sim \mu$.
- `Papers.arxiv_2210_16100.map_seqEncode_kOutOfE_pair`: exact joint distribution of
  $(F^{P_{k,m}}({\bf U}), F^{P_{k+1,m}}({\bf U}))$.
- `Papers.arxiv_2210_16100.hybridInput`, `Papers.arxiv_2210_16100.drtStepProb`,
  `Papers.arxiv_2210_16100.drtTelescopingSum`,
  `Papers.arxiv_2210_16100.two_mul_prob_mul_one_sub_le_drtTelescopingSum`: DRT19 telescoping
  inequality.
- `Papers.arxiv_2210_16100.lastCoordEvent`, `Papers.arxiv_2210_16100.seqDecisionTree`,
  `Papers.arxiv_2210_16100.exists_pos_log_le_drtTelescopingSum`,
  `Papers.arxiv_2210_16100.sum_zeroPivotalInfluence_mul_revealment_lastCoordEvent_le_two`:
  $\Omega(\log n)$ lower bound on the DRT19 sum versus $O(1)$ bound for the fixed-size OSSS sum.

## Source correspondence

- `\label{sect-rem-proof}`: `unitCubeMeasure`, `condFalseProb`, `seqEncode`,
  `map_seqEncode_unitCubeMeasure`.
- `\label{eq-log-ex}`: `hybridInput`, `drtStepProb`, `drtTelescopingSum`,
  `two_mul_prob_mul_one_sub_le_drtTelescopingSum`.
- `\label{exch-rule1}`, `\label{cases-ex-r1}`: `map_seqEncode_kOutOfE_pair`.
- Section 2.3 separation example (`lastCoordEvent`, `seqDecisionTree`):
  `exists_pos_log_le_drtTelescopingSum`,
  `zeroPivotalInfluence_lastCoordEvent_eq_zero`,
  `sum_zeroPivotalInfluence_mul_revealment_lastCoordEvent_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_16100

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Product uniform measure on $[0, 1]^n$ -/

section UnitCube

/-- Product Lebesgue measure on the $n$-dimensional unit cube $[0, 1]^n$. -/
@[expose] noncomputable def unitCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Definitional expansion of `unitCubeMeasure`. -/
theorem unitCubeMeasure_def (n : ℕ) :
    unitCubeMeasure n = Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := rfl

private theorem isProbabilityMeasure_unitIntervalVolume :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- `unitCubeMeasure n` is a probability measure for every $n \in \mathbb{N}$. -/
theorem isProbabilityMeasure_unitCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure n) := by
  let _ := isProbabilityMeasure_unitIntervalVolume
  rw [unitCubeMeasure_def]; infer_instance

/-- Typeclass instance registering `unitCubeMeasure n` as a probability measure. -/
instance instIsProbabilityMeasureUnitCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure n) :=
  isProbabilityMeasure_unitCubeMeasure n

/-- Real-valued measure of a coordinate box `Set.univ.pi s` under `unitCubeMeasure n`. -/
theorem unitCubeMeasure_real_pi (n : ℕ) (s : Fin n → Set ℝ) :
    (unitCubeMeasure n).real (Set.univ.pi s) =
      ∏ i : Fin n, (volume.restrict (Set.Icc (0 : ℝ) 1)).real (s i) := by
  rw [unitCubeMeasure_def, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private theorem unitInterval_real_Iio {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iio p) = p := by
  have hinter : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨hxp, hx0, _⟩ ↦ ⟨hx0, hxp⟩, fun ⟨hx0, hxp⟩ ↦ ⟨hxp, hx0, hxp.le.trans hp1⟩⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hp0]

private theorem unitInterval_real_Ici {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ici p) = 1 - p := by
  let _ := isProbabilityMeasure_unitIntervalVolume
  have hcompl : (Set.Iio p)ᶜ = Set.Ici p := Set.compl_Iio
  rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iio, unitInterval_real_Iio hp0 hp1]

private theorem unitInterval_real_Ico {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Ico a b) = b - a := by
  have hinter : Set.Ico a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ico a b :=
    Set.inter_eq_left.mpr fun _ hx ↦ ⟨ha0.trans hx.1, hx.2.le.trans hb1⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ico, hinter, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

end UnitCube

/-! ### Sequential conditional-CDF encoding $F^{\mu}$ -/

section SequentialEncoder

/-- Conditional probability $\mu(\omega_i = \mathrm{false} \mid \omega_{< i} = \mathrm{prev})$,
guarded to $0$ when the prefix event has probability $0$. -/
@[expose] noncomputable def condFalseProb {n : ℕ} (μ : Measure (Fin n → Bool)) (i : Fin n)
    (prev : ∀ j : Fin n, j < i → Bool) : ℝ :=
  let denom := μ.real {ω | ∀ (j : Fin n) (hj : j < i), ω j = prev j hj}
  if denom = 0 then 0 else
    μ.real {ω | (∀ (j : Fin n) (hj : j < i), ω j = prev j hj) ∧ ω i = false} / denom

/-- Definitional expansion of `condFalseProb`. -/
theorem condFalseProb_def {n : ℕ} (μ : Measure (Fin n → Bool)) (i : Fin n)
    (prev : ∀ j : Fin n, j < i → Bool) :
    condFalseProb μ i prev =
      if μ.real {ω | ∀ (j : Fin n) (hj : j < i), ω j = prev j hj} = 0 then 0 else
        μ.real {ω | (∀ (j : Fin n) (hj : j < i), ω j = prev j hj) ∧ ω i = false} /
          μ.real {ω | ∀ (j : Fin n) (hj : j < i), ω j = prev j hj} := rfl

private theorem condFalseProb_nonneg {n : ℕ} (μ : Measure (Fin n → Bool)) (i : Fin n)
    (prev : ∀ j : Fin n, j < i → Bool) : 0 ≤ condFalseProb μ i prev := by
  rw [condFalseProb_def]
  split_ifs with h0
  · exact le_rfl
  · exact div_nonneg measureReal_nonneg measureReal_nonneg

private theorem condFalseProb_le_one {n : ℕ} (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ]
    (i : Fin n) (prev : ∀ j : Fin n, j < i → Bool) : condFalseProb μ i prev ≤ 1 := by
  rw [condFalseProb_def]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : 0 < μ.real {ω | ∀ (j : Fin n) (hj : j < i), ω j = prev j hj} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos]
    exact measureReal_mono (fun _ h ↦ h.1) (measure_ne_top μ _)

private noncomputable def seqEncodePrefix {n : ℕ} (μ : Measure (Fin n → Bool))
    (u : Fin n → ℝ) : ∀ k : ℕ, (i : Fin n) → i.1 < k → Bool
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, hi =>
      if hik : i.1 < k then
        seqEncodePrefix μ u k i hik
      else
        decide ¬(u i < condFalseProb μ i
          (fun j hj ↦ seqEncodePrefix μ u k j
            (Nat.lt_of_lt_of_le (Fin.lt_def.mp hj) (Nat.lt_succ_iff.mp hi))))

private theorem seqEncodePrefix_eq_of_lt {n : ℕ} (μ : Measure (Fin n → Bool))
    (u : Fin n → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin n) (hi : i.1 < k₁) :
    seqEncodePrefix μ u k₁ i hi = seqEncodePrefix μ u k₂ i (lt_of_lt_of_le hi hk) := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · have hkm : k₁ ≤ m := Nat.lt_succ_iff.mp hlt
        simp only [seqEncodePrefix]
        split_ifs with hik
        · exact ih hkm
        · exact absurd (lt_of_lt_of_le hi hkm) hik

/-- Sequential conditional-CDF encoding $F^{\mu}(u_0, \dots, u_{n-1}) \in \{0, 1\}^n$ from
Duminil-Copin, Raoufi, and Tassion (2019). -/
noncomputable def seqEncode {n : ℕ} (μ : Measure (Fin n → Bool)) (u : Fin n → ℝ) : Fin n → Bool :=
  fun i ↦ seqEncodePrefix μ u n i i.2

/-- Stepwise inductive equation characterizing `seqEncode μ u i` in terms of `u i` and the
earlier encoded coordinates `seqEncode μ u j` for `j < i`. -/
theorem seqEncode_apply {n : ℕ} (μ : Measure (Fin n → Bool)) (u : Fin n → ℝ) (i : Fin n) :
    seqEncode μ u i =
      if u i < condFalseProb μ i (fun j _ ↦ seqEncode μ u j) then false else true := by
  have heq0 : seqEncode μ u i = seqEncodePrefix μ u n i i.2 := rfl
  have heq1 : seqEncodePrefix μ u n i i.2 =
      seqEncodePrefix μ u (i.1 + 1) i (Nat.lt_succ_self _) :=
    (seqEncodePrefix_eq_of_lt μ u (Nat.succ_le_of_lt i.2) i (Nat.lt_succ_self _)).symm
  have hprev : (fun (j : Fin n) (hj : j < i) ↦
      seqEncodePrefix μ u i.1 j
        (Nat.lt_of_lt_of_le (Fin.lt_def.mp hj) (Nat.lt_succ_iff.mp (Nat.lt_succ_self _)))) =
      (fun (j : Fin n) (_ : j < i) ↦ seqEncode μ u j) := by
    funext j hj
    exact seqEncodePrefix_eq_of_lt μ u i.2.le j (Fin.lt_def.mp hj)
  rw [heq0, heq1, seqEncodePrefix, dite_eq_right (fun h ↦ absurd h (Nat.lt_irrefl _)), hprev]
  by_cases hlt : u i < condFalseProb μ i (fun j _ ↦ seqEncode μ u j)
  · simp [hlt]
  · simp [hlt]

/-- Characterization of the fiber `{u | seqEncode μ u = x}` as an explicit product box. -/
theorem seqEncode_eq_iff_forall_mem {n : ℕ} (μ : Measure (Fin n → Bool)) (u : Fin n → ℝ)
    (x : Fin n → Bool) :
    seqEncode μ u = x ↔
      ∀ i : Fin n,
        u i ∈ (if x i = false then
          Set.Iio (condFalseProb μ i (fun j _ ↦ x j))
        else
          Set.Ici (condFalseProb μ i (fun j _ ↦ x j))) := by
  refine ⟨fun h i ↦ ?_, fun hall ↦ ?_⟩
  · subst h
    rw [seqEncode_apply]
    by_cases hlt : u i < condFalseProb μ i (fun j _ ↦ seqEncode μ u j)
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]; exact not_lt.mp hlt
  · ext i
    rcases i with ⟨idx, hidx⟩
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
        have hprev : (fun (j : Fin n) (_ : j < ⟨idx, hidx⟩) ↦ seqEncode μ u j) =
            (fun (j : Fin n) (_ : j < ⟨idx, hidx⟩) ↦ x j) := by
          funext j hj; exact ih j.1 (Fin.lt_def.mp hj) j.2
        have hi := hall ⟨idx, hidx⟩
        rw [seqEncode_apply, hprev]
        cases hx : x ⟨idx, hidx⟩
        · simp only [hx, ↓reduceIte, Set.mem_Iio] at hi
          simp [hi]
        · simp only [hx, Bool.true_eq_false, ↓reduceIte, Set.mem_Ici] at hi
          simp [not_lt.mpr hi]

/-- Every singleton fiber `{u | seqEncode μ u = x}` is Borel-measurable. -/
theorem measurableSet_seqEncode_eq {n : ℕ} (μ : Measure (Fin n → Bool)) (x : Fin n → Bool) :
    MeasurableSet {u : Fin n → ℝ | seqEncode μ u = x} := by
  have heq : {u : Fin n → ℝ | seqEncode μ u = x} =
      Set.univ.pi fun i : Fin n ↦
        if x i = false then
          Set.Iio (condFalseProb μ i (fun j _ ↦ x j))
        else
          Set.Ici (condFalseProb μ i (fun j _ ↦ x j)) := by
    ext u; simp [seqEncode_eq_iff_forall_mem]
  rw [heq]
  exact MeasurableSet.univ_pi fun i ↦ by
    split_ifs
    · exact measurableSet_Iio
    · exact measurableSet_Ici

/-- For every measure $\mu$ on `Fin n → Bool`, `seqEncode μ` is Borel-measurable. -/
theorem measurable_seqEncode {n : ℕ} (μ : Measure (Fin n → Bool)) : Measurable (seqEncode μ) := by
  classical
  let _ : Fintype (Fin n → Bool) := Fintype.ofFinite (Fin n → Bool)
  intro s _
  have hunion : seqEncode μ ⁻¹' s =
      ⋃ x ∈ Finset.univ.filter (· ∈ s), {u : Fin n → ℝ | seqEncode μ u = x} := by
    ext u; simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_seqEncode_eq μ x

/-- Pushing `unitCubeMeasure n` forward along `seqEncode μ` recovers $\mu$ whenever $\mu$ is a
probability measure. -/
theorem map_seqEncode_unitCubeMeasure {n : ℕ} (μ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] :
    (unitCubeMeasure n).map (seqEncode μ) = μ := by
  refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
  have hpre : seqEncode μ ⁻¹' {x} =
      Set.univ.pi fun i : Fin n ↦
        if x i = false then
          Set.Iio (condFalseProb μ i (fun j _ ↦ x j))
        else
          Set.Ici (condFalseProb μ i (fun j _ ↦ x j)) := by
    ext u; simp [seqEncode_eq_iff_forall_mem]
  have hreal : (unitCubeMeasure n).real (seqEncode μ ⁻¹' {x}) = μ.real {x} := by
    rw [hpre, unitCubeMeasure_real_pi]
    have hfactor : ∀ i : Fin n,
        (volume.restrict (Set.Icc (0 : ℝ) 1)).real
            (if x i = false then
              Set.Iio (condFalseProb μ i (fun j _ ↦ x j))
            else
              Set.Ici (condFalseProb μ i (fun j _ ↦ x j))) =
          if x i = false then
            condFalseProb μ i (fun j _ ↦ x j)
          else
            1 - condFalseProb μ i (fun j _ ↦ x j) := by
      intro i
      have hp0 := condFalseProb_nonneg μ i (fun j _ ↦ x j)
      have hp1 := condFalseProb_le_one μ i (fun j _ ↦ x j)
      cases hx : x i <;> simp [unitInterval_real_Iio hp0 hp1, unitInterval_real_Ici hp0 hp1]
    simp_rw [hfactor]
    have hprod : ∀ k ≤ n,
        (∏ i : Fin n with i.1 < k,
          if x i = false then
            condFalseProb μ i (fun j _ ↦ x j)
          else
            1 - condFalseProb μ i (fun j _ ↦ x j)) =
          μ.real {ω | ∀ i : Fin n, i.1 < k → ω i = x i} := by
      intro k
      induction k with
      | zero =>
          intro _
          have huniv : {ω : Fin n → Bool | ∀ i : Fin n, i.1 < 0 → ω i = x i} = Set.univ := by
            ext ω; simp
          rw [huniv]; simp
      | succ m ih =>
          intro hm1
          have hm : m ≤ n := Nat.le_of_succ_le hm1
          let im : Fin n := ⟨m, hm1⟩
          have hflt : (Finset.univ.filter fun i : Fin n ↦ i.1 < m + 1) =
              insert im (Finset.univ.filter fun i : Fin n ↦ i.1 < m) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, im,
              Fin.ext_iff]
            omega
          rw [hflt, Finset.prod_insert (by simp [im]), ih hm, mul_comm]
          have hpref_set : {ω : Fin n → Bool | ∀ i : Fin n, i.1 < m → ω i = x i} =
              {ω : Fin n → Bool | ∀ (j : Fin n) (_ : j < im), ω j = x j} := by
            ext ω; simp [im, Fin.lt_def]
          have hsucc_set : {ω : Fin n → Bool | ∀ i : Fin n, i.1 < m + 1 → ω i = x i} =
              {ω : Fin n → Bool | (∀ (j : Fin n) (_ : j < im), ω j = x j) ∧ ω im = x im} := by
            ext ω
            simp only [Set.mem_ofPred_eq, im, Fin.lt_def]
            refine ⟨fun h ↦ ⟨fun j hj ↦ h j (lt_trans hj (Nat.lt_succ_self m)),
              h ⟨m, hm1⟩ (Nat.lt_succ_self m)⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
            · have hfin : i = ⟨m, hm1⟩ := Fin.ext heq; rw [hfin]; exact h2
            · exact h1 i hlt
          rw [hpref_set, hsucc_set, condFalseProb_def]
          set S := {ω : Fin n → Bool | ∀ (j : Fin n) (_ : j < im), ω j = x j}
          set S0 := {ω : Fin n → Bool | (∀ (j : Fin n) (_ : j < im), ω j = x j) ∧ ω im = false}
          by_cases hS0 : μ.real S = 0
          · have hsub : μ.real {ω | (∀ (j : Fin n) (_ : j < im), ω j = x j) ∧ ω im = x im} = 0 :=
              le_antisymm (hS0 ▸ measureReal_mono (fun _ h ↦ h.1) (measure_ne_top μ _))
                measureReal_nonneg
            simp [hS0, hsub]
          · simp only [hS0, ↓reduceIte]
            cases hx : x im
            · simp only [↓reduceIte]
              exact mul_div_cancel₀ _ hS0
            · simp only [Bool.true_eq_false, ↓reduceIte]
              have hpart : μ.real S = μ.real S0 +
                  μ.real {ω : Fin n → Bool |
                    (∀ (j : Fin n) (_ : j < im), ω j = x j) ∧ ω im = true} := by
                have hunion : S = S0 ∪
                    {ω : Fin n → Bool |
                      (∀ (j : Fin n) (_ : j < im), ω j = x j) ∧ ω im = true} := by
                  ext ω; simp only [S, S0, Set.mem_ofPred_eq, Set.mem_union]
                  cases ω im <;> simp
                have hdisj : Disjoint S0
                    {ω : Fin n → Bool |
                      (∀ (j : Fin n) (_ : j < im), ω j = x j) ∧ ω im = true} :=
                  Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp [h1.2] at h2
                rw [hunion, measureReal_union hdisj (Set.toFinite _).measurableSet]
              rw [mul_sub, mul_one, mul_div_cancel₀ _ hS0, hpart]
              ring
    have hfin_set : {ω : Fin n → Bool | ∀ i : Fin n, i.1 < n → ω i = x i} = {x} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
      exact ⟨fun h i ↦ h i i.2, fun h i _ ↦ h i⟩
    rw [← hfin_set, ← hprod n le_rfl]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i; simp
  have hmap : ((unitCubeMeasure n).map (seqEncode μ) {x}).toReal = (μ {x}).toReal := by
    rw [Measure.map_apply (measurable_seqEncode μ) (measurableSet_singleton x)]
    exact hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hmap

end SequentialEncoder

/-! ### Exact joint coupling law for $k$-out-of-$m$ and $(k+1)$-out-of-$m$ (Lemma 2.6) -/

section ExchangeCoupling

/-- Number of `true` coordinates of $\omega : \mathrm{Fin}\, n \to \mathrm{Bool}$ strictly
before index $k$. -/
def prefixWeight {n : ℕ} (k : ℕ) (ω : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ ω j = true).card

private theorem prefixWeight_zero {n : ℕ} (ω : Fin n → Bool) : prefixWeight 0 ω = 0 := by
  simp [prefixWeight]

private theorem prefixWeight_succ {n : ℕ} {k : ℕ} (hk : k < n) (ω : Fin n → Bool) :
    prefixWeight (k + 1) ω = prefixWeight k ω + if ω ⟨k, hk⟩ = true then 1 else 0 := by
  have hflt : (Finset.univ.filter fun j : Fin n ↦ j.1 < k + 1 ∧ ω j = true) =
      (if ω ⟨k, hk⟩ = true then {⟨k, hk⟩} else ∅) ∪
        (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ ω j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    split_ifs with hω
    · simp only [Finset.mem_singleton, Fin.ext_iff]
      refine ⟨fun ⟨hj1, hj2⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj1) with heq | hlt
        · exact Or.inl heq
        · exact Or.inr ⟨hlt, hj2⟩
      · rintro (heq | ⟨hlt, hj2⟩)
        · exact ⟨by omega, (Fin.ext heq : j = ⟨k, hk⟩) ▸ hω⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hj2⟩
    · simp only [Finset.notMem_empty, false_or]
      refine ⟨fun ⟨hj1, hj2⟩ ↦ ⟨?_, hj2⟩, fun ⟨hj1, hj2⟩ ↦ ⟨Nat.lt_succ_of_lt hj1, hj2⟩⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj1) with heq | hlt
      · have hjk : j = ⟨k, hk⟩ := Fin.ext heq
        rw [hjk] at hj2
        exact absurd hj2 hω
      · exact hlt
  have hdisj : Disjoint (if ω ⟨k, hk⟩ = true then ({⟨k, hk⟩} : Finset (Fin n)) else ∅)
      (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ ω j = true) := by
    split_ifs with hω
    · refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      rw [Finset.mem_singleton] at hj1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj2
      subst hj1
      exact Nat.lt_irrefl k hj2.1
    · exact Finset.disjoint_empty_left _
  rw [prefixWeight, prefixWeight, hflt, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp [Nat.add_comm]

private theorem prefixWeight_sub_le_of_le {n : ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (ω : Fin n → Bool) : prefixWeight b ω - prefixWeight a ω ≤ b - a := by
  induction b with
  | zero => simp [Nat.eq_zero_of_le_zero hab]
  | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
        have hstep := ih ham (Nat.le_of_lt hb)
        rw [prefixWeight_succ hb]
        split_ifs <;> omega

private theorem prefixWeight_eq_hammingWeight {n : ℕ} (ω : Fin n → Bool) :
    prefixWeight n ω = hammingWeight ω := by
  rw [prefixWeight, hammingWeight_def]
  congr 1; ext j; simp

private theorem prefixWeight_le {n : ℕ} (k : ℕ) (ω : Fin n → Bool) :
    prefixWeight k ω ≤ min k (hammingWeight ω) := by
  refine le_min ?_ ?_
  · have hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ ω j = true) ⊆
        Finset.univ.filter fun j : Fin n ↦ j.1 < k := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
    refine (Finset.card_le_card hsub).trans ?_
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card ≤ k := by
      refine (Finset.card_le_card_of_injOn Fin.val (fun _ h ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range k)
    exact hcard
  · rw [prefixWeight, hammingWeight_def]
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2

private theorem hammingWeight_sub_prefixWeight_le {n : ℕ} {k : ℕ} (hk : k ≤ n)
    (ω : Fin n → Bool) : hammingWeight ω - prefixWeight k ω ≤ n - k := by
  have hdiff : hammingWeight ω - prefixWeight k ω =
      (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1 ∧ ω j = true).card := by
    rw [hammingWeight_def, prefixWeight]
    have hunion : (Finset.univ.filter fun j : Fin n ↦ ω j = true) =
        (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ ω j = true) ∪
          (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1 ∧ ω j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h ↦ (Nat.lt_or_ge j.1 k).imp (fun hj ↦ ⟨hj, h⟩) (fun hj ↦ ⟨hj, h⟩),
        fun h ↦ h.elim And.right And.right⟩
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ ω j = true)
        (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1 ∧ ω j = true) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]; omega
  rw [hdiff]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1 ∧ ω j = true) ⊆
      Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.1 < k) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hj ⊢
    exact Nat.not_lt_of_ge hj.1
  have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
    have heq : (Finset.univ.filter fun j : Fin n ↦ j.1 < k) =
        (Finset.range k).attach.map ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hk⟩,
          fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        Subtype.exists, Finset.mem_range, Fin.ext_iff]
      exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ hm⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    hcard_lt]

private lemma choose_sub_one_div_choose {b a : ℕ} (hb : 1 ≤ b) (hab : a ≤ b) :
    (((b - 1).choose a : ℕ) : ℝ) / ((b.choose a : ℕ) : ℝ) =
      ((b - a : ℕ) : ℝ) / (b : ℝ) := by
  have hnat : b * (b - 1).choose a = (b - a) * b.choose a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [Nat.choose_eq_zero_of_lt (by omega : a - 1 < a)]
    · obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
      cases a with
      | zero => simp
      | succ c =>
          have hch1 := Nat.choose_succ_right_eq n c
          have hch2 : (n + 1).choose (c + 1) * (c + 1) = (n + 1) * n.choose c := by
            calc
              (n + 1).choose (c + 1) * (c + 1)
                = (n.choose c + n.choose (c + 1)) * (c + 1) := by rw [Nat.choose_succ_succ]
              _ = n.choose c * (c + 1) + n.choose (c + 1) * (c + 1) := by ring
              _ = n.choose c * (c + 1) + n.choose c * (n - c) := by rw [hch1]
              _ = n.choose c * ((n - c) + c + 1) := by ring
              _ = (n + 1) * n.choose c := by
                    have hnc : (n - c) + c + 1 = n + 1 := by omega
                    rw [hnc]; ring
          have hsub2 : n + 1 - (c + 1) = n - c := by omega
          rw [hsub2]
          have h1 : (n + 1) * n.choose (c + 1) * (c + 1) =
              (n - c) * (n + 1).choose (c + 1) * (c + 1) := by
            calc
              (n + 1) * n.choose (c + 1) * (c + 1)
                = (n + 1) * (n.choose (c + 1) * (c + 1)) := by ring
              _ = (n + 1) * (n.choose c * (n - c)) := by rw [hch1]
              _ = (n - c) * ((n + 1) * n.choose c) := by ring
              _ = (n - c) * ((n + 1).choose (c + 1) * (c + 1)) := by rw [← hch2]
              _ = (n - c) * (n + 1).choose (c + 1) * (c + 1) := by ring
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos c) h1
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : ((b.choose a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hab).ne'
  rw [div_eq_div_iff hc0 hb0, mul_comm ((b - 1).choose a : ℝ) (b : ℝ)]
  exact_mod_cast hnat

private theorem card_sliceFinset_filter_eqOn {m k : ℕ} (s : Finset (Fin m)) (α : Fin m → Bool) :
    ((sliceFinset (Fin m) k).filter fun ω ↦ ∀ j ∈ s, ω j = α j).card =
      if (s.filter fun j ↦ α j = true).card ≤ k then
        (m - s.card).choose (k - (s.filter fun j ↦ α j = true).card)
      else 0 := by
  classical
  set r := (s.filter fun j ↦ α j = true).card
  by_cases hr : r ≤ k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    have hcard_sdiff : (Finset.univ \ s).card = m - s.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_sdiff, ← Finset.card_powersetCard (k - r) (Finset.univ \ s)]
    refine Finset.card_bij (fun ω _ ↦ (Finset.univ \ s).filter fun j ↦ ω j = true)
      (fun ω hω ↦ ?_) (fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_) (fun t ht ↦ ?_)
    · rcases Finset.mem_filter.mp hω with ⟨hsl, heq⟩
      have hwt := mem_sliceFinset_iff.mp hsl
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      have hpart : (Finset.univ.filter fun j : Fin m ↦ ω j = true) =
          (s.filter fun j ↦ ω j = true) ∪ ((Finset.univ \ s).filter fun j ↦ ω j = true) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (s.filter fun j ↦ ω j = true)
          ((Finset.univ \ s).filter fun j ↦ ω j = true) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hs_eq : (s.filter fun j ↦ ω j = true) = s.filter fun j ↦ α j = true := by
        ext j; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨h.1, heq j h.1 ▸ h.2⟩,
          fun h ↦ ⟨h.1, (heq j h.1).symm ▸ h.2⟩⟩
      rw [hammingWeight_def, hpart, Finset.card_union_of_disjoint hdisj, hs_eq] at hwt
      change r + ((Finset.univ \ s).filter fun j ↦ ω j = true).card = k at hwt
      omega
    · have heq1 := (Finset.mem_filter.mp hω₁).2
      have heq2 := (Finset.mem_filter.mp hω₂).2
      ext j
      by_cases hjs : j ∈ s
      · exact (heq1 j hjs).trans (heq2 j hjs).symm
      · have hjmem : j ∈ (Finset.univ \ s).filter (fun i ↦ ω₁ i = true) ↔
            j ∈ (Finset.univ \ s).filter (fun i ↦ ω₂ i = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, hjs,
          not_false_eq_true] at hjmem
        cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp [h1, h2] at hjmem ⊢
    · rcases Finset.mem_powersetCard.mp ht with ⟨ht_sub, ht_card⟩
      let ω : Fin m → Bool := fun j ↦ if j ∈ s then α j else decide (j ∈ t)
      refine ⟨ω, Finset.mem_filter.mpr ⟨mem_sliceFinset_iff.mpr ?_, fun j hj ↦ by simp [ω, hj]⟩, ?_⟩
      · rw [hammingWeight_def]
        have hpart : (Finset.univ.filter fun j : Fin m ↦ ω j = true) =
            (s.filter fun j ↦ α j = true) ∪ t := by
          ext j
          simp only [ω, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hjs : j ∈ s
          · have hjt : j ∉ t := fun h ↦ (Finset.mem_sdiff.mp (ht_sub h)).2 hjs
            simp [hjs, hjt]
          · simp [hjs]
        have hdisj : Disjoint (s.filter fun j ↦ α j = true) t :=
          Finset.disjoint_left.mpr fun j h1 h2 ↦
            (Finset.mem_sdiff.mp (ht_sub h2)).2 (Finset.mem_filter.mp h1).1
        rw [hpart, Finset.card_union_of_disjoint hdisj, ht_card]
        change r + (k - r) = k; omega
      · ext j
        simp only [ω, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hjs, hω⟩ ↦ ?_, fun hjt ↦ ?_⟩
        · simp only [hjs, ↓reduceIte] at hω; exact decide_eq_true_eq.mp hω
        · have hjs : j ∉ s := (Finset.mem_sdiff.mp (ht_sub hjt)).2
          simp [hjs, hjt]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro ω hsl heq
    have hwt := mem_sliceFinset_iff.mp hsl
    have hsub : (s.filter fun j ↦ α j = true) ⊆ Finset.univ.filter fun j ↦ ω j = true := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (heq j hj.1).symm ▸ hj.2
    have hle : r ≤ hammingWeight ω := (Finset.card_le_card hsub).trans_eq (hammingWeight_def ω).symm
    omega

private theorem condFalseProb_kOutOfEMeasure_eq {m k : ℕ} (hk : k ≤ m) (i : Fin m)
    (α : Fin m → Bool) (hr1 : prefixWeight i.1 α ≤ k)
    (hr2 : k - prefixWeight i.1 α ≤ m - i.1) :
    condFalseProb (kOutOfEMeasure (Fin m) k) i (fun j _ ↦ α j) =
      ((m - i.1 - (k - prefixWeight i.1 α) : ℕ) : ℝ) / ((m - i.1 : ℕ) : ℝ) := by
  classical
  let sLt : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < i.1
  let sLe : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 ≤ i.1
  have hsLt_card : sLt.card = i.1 := by
    have heq : sLt = (Finset.range i.1).attach.map
        ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.2⟩,
          fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext j; simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hx⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hsLe_card : sLe.card = i.1 + 1 := by
    have heq : sLe = insert i sLt := by
      ext j; simp only [sLe, sLt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [heq, Finset.card_insert_of_notMem (by simp [sLt]), hsLt_card]
  have hrLt : (sLt.filter fun j ↦ α j = true).card = prefixWeight i.1 α := by
    rw [prefixWeight]; congr 1; ext j; simp [sLt]
  let α0 : Fin m → Bool := Function.update α i false
  have hrLe : (sLe.filter fun j ↦ α0 j = true).card = prefixWeight i.1 α := by
    rw [prefixWeight]; congr 1; ext j
    simp only [sLe, α0, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp only [hji, ↓reduceIte, and_congr_left_iff]
      intro _; have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega
  have hdenom_set : {ω : Fin m → Bool | ∀ (j : Fin m) (_ : j < i), ω j = α j} =
      {ω : Fin m → Bool | ∀ j ∈ sLt, ω j = α j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sLt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  have hnum_set : {ω : Fin m → Bool | (∀ (j : Fin m) (_ : j < i), ω j = α j) ∧ ω i = false} =
      {ω : Fin m → Bool | ∀ j ∈ sLe, ω j = α0 j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sLe, α0, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.update_apply]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun hall ↦ ⟨fun j hj ↦ ?_, ?_⟩⟩
    · by_cases hji : j = i
      · subst hji; simp [h2]
      · simp only [hji, ↓reduceIte]
        have hlt : j < i := Fin.lt_def.mpr
          (by have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega)
        exact h1 j hlt
    · have hjle : j.1 ≤ i.1 := Nat.le_of_lt (Fin.lt_def.mp hj)
      have hne : j ≠ i := ne_of_lt hj
      simpa [hne] using hall j hjle
    · simpa using hall i le_rfl
  rw [condFalseProb_def, hdenom_set, hnum_set]
  change (if kOutOfEProb (Fin m) k {ω | ∀ j ∈ sLt, ω j = α j} = 0 then 0 else
      kOutOfEProb (Fin m) k {ω | ∀ j ∈ sLe, ω j = α0 j} /
        kOutOfEProb (Fin m) k {ω | ∀ j ∈ sLt, ω j = α j}) = _
  rw [kOutOfEProb_eq_card_filter_div, kOutOfEProb_eq_card_filter_div]
  simp only [Set.mem_ofPred_eq]
  rw [card_sliceFinset_filter_eqOn, card_sliceFinset_filter_eqOn, hsLt_card, hsLe_card, hrLt, hrLe,
    ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h), ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h),
    Fintype.card_fin]
  have hc_pos : 0 < ((m.choose k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hd_pos : 0 < (((m - i.1).choose (k - prefixWeight i.1 α) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hr2)
  have hdenom_ne : (((m - i.1).choose (k - prefixWeight i.1 α) : ℕ) : ℝ) /
      ((m.choose k : ℕ) : ℝ) ≠ 0 := div_ne_zero hd_pos.ne' hc_pos.ne'
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdenom_ne), div_div_div_cancel_right₀ hc_pos.ne',
    show m - (i.1 + 1) = (m - i.1) - 1 by omega]
  exact choose_sub_one_div_choose (by omega) hr2

private theorem exists_unique_diff_of_le_of_hammingWeight_succ {m k : ℕ} {α β : Fin m → Bool}
    (hα : hammingWeight α = k) (hβ : hammingWeight β = k + 1) (hle : α ≤ β) :
    ∃ i₀ : Fin m, α i₀ = false ∧ β i₀ = true ∧ ∀ i : Fin m, i ≠ i₀ → β i = α i := by
  let sα := Finset.univ.filter fun i : Fin m ↦ α i = true
  let sβ := Finset.univ.filter fun i : Fin m ↦ β i = true
  have hsub : sα ⊆ sβ := by
    intro i hi; simp only [sα, sβ, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact Bool.eq_true_of_true_le (hi ▸ hle i)
  have hcard1 : (sβ \ sα).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    change hammingWeight β - hammingWeight α = 1; omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨i₀, hi₀⟩
  have hmem : i₀ ∈ sβ \ sα := hi₀ ▸ Finset.mem_singleton_self i₀
  simp only [Finset.mem_sdiff, sα, sβ, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  refine ⟨i₀, Bool.eq_false_iff.mpr hmem.2, hmem.1, fun i hne ↦ ?_⟩
  have hnmem : i ∉ sβ \ sα := by rw [hi₀, Finset.mem_singleton]; exact hne
  simp only [Finset.mem_sdiff, sα, sβ, Finset.mem_filter, Finset.mem_univ, true_and] at hnmem
  have hle_i := hle i
  cases hαi : α i <;> cases hβi : β i
  · rfl
  · exfalso; apply hnmem; simp [hαi, hβi]
  · rw [hαi, hβi] at hle_i; exact absurd hle_i (by decide : ¬(true ≤ false))
  · rfl

/-- **Lemma 2.6 (`\label{exch-rule1}`, Eq. 21 `\label{cases-ex-r1}`)**: exact joint distribution of
$(F^{P_{k,m}}({\bf U}), F^{P_{k+1,m}}({\bf U}))$ under ${\bf U} \sim \mathrm{Unif}([0, 1]^m)$. -/
theorem map_seqEncode_kOutOfE_pair {m k : ℕ} (hm : 1 ≤ m) (_hk1 : 1 ≤ k) (hk2 : k ≤ m - 1)
    (α β : Fin m → Bool) :
    (unitCubeMeasure m).real
        {u | seqEncode (kOutOfEMeasure (Fin m) k) u = α ∧
          seqEncode (kOutOfEMeasure (Fin m) (k + 1)) u = β} =
      if hammingWeight α = k ∧ hammingWeight β = k + 1 ∧ α ≤ β then
        (1 / ((m - k : ℕ) : ℝ)) * kOutOfEProb (Fin m) k {α}
      else 0 := by
  classical
  let μk := kOutOfEMeasure (Fin m) k
  let μk1 := kOutOfEMeasure (Fin m) (k + 1)
  have hk_le : k ≤ Fintype.card (Fin m) := by simp; omega
  have hk1_le : k + 1 ≤ Fintype.card (Fin m) := by simp; omega
  let _ := isProbabilityMeasure_kOutOfEMeasure hk_le
  let _ := isProbabilityMeasure_kOutOfEMeasure hk1_le
  by_cases hα : hammingWeight α = k
  · by_cases hβ : hammingWeight β = k + 1
    · have hp_eq : ∀ i : Fin m,
          condFalseProb μk i (fun j _ ↦ α j) =
            ((m - i.1 - (k - prefixWeight i.1 α) : ℕ) : ℝ) / ((m - i.1 : ℕ) : ℝ) := fun i ↦
        condFalseProb_kOutOfEMeasure_eq (by omega) i α
          ((prefixWeight_le i.1 α).trans (hα ▸ min_le_right _ _))
          (hα ▸ hammingWeight_sub_prefixWeight_le i.2.le α)
      have hq_eq : ∀ i : Fin m,
          condFalseProb μk1 i (fun j _ ↦ β j) =
            ((m - i.1 - (k + 1 - prefixWeight i.1 β) : ℕ) : ℝ) / ((m - i.1 : ℕ) : ℝ) := fun i ↦
        condFalseProb_kOutOfEMeasure_eq (by omega) i β
          ((prefixWeight_le i.1 β).trans (hβ ▸ min_le_right _ _))
          (hβ ▸ hammingWeight_sub_prefixWeight_le i.2.le β)
      let Iα : Fin m → Set ℝ := fun i ↦
        if α i = false then
          Set.Iio (condFalseProb μk i (fun j _ ↦ α j))
        else
          Set.Ici (condFalseProb μk i (fun j _ ↦ α j))
      let Jβ : Fin m → Set ℝ := fun i ↦
        if β i = false then
          Set.Iio (condFalseProb μk1 i (fun j _ ↦ β j))
        else
          Set.Ici (condFalseProb μk1 i (fun j _ ↦ β j))
      have hbox : {u : Fin m → ℝ | seqEncode μk u = α ∧ seqEncode μk1 u = β} =
          Set.univ.pi fun i : Fin m ↦ Iα i ∩ Jβ i := by
        ext u
        simp only [Set.mem_ofPred_eq, seqEncode_eq_iff_forall_mem, Set.mem_pi, Set.mem_univ,
          forall_true_left, Set.mem_inter_iff, Iα, Jβ]
        exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
      by_cases hle : α ≤ β
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hα, hβ, hle⟩ h), hbox, unitCubeMeasure_real_pi]
        rcases exists_unique_diff_of_le_of_hammingWeight_succ hα hβ hle with ⟨i₀, hα0, hβ0, hother⟩
        have hpw_i0_le : prefixWeight i₀.1 α ≤ i₀.1 :=
          (prefixWeight_le i₀.1 α).trans (min_le_left _ _)
        have hpw_i0_le_k : prefixWeight i₀.1 α ≤ k :=
          (prefixWeight_le i₀.1 α).trans (hα ▸ min_le_right _ _)
        have hrem_i0 : k - prefixWeight i₀.1 α ≤ m - i₀.1 :=
          hα ▸ hammingWeight_sub_prefixWeight_le i₀.2.le α
        have hpw_lt : ∀ i : Fin m, i.1 ≤ i₀.1 → prefixWeight i.1 β = prefixWeight i.1 α := by
          intro i hi
          rw [prefixWeight, prefixWeight]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
          intro hji
          have hne : j ≠ i₀ := fun h ↦ by subst h; omega
          rw [hother j hne]
        have hpw_gt : ∀ i : Fin m, i₀.1 < i.1 → prefixWeight i.1 β = prefixWeight i.1 α + 1 := by
          intro i hi
          have hfltβ : (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1 ∧ β j = true) =
              insert i₀ (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1 ∧ α j = true) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hji : j = i₀
            · subst hji; simp [hi, hβ0, hα0]
            · simp [hji, hother j hji]
          rw [prefixWeight, prefixWeight, hfltβ, Finset.card_insert_of_notMem (by simp [hα0])]
        have hlen : ∀ i : Fin m,
            (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Iα i ∩ Jβ i) =
              ((if i = i₀ then 1
                else if α i = true then k - prefixWeight i.1 α
                else if i.1 < i₀.1 then m - i.1 - (k + 1 - prefixWeight i.1 α)
                else m - i.1 - (k - prefixWeight i.1 α) : ℕ) : ℝ) / ((m - i.1 : ℕ) : ℝ) := by
          intro i
          by_cases hio : i = i₀
          · rw [hio]
            have hp0 := condFalseProb_nonneg μk i₀ (fun j _ ↦ α j)
            have hp1 := condFalseProb_le_one μk i₀ (fun j _ ↦ α j)
            have hq0 := condFalseProb_nonneg μk1 i₀ (fun j _ ↦ β j)
            have hp_i := hp_eq i₀
            have hq_i := hq_eq i₀
            rw [hpw_lt i₀ le_rfl] at hq_i
            have hq_le_p : condFalseProb μk1 i₀ (fun j _ ↦ β j) ≤
                condFalseProb μk i₀ (fun j _ ↦ α j) := by
              rw [hp_i, hq_i]
              gcongr
              omega
            have hinter_i0 : Iα i₀ ∩ Jβ i₀ =
                Set.Ico (condFalseProb μk1 i₀ (fun j _ ↦ β j))
                  (condFalseProb μk i₀ (fun j _ ↦ α j)) := by
              ext x; simp only [Iα, Jβ, hα0, hβ0, ↓reduceIte, Bool.true_eq_false,
                Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, Set.mem_Ico]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
            rw [hinter_i0, unitInterval_real_Ico hq0 hq_le_p hp1, hp_i, hq_i,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            have hrem_lt : k - prefixWeight i₀.1 α < m - i₀.1 := by
              have hle_b := hβ ▸ hammingWeight_sub_prefixWeight_le i₀.2.le β
              rw [hpw_lt i₀ le_rfl] at hle_b; omega
            have hnum_sub : ((m - i₀.1 - (k - prefixWeight i₀.1 α) : ℕ) : ℝ) -
                ((m - i₀.1 - (k + 1 - prefixWeight i₀.1 α) : ℕ) : ℝ) = 1 := by
              have hnat : (m - i₀.1 - (k - prefixWeight i₀.1 α)) -
                  (m - i₀.1 - (k + 1 - prefixWeight i₀.1 α)) = 1 := by omega
              have hle_nat : m - i₀.1 - (k + 1 - prefixWeight i₀.1 α) ≤
                  m - i₀.1 - (k - prefixWeight i₀.1 α) := by omega
              have hcast : ((m - i₀.1 - (k - prefixWeight i₀.1 α) -
                  (m - i₀.1 - (k + 1 - prefixWeight i₀.1 α)) : ℕ) : ℝ) = (1 : ℕ) :=
                congrArg Nat.cast hnat
              rwa [Nat.cast_sub hle_nat, Nat.cast_one] at hcast
            rw [← sub_div, hnum_sub]; norm_num
          · have hp0 := condFalseProb_nonneg μk i (fun j _ ↦ α j)
            have hp1 := condFalseProb_le_one μk i (fun j _ ↦ α j)
            have hq0 := condFalseProb_nonneg μk1 i (fun j _ ↦ β j)
            have hq1 := condFalseProb_le_one μk1 i (fun j _ ↦ β j)
            have hr_le_k : prefixWeight i.1 α ≤ k :=
              (prefixWeight_le i.1 α).trans (hα ▸ min_le_right _ _)
            have hrem_le : k - prefixWeight i.1 α ≤ m - i.1 :=
              hα ▸ hammingWeight_sub_prefixWeight_le i.2.le α
            simp only [hio, ↓reduceIte]
            have hαβ : β i = α i := hother i hio
            rcases lt_or_gt_of_ne (fun h : i.1 = i₀.1 ↦ hio (Fin.ext h)) with hlt | hgt
            · have hq_i := hq_eq i
              rw [hpw_lt i hlt.le] at hq_i
              have hq_le_p : condFalseProb μk1 i (fun j _ ↦ β j) ≤
                  condFalseProb μk i (fun j _ ↦ α j) := by
                rw [hp_eq i, hq_i]; gcongr; omega
              cases hαi : α i
              · have hinter : Iα i ∩ Jβ i = Set.Iio (condFalseProb μk1 i (fun j _ ↦ β j)) := by
                  ext x; simp only [Iα, Jβ, hαβ, hαi, ↓reduceIte, Set.mem_inter_iff, Set.mem_Iio]
                  exact ⟨And.right, fun h ↦ ⟨lt_of_lt_of_le h hq_le_p, h⟩⟩
                rw [hinter, unitInterval_real_Iio hq0 hq1, hq_i]
                simp only [Bool.false_eq_true, ↓reduceIte, hlt]
              · have hinter : Iα i ∩ Jβ i = Set.Ici (condFalseProb μk i (fun j _ ↦ α j)) := by
                  ext x; simp only [Iα, Jβ, hαβ, hαi, Bool.true_eq_false, ↓reduceIte,
                    Set.mem_inter_iff, Set.mem_Ici]
                  exact ⟨And.left, fun h ↦ ⟨h, hq_le_p.trans h⟩⟩
                rw [hinter, unitInterval_real_Ici hp0 hp1, hp_eq i]
                simp only [↓reduceIte]
                have hd_ne : ((m - i.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                rw [one_sub_div hd_ne]; congr 1
                have hnat : m - i.1 - (m - i.1 - (k - prefixWeight i.1 α)) =
                    k - prefixWeight i.1 α := by omega
                have hcast : ((m - i.1 - (m - i.1 - (k - prefixWeight i.1 α)) : ℕ) : ℝ) =
                    ((k - prefixWeight i.1 α : ℕ) : ℝ) := congrArg Nat.cast hnat
                rwa [Nat.cast_sub (Nat.sub_le _ _)] at hcast
            · have hq_eq_p : condFalseProb μk1 i (fun j _ ↦ β j) =
                  condFalseProb μk i (fun j _ ↦ α j) := by
                rw [hq_eq i, hp_eq i, hpw_gt i hgt]
                congr 2; omega
              have hnot_lt : ¬(i.1 < i₀.1) := not_lt.mpr hgt.le
              cases hαi : α i
              · have hinter : Iα i ∩ Jβ i = Set.Iio (condFalseProb μk i (fun j _ ↦ α j)) := by
                  ext x; simp [Iα, Jβ, hαβ, hαi, hq_eq_p]
                rw [hinter, unitInterval_real_Iio hp0 hp1, hp_eq i]
                simp only [Bool.false_eq_true, ↓reduceIte, hnot_lt]
              · have hinter : Iα i ∩ Jβ i = Set.Ici (condFalseProb μk i (fun j _ ↦ α j)) := by
                  ext x; simp [Iα, Jβ, hαβ, hαi, hq_eq_p]
                rw [hinter, unitInterval_real_Ici hp0 hp1, hp_eq i]
                simp only [↓reduceIte]
                have hd_ne : ((m - i.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                rw [one_sub_div hd_ne]; congr 1
                have hnat : m - i.1 - (m - i.1 - (k - prefixWeight i.1 α)) =
                    k - prefixWeight i.1 α := by omega
                have hcast : ((m - i.1 - (m - i.1 - (k - prefixWeight i.1 α)) : ℕ) : ℝ) =
                    ((k - prefixWeight i.1 α : ℕ) : ℝ) := congrArg Nat.cast hnat
                rwa [Nat.cast_sub (Nat.sub_le _ _)] at hcast
        simp_rw [hlen, Finset.prod_div_distrib]
        have hnum_ind : ∀ s ≤ m,
            (∏ i : Fin m with i.1 < s,
              if i = i₀ then 1
              else if α i = true then k - prefixWeight i.1 α
              else if i.1 < i₀.1 then m - i.1 - (k + 1 - prefixWeight i.1 α)
              else m - i.1 - (k - prefixWeight i.1 α)) =
              (∏ j ∈ Finset.range (prefixWeight s α), (k - j)) *
                (∏ j ∈ Finset.range (if s ≤ i₀.1 then s - prefixWeight s α
                  else s - prefixWeight s α - 1), (m - k - 1 - j)) := by
          intro s
          induction s with
          | zero =>
              intro _
              simp [prefixWeight_zero]
          | succ s ih =>
              intro hs1
              have hs : s ≤ m := Nat.le_of_lt hs1
              let is : Fin m := ⟨s, hs1⟩
              have his_val : is.1 = s := rfl
              have hflt : (Finset.univ.filter fun i : Fin m ↦ i.1 < s + 1) =
                  insert is (Finset.univ.filter fun i : Fin m ↦ i.1 < s) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  is, Fin.ext_iff]
                exact Nat.lt_succ_iff_lt_or_eq.trans or_comm
              rw [hflt, Finset.prod_insert (by simp [is]), ih hs, prefixWeight_succ hs1]
              have hs_pw : prefixWeight s α ≤ s :=
                (prefixWeight_le s α).trans (min_le_left _ _)
              have hk_pw : prefixWeight s α ≤ k :=
                (prefixWeight_le s α).trans (hα ▸ min_le_right _ _)
              have hrem_s : k - prefixWeight s α ≤ m - s :=
                hα ▸ hammingWeight_sub_prefixWeight_le hs α
              have hz_le : s - prefixWeight s α ≤ m - k := by omega
              by_cases h_is_i0 : is = i₀
              · have hα_is : α ⟨s, hs1⟩ = false := (h_is_i0 ▸ hα0 : α is = false)
                have hs_eq : s = i₀.1 := congrArg Fin.val h_is_i0
                have h1 : s ≤ i₀.1 := hs_eq.le
                have h2 : ¬(s + 1 ≤ i₀.1) := by omega
                simp only [h_is_i0, ↓reduceIte, one_mul, hα_is, Bool.false_eq_true, add_zero,
                  h1, h2]
                have hr_eq : s - prefixWeight s α = s + 1 - prefixWeight s α - 1 := by omega
                rw [hr_eq]
              · have hs_ne : s ≠ i₀.1 := fun h ↦ h_is_i0 (Fin.ext h)
                simp only [h_is_i0, ↓reduceIte]
                cases hα_is : α is
                · have h_le_iff : s + 1 ≤ i₀.1 ↔ s ≤ i₀.1 := by omega
                  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, h_le_iff]
                  by_cases hs_lt : s < i₀.1
                  · have hs_le : s ≤ i₀.1 := hs_lt.le
                    have hle_b : k + 1 - prefixWeight i₀.1 α ≤ m - i₀.1 := by
                      have h := hβ ▸ hammingWeight_sub_prefixWeight_le i₀.2.le β
                      rwa [hpw_lt i₀ le_rfl] at h
                    have hi0_lt : i₀.1 < m := i₀.2
                    have hz_i0_le : i₀.1 - prefixWeight i₀.1 α ≤ m - k - 1 := by omega
                    have hsucc_s : prefixWeight (s + 1) α = prefixWeight s α := by
                      rw [prefixWeight_succ hs1 α, hα_is]; simp
                    have hstep := prefixWeight_sub_le_of_le (Nat.succ_le_of_lt hs_lt) i₀.2.le α
                    rw [hsucc_s] at hstep
                    have hz_lt : s - prefixWeight s α < m - k - 1 := by omega
                    have hsucc_eq : s + 1 - prefixWeight s α = (s - prefixWeight s α) + 1 := by
                      omega
                    simp only [hs_le, ↓reduceIte, hsucc_eq, Finset.prod_range_succ, his_val, hs_lt]
                    have hterm : m - s - (k + 1 - prefixWeight s α) =
                        m - k - 1 - (s - prefixWeight s α) := by omega
                    change (m - s - (k + 1 - prefixWeight s α)) * _ = _
                    rw [hterm]; ring
                  · have hnot_le : ¬(s ≤ i₀.1) := by omega
                    have hsucc_i0 : prefixWeight (i₀.1 + 1) α = prefixWeight i₀.1 α := by
                      rw [prefixWeight_succ i₀.2, hα0]; simp
                    have hstep := prefixWeight_sub_le_of_le (Nat.succ_le_of_lt (not_le.mp hnot_le))
                      hs α
                    rw [hsucc_i0] at hstep
                    have hpos : 1 ≤ s - prefixWeight s α := by omega
                    have hsucc_eq : s + 1 - prefixWeight s α - 1 =
                        (s - prefixWeight s α - 1) + 1 := by omega
                    simp only [hnot_le, ↓reduceIte, hsucc_eq, Finset.prod_range_succ, his_val,
                      hs_lt]
                    have hterm : m - s - (k - prefixWeight s α) =
                        m - k - 1 - (s - prefixWeight s α - 1) := by omega
                    change (m - s - (k - prefixWeight s α)) * _ = _
                    rw [hterm]; ring
                · have h_le_iff : s + 1 ≤ i₀.1 ↔ s ≤ i₀.1 := by omega
                  simp only [↓reduceIte, Finset.prod_range_succ, h_le_iff]
                  have hsub_eq : s + 1 - (prefixWeight s α + 1) = s - prefixWeight s α := by omega
                  simp only [hsub_eq]; ring
        have hden_ind : ∀ s ≤ m,
            (∏ i : Fin m with i.1 < s, (m - i.1)) = ∏ j ∈ Finset.range s, (m - j) := by
          intro s
          induction s with
          | zero => intro _; simp
          | succ s ih =>
              intro hs1
              let is : Fin m := ⟨s, hs1⟩
              have hflt : (Finset.univ.filter fun i : Fin m ↦ i.1 < s + 1) =
                  insert is (Finset.univ.filter fun i : Fin m ↦ i.1 < s) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  is, Fin.ext_iff]; omega
              rw [hflt, Finset.prod_insert (by simp [is]), ih (Nat.le_of_lt hs1),
                Finset.prod_range_succ, mul_comm]
        have hfact_id : ∀ n : ℕ, (∏ j ∈ Finset.range n, (n - j)) = n.factorial := by
          intro n
          induction n with
          | zero => simp
          | succ d ih =>
              have hshift : (∏ j ∈ Finset.range (d + 1), (d + 1 - j)) =
                  (d + 1) * ∏ j ∈ Finset.range d, (d - j) := by
                rw [Finset.prod_range_succ', mul_comm]
                simp
              rw [hshift, ih, Nat.factorial_succ]
        have hnum_m := hnum_ind m le_rfl
        have hden_m := hden_ind m le_rfl
        have hflt_all : (Finset.univ.filter fun i : Fin m ↦ i.1 < m) = Finset.univ := by
          ext i; simp
        rw [hflt_all, prefixWeight_eq_hammingWeight, hα,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr i₀.2)),
          hfact_id k, hfact_id (m - k - 1)] at hnum_m
        rw [hflt_all, hfact_id m] at hden_m
        have hnum_real : (∏ i : Fin m,
            ((if i = i₀ then 1
              else if α i = true then k - prefixWeight i.1 α
              else if i.1 < i₀.1 then m - i.1 - (k + 1 - prefixWeight i.1 α)
              else m - i.1 - (k - prefixWeight i.1 α) : ℕ) : ℝ)) =
            ((k.factorial * (m - k - 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast hnum_m
        have hden_real : (∏ i : Fin m, ((m - i.1 : ℕ) : ℝ)) = (m.factorial : ℝ) := by
          exact_mod_cast hden_m
        rw [hnum_real, hden_real, kOutOfEProb_singleton (by simp; omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd hα h), Fintype.card_fin]
        have hchoose_fact : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
            (m.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)
        have hmk_fact : ((m - k).factorial : ℝ) =
            ((m - k : ℕ) : ℝ) * ((m - k - 1).factorial : ℝ) := by
          obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
          rw [hd, show d + 1 - 1 = d by omega, Nat.factorial_succ]
          push_cast; ring
        have hmk_ne : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hmk1f_ne : ((m - k - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hch_ne : (m.choose k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ m)).ne'
        rw [← hchoose_fact, hmk_fact]
        push_cast
        field_simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hle)]
        have hemp : {u : Fin m → ℝ | seqEncode μk u = α ∧ seqEncode μk1 u = β} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
          rw [hbox] at hu
          have hD_ne : (Finset.univ.filter fun i : Fin m ↦ α i ≠ β i).Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
            exact hle fun i ↦ by
              have heq := Classical.not_not.mp (h (Finset.mem_univ i)); simp [heq]
          let i₁ := (Finset.univ.filter fun i : Fin m ↦ α i ≠ β i).min' hD_ne
          have hi₁_ne : α i₁ ≠ β i₁ :=
            (Finset.mem_filter.mp (Finset.min'_mem _ hD_ne)).2
          have hlt_i₁ : ∀ j : Fin m, j < i₁ → α j = β j := by
            intro j hj
            by_contra hne
            have hle_min := Finset.min'_le (Finset.univ.filter fun i : Fin m ↦ α i ≠ β i) j
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            exact not_le_of_gt hj hle_min
          have hpw₁ : prefixWeight i₁.1 β = prefixWeight i₁.1 α := by
            rw [prefixWeight, prefixWeight]; congr 1; ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
            intro hj; rw [hlt_i₁ j (Fin.lt_def.mpr hj)]
          have hq1_le_p1 : condFalseProb μk1 i₁ (fun j _ ↦ β j) ≤
              condFalseProb μk i₁ (fun j _ ↦ α j) := by
            rw [hq_eq i₁, hp_eq i₁, hpw₁]; gcongr; omega
          have hu_i₁ := hu i₁ (Set.mem_univ _)
          by_cases hα1 : α i₁ = true
          · have hβ1 : β i₁ = false := by cases h : β i₁ <;> simp [hα1, h] at hi₁_ne ⊢
            simp only [Iα, Jβ, hα1, hβ1, Bool.true_eq_false, ↓reduceIte,
              Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio] at hu_i₁
            exact not_lt_of_ge (hq1_le_p1.trans hu_i₁.1) hu_i₁.2
          · have hα1f : α i₁ = false := Bool.eq_false_iff.mpr hα1
            have hβ1t : β i₁ = true := by cases h : β i₁ <;> simp [hα1f, h] at hi₁_ne ⊢
            have hD2_ne : (Finset.univ.filter fun i : Fin m ↦ i₁ < i ∧ α i ≠ β i).Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
              apply hle; intro i
              rcases lt_trichotomy i i₁ with hlt | rfl | hgt
              · simp [hlt_i₁ i hlt]
              · simp [hα1f, hβ1t]
              · have heq : α i = β i := by
                  by_contra hne
                  exact h (Finset.mem_univ i) ⟨hgt, hne⟩
                simp [heq]
            let i₂ := (Finset.univ.filter fun i : Fin m ↦ i₁ < i ∧ α i ≠ β i).min' hD2_ne
            have hi₂_mem := Finset.mem_filter.mp (Finset.min'_mem _ hD2_ne)
            have hi₁_lt_i₂ : i₁ < i₂ := hi₂_mem.2.1
            have hi₂_ne : α i₂ ≠ β i₂ := hi₂_mem.2.2
            have hpw₂ : prefixWeight i₂.1 β = prefixWeight i₂.1 α + 1 := by
              have hfltβ : (Finset.univ.filter fun j : Fin m ↦ j.1 < i₂.1 ∧ β j = true) =
                  insert i₁ (Finset.univ.filter fun j : Fin m ↦ j.1 < i₂.1 ∧ α j = true) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                rcases lt_trichotomy j i₁ with hlt | rfl | hgt
                · have hne : j ≠ i₁ := ne_of_lt hlt
                  simp [hne, hlt_i₁ j hlt]
                · simp [hi₁_lt_i₂, hβ1t, hα1f]
                · have hne : j ≠ i₁ := ne_of_gt hgt
                  by_cases hji₂ : j < i₂
                  · have heq : α j = β j := by
                      by_contra hne_val
                      exact not_le_of_gt hji₂ (Finset.min'_le _ j
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt, hne_val⟩))
                    simp [hne, heq]
                  · simp [hne, hji₂]
              rw [prefixWeight, prefixWeight, hfltβ, Finset.card_insert_of_notMem (by simp [hα1f])]
            have hq2_eq_p2 : condFalseProb μk1 i₂ (fun j _ ↦ β j) =
                condFalseProb μk i₂ (fun j _ ↦ α j) := by
              rw [hq_eq i₂, hp_eq i₂, hpw₂]; congr 2; omega
            have hu_i₂ := hu i₂ (Set.mem_univ _)
            cases hα2 : α i₂ <;> cases hβ2 : β i₂
            · exact hi₂_ne (hα2.trans hβ2.symm)
            · simp only [Iα, Jβ, hα2, hβ2, ↓reduceIte, Bool.true_eq_false,
                Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, hq2_eq_p2] at hu_i₂
              exact not_lt_of_ge hu_i₂.2 hu_i₂.1
            · simp only [Iα, Jβ, hα2, hβ2, ↓reduceIte, Bool.true_eq_false,
                Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, hq2_eq_p2] at hu_i₂
              exact not_lt_of_ge hu_i₂.1 hu_i₂.2
            · exact hi₂_ne (hα2.trans hβ2.symm)
        rw [hemp]; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hβ)]
      have hle_sub : (unitCubeMeasure m).real
          {u | seqEncode μk u = α ∧ seqEncode μk1 u = β} ≤
          (unitCubeMeasure m).real {u | seqEncode μk1 u = β} :=
        measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
      have hzero : (unitCubeMeasure m).real {u | seqEncode μk1 u = β} = 0 := by
        have hmap : ((unitCubeMeasure m).map (seqEncode μk1)).real {β} =
            (unitCubeMeasure m).real {u | seqEncode μk1 u = β} := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply (measurable_seqEncode μk1) (measurableSet_singleton β)]
          rfl
        rw [← hmap, map_seqEncode_unitCubeMeasure μk1]
        change kOutOfEProb (Fin m) (k + 1) {β} = 0
        rw [kOutOfEProb_singleton hk1_le, ite_eq_right_iff.mpr (fun h ↦ absurd h hβ)]
      exact le_antisymm (hzero ▸ hle_sub) measureReal_nonneg
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hα)]
    have hle_sub : (unitCubeMeasure m).real
        {u | seqEncode μk u = α ∧ seqEncode μk1 u = β} ≤
        (unitCubeMeasure m).real {u | seqEncode μk u = α} :=
      measureReal_mono (fun _ h ↦ h.1) (measure_ne_top _ _)
    have hzero : (unitCubeMeasure m).real {u | seqEncode μk u = α} = 0 := by
      have hmap : ((unitCubeMeasure m).map (seqEncode μk)).real {α} =
          (unitCubeMeasure m).real {u | seqEncode μk u = α} := by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply (measurable_seqEncode μk) (measurableSet_singleton α)]
        rfl
      rw [← hmap, map_seqEncode_unitCubeMeasure μk]
      change kOutOfEProb (Fin m) k {α} = 0
      rw [kOutOfEProb_singleton hk_le, ite_eq_right_iff.mpr (fun h ↦ absurd h hα)]
    exact le_antisymm (hzero ▸ hle_sub) measureReal_nonneg

/-- Under the coupling of Lemma 2.6 on `Fin m` ($1 \le k \le m - 1$), the probability that
$F^{P_{k,m}}({\bf U})_{m-1} = \mathrm{false}$ and $F^{P_{k+1,m}}({\bf U})_{m-1} = \mathrm{true}$
equals $1 / m$. -/
theorem prob_seqEncode_pair_last_false_true {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k)
    (hk2 : k ≤ m - 1) :
    (unitCubeMeasure m).real
        {u | seqEncode (kOutOfEMeasure (Fin m) k) u ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
               false ∧
             seqEncode (kOutOfEMeasure (Fin m) (k + 1)) u ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
               true} =
      1 / (m : ℝ) := by
  classical
  let _ : Fintype (Fin m → Bool) := Fintype.ofFinite (Fin m → Bool)
  let μk := kOutOfEMeasure (Fin m) k
  let μk1 := kOutOfEMeasure (Fin m) (k + 1)
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  let pairSet : (Fin m → Bool) × (Fin m → Bool) → Set (Fin m → ℝ) := fun p ↦
    {u | seqEncode μk u = p.1 ∧ seqEncode μk1 u = p.2}
  let allPairs : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter fun p ↦ p.1 lastIdx = false ∧ p.2 lastIdx = true
  let validPairs : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter fun p ↦
      hammingWeight p.1 = k ∧ hammingWeight p.2 = k + 1 ∧ p.1 ≤ p.2 ∧
        p.1 lastIdx = false ∧ p.2 lastIdx = true
  have hunion : {u : Fin m → ℝ | seqEncode μk u lastIdx = false ∧ seqEncode μk1 u lastIdx = true} =
      ⋃ p ∈ allPairs, pairSet p := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, allPairs, Finset.mem_filter, Finset.mem_univ,
      true_and, pairSet]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨(seqEncode μk u, seqEncode μk1 u), ⟨h0, h1⟩, rfl, rfl⟩,
      fun ⟨p, ⟨h0, h1⟩, hu1, hu2⟩ ↦ ⟨hu1 ▸ h0, hu2 ▸ h1⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑allPairs) pairSet := fun p _ q _ hpq ↦
    Set.disjoint_left.mpr fun u hu1 hu2 ↦
      hpq (Prod.ext (hu1.1.symm.trans hu2.1) (hu1.2.symm.trans hu2.2))
  have hmeas : ∀ p ∈ allPairs, MeasurableSet (pairSet p) := fun p _ ↦
    (measurableSet_seqEncode_eq μk p.1).inter (measurableSet_seqEncode_eq μk1 p.2)
  rw [hunion, measureReal_biUnion_finset hdisj hmeas (fun _ _ ↦ measure_ne_top _ _)]
  have hsub_sum : ∑ p ∈ allPairs, (unitCubeMeasure m).real (pairSet p) =
      ∑ p ∈ validPairs, (unitCubeMeasure m).real (pairSet p) := by
    refine (Finset.sum_subset (fun p hp ↦ ?_) (fun p hpall hpv ↦ ?_)).symm
    · simp only [validPairs, allPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.2.2.1, hp.2.2.2.2⟩
    · have hnot : ¬(hammingWeight p.1 = k ∧ hammingWeight p.2 = k + 1 ∧ p.1 ≤ p.2) := by
        intro h
        apply hpv
        simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        have hall := Finset.mem_filter.mp hpall
        exact ⟨h.1, h.2.1, h.2.2, hall.2.1, hall.2.2⟩
      have hzero := map_seqEncode_kOutOfE_pair hm hk1 hk2 p.1 p.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hzero
      exact hzero
  rw [hsub_sum]
  let S : Finset (Fin m → Bool) := (sliceFinset (Fin m) k).filter fun α ↦ α lastIdx = false
  have hinv : ∀ p ∈ validPairs, (p.1, flipSite p.1 lastIdx) = p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, h1, h2, hle, hp0, hp1⟩
    rcases exists_unique_diff_of_le_of_hammingWeight_succ h1 h2 hle with
      ⟨i₀, hα0, hβ0, hother⟩
    have hi₀_eq : i₀ = lastIdx := by
      by_contra hne
      have heq := hother lastIdx (Ne.symm hne)
      simp [hp0, hp1] at heq
    subst hi₀_eq
    ext i
    · rfl
    · dsimp only
      by_cases hi : i = lastIdx
      · subst hi; simp [hp0, hp1]
      · rw [flipSite_of_ne _ hi, hother i hi]
  have hsum_eq : ∑ p ∈ validPairs, (unitCubeMeasure m).real (pairSet p) =
      ∑ α ∈ S, (unitCubeMeasure m).real (pairSet (α, flipSite α lastIdx)) := by
    refine Finset.sum_nbij' (fun p ↦ p.1) (fun α ↦ (α, flipSite α lastIdx))
      (fun p hp ↦ ?_) (fun α hα ↦ ?_) hinv (fun _ _ ↦ rfl) (fun p hp ↦ by rw [hinv p hp])
    · rcases Finset.mem_filter.mp hp with ⟨_, h1, _, _, h0, _⟩
      simp [S, h1, h0]
    · rcases Finset.mem_filter.mp hα with ⟨hsl, hα0⟩
      have hα_wt := mem_sliceFinset_iff.mp hsl
      simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hα_wt, by rw [hammingWeight_flipSite_of_eq_false hα0, hα_wt],
        le_flipSite_of_eq_false hα0, hα0, by simp [hα0]⟩
  rw [hsum_eq]
  have hterm : ∀ α ∈ S,
      (unitCubeMeasure m).real (pairSet (α, flipSite α lastIdx)) =
        (1 / ((m - k : ℕ) : ℝ)) * (1 / ((m.choose k : ℕ) : ℝ)) := by
    intro α hα
    rcases Finset.mem_filter.mp hα with ⟨hsl, hα0⟩
    have hα_wt := mem_sliceFinset_iff.mp hsl
    have hβ_wt : hammingWeight (flipSite α lastIdx) = k + 1 := by
      rw [hammingWeight_flipSite_of_eq_false hα0, hα_wt]
    have hle : α ≤ flipSite α lastIdx := le_flipSite_of_eq_false hα0
    have hpair := map_seqEncode_kOutOfE_pair hm hk1 hk2 α (flipSite α lastIdx)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hα_wt, hβ_wt, hle⟩ h),
      kOutOfEProb_singleton (by simp; omega), ite_eq_left_iff.mpr (fun h ↦ absurd hα_wt h),
      Fintype.card_fin] at hpair
    exact hpair
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hS_card : S.card = (m - 1).choose k := by
    have hfilt : S = (sliceFinset (Fin m) k).filter fun α ↦
        ∀ j ∈ ({lastIdx} : Finset (Fin m)), α j = (fun _ : Fin m ↦ false) j := by
      ext α; simp [S]
    rw [hfilt, card_sliceFinset_filter_eqOn]
    simp
  rw [hS_card]
  have hbin := choose_sub_one_div_choose hm (by omega : k ≤ m)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk_ne : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : ((m.choose k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ m)).ne'
  rw [div_eq_div_iff hch_ne hm_ne] at hbin
  refine eq_one_div_of_mul_eq_one_left ?_
  calc
    ((m - 1).choose k : ℝ) * (1 / ((m - k : ℕ) : ℝ) * (1 / (m.choose k : ℝ))) * (m : ℝ)
      = (((m - 1).choose k : ℝ) * (m : ℝ)) / (((m - k : ℕ) : ℝ) * (m.choose k : ℝ)) := by ring
    _ = (((m - k : ℕ) : ℝ) * (m.choose k : ℝ)) / (((m - k : ℕ) : ℝ) * (m.choose k : ℝ)) := by
          rw [hbin]
    _ = 1 := div_self (mul_ne_zero hmk_ne hch_ne)

end ExchangeCoupling

end Papers.arxiv_2210_16100

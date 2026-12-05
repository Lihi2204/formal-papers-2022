module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F Rousse, M Carlsson, M Ogren, B Kalischer
   Wellander, "The role of super-spreaders in modeling of SARS-CoV-2", arXiv:2212.04545 (v1),
   https://arxiv.org/abs/2212.04545, DOI: https://doi.org/10.1016/j.idm.2022.10.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04545.OffDiagonal

/-!
# `L²` Convergence of Centered Contact Intensity `p(t) - (γ R₀) i(t)`

This module proves `pIntensityCenteredDiff_sq_integral_tendsto_zero`, showing that the
second moment `𝔼[(p(t) - (γ R₀) i(t))²]` vanishes as `N → ∞` for any offspring
distribution `ν` with finite variance.

All declarations are confined to `namespace Papers.arxiv_2212_04545`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2212_04545

private def insertNthEquivCM {n : ℕ} (k : Fin (n + 1)) :
    (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.insertNth (α := fun _ ↦ ℕ) k p.1 p.2
  invFun x := (x k, fun i ↦ x (k.succAbove i))
  left_inv p := by
    ext
    · exact Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k p.1 p.2
    · next i => exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k p.1 p.2 i
  right_inv x := by
    ext m
    refine Fin.succAboveCases k ?_ ?_ m
    · exact Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k (x k) _
    · intro i
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k (x k) _ i

private lemma summable_fin_prod_cm (n : ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf : Summable f) :
    Summable (fun y : Fin n → ℕ ↦ ∏ m : Fin n, f (y m)) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    have h0 : (fun y : Fin 0 → ℕ ↦ ∏ m : Fin 0, f (y m)) = fun _ ↦ 1 := by ext y; simp
    rw [h0]
    exact hasSum_single (0 : Fin 0 → ℕ) (fun y hy ↦ absurd (Subsingleton.elim y 0) hy)
  | succ n ih =>
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun y ↦ (y 0, Fin.tail y)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun y ↦ Fin.cons_self_tail y
        right_inv := fun ⟨a, z⟩ ↦ by ext i <;> simp }
    have hcongr : (fun p : ℕ × (Fin n → ℕ) ↦ ∏ m : Fin (n + 1), f (e.symm p m)) =
        (fun p : ℕ × (Fin n → ℕ) ↦ f p.1 * ∏ m : Fin n, f (p.2 m)) := by
      ext ⟨a, z⟩
      exact Fin.prod_univ_succ (fun m : Fin (n + 1) ↦ f (Fin.cons (α := fun _ ↦ ℕ) a z m))
    have hprod : Summable (fun p : ℕ × (Fin n → ℕ) ↦ f p.1 * ∏ m : Fin n, f (p.2 m)) :=
      Summable.mul_of_nonneg hf ih hf0 (fun z ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _)
    rw [← hcongr] at hprod
    exact (e.symm.summable_iff).mp hprod

private lemma summable_iidPMF_mul_coord_sq {M : ℕ} {ν : PMF ℕ}
    (hν : HasFiniteOffspringVariance ν) (k : Fin M) :
    Summable (fun x : Fin M → ℕ ↦
      (iidPMF M ν x).toReal * ((x k : ℝ) - offspringMean ν) ^ 2) := by
  cases M with
  | zero => exact Fin.elim0 k
  | succ n =>
    set R₀ := offspringMean ν
    have hm := hν.summable_mean
    have h1 : Summable (fun a : ℕ ↦ (ν a).toReal) :=
      ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
    have hsum_var : Summable (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - R₀) ^ 2) := by
      have hsq : (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - R₀) ^ 2) =
          (fun a : ℕ ↦ (a : ℝ) ^ 2 * (ν a).toReal - 2 * R₀ * ((a : ℝ) * (ν a).toReal) +
            R₀ ^ 2 * (ν a).toReal) := by ext a; ring
      rw [hsq]; exact (hν.sub (hm.mul_left (2 * R₀))).add (h1.mul_left (R₀ ^ 2))
    have hrest : Summable (fun y : Fin n → ℕ ↦ ∏ i : Fin n, (ν (y i)).toReal) :=
      summable_fin_prod_cm n (fun a ↦ (ν a).toReal) (fun _ ↦ ENNReal.toReal_nonneg) h1
    have hprod : Summable (fun p : ℕ × (Fin n → ℕ) ↦
        ((ν p.1).toReal * ((p.1 : ℝ) - R₀) ^ 2) * (∏ i : Fin n, (ν (p.2 i)).toReal)) :=
      Summable.mul_of_nonneg hsum_var hrest (fun _ ↦ by positivity)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    have hcongr : (fun p : ℕ × (Fin n → ℕ) ↦
        (iidPMF (n + 1) ν (insertNthEquivCM k p)).toReal *
          ((insertNthEquivCM k p k : ℝ) - R₀) ^ 2) =
        (fun p : ℕ × (Fin n → ℕ) ↦
          ((ν p.1).toReal * ((p.1 : ℝ) - R₀) ^ 2) * (∏ i : Fin n, (ν (p.2 i)).toReal)) := by
      ext ⟨a, y⟩
      change (iidPMF (n + 1) ν (Fin.insertNth (α := fun _ ↦ ℕ) k a y)).toReal *
        ((Fin.insertNth (α := fun _ ↦ ℕ) k a y k : ℝ) - R₀) ^ 2 = _
      rw [iidPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ k,
        Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k a y]
      have hsub : (∏ i : Fin n,
          (ν (Fin.insertNth (α := fun _ ↦ ℕ) k a y (k.succAbove i))).toReal) =
          ∏ i : Fin n, (ν (y i)).toReal :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k a y i]
      rw [hsub]; ring
    rw [← hcongr] at hprod
    exact ((insertNthEquivCM k).summable_iff).mp hprod

private lemma summable_iidPMF_mul_two_abs {M : ℕ} {ν : PMF ℕ}
    (hν : HasFiniteOffspringVariance ν) (j k : Fin M) :
    Summable (fun x : Fin M → ℕ ↦
      (iidPMF M ν x).toReal * |(x j : ℝ) - offspringMean ν| * |(x k : ℝ) - offspringMean ν|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    ((summable_iidPMF_mul_coord_sq hν j).add (summable_iidPMF_mul_coord_sq hν k))
  set a : ℝ := |(x j : ℝ) - offspringMean ν|
  set b : ℝ := |(x k : ℝ) - offspringMean ν|
  have hab : a * b ≤ ((x j : ℝ) - offspringMean ν) ^ 2 + ((x k : ℝ) - offspringMean ν) ^ 2 := by
    have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    have hab0 : 0 ≤ a * b := by positivity
    have ha2 : a ^ 2 = ((x j : ℝ) - offspringMean ν) ^ 2 := sq_abs _
    have hb2 : b ^ 2 = ((x k : ℝ) - offspringMean ν) ^ 2 := sq_abs _
    nlinarith
  calc
    (iidPMF M ν x).toReal * a * b = (iidPMF M ν x).toReal * (a * b) := by ring
    _ ≤ (iidPMF M ν x).toReal *
          (((x j : ℝ) - offspringMean ν) ^ 2 + ((x k : ℝ) - offspringMean ν) ^ 2) :=
        mul_le_mul_of_nonneg_left hab ENNReal.toReal_nonneg
    _ = (iidPMF M ν x).toReal * ((x j : ℝ) - offspringMean ν) ^ 2 +
          (iidPMF M ν x).toReal * ((x k : ℝ) - offspringMean ν) ^ 2 := by ring

private lemma tsum_iidPMF_two_coord_mul_of_nonneg {M : ℕ} {ν : PMF ℕ} {j k : Fin M} (hjk : j ≠ k)
    {g₁ g₂ : ℕ → ℝ} (hg₁0 : ∀ a, 0 ≤ g₁ a) (hg₂0 : ∀ a, 0 ≤ g₂ a)
    (hg₁ : Summable (fun a : ℕ ↦ (ν a).toReal * g₁ a))
    (hg₂ : Summable (fun a : ℕ ↦ (ν a).toReal * g₂ a)) :
    ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * g₁ (x j) * g₂ (x k) =
      (∑' a : ℕ, (ν a).toReal * g₁ a) * (∑' a : ℕ, (ν a).toReal * g₂ a) := by
  cases M with
  | zero => exact Fin.elim0 j
  | succ n =>
    cases n with
    | zero => exact absurd (Fin.ext (by omega : j.val = k.val)) hjk
    | succ m =>
      obtain ⟨k', hk'⟩ : ∃ k' : Fin (m + 1), j.succAbove k' = k :=
        Fin.succAboveCases j (fun h : j ≠ j ↦ absurd rfl h)
          (fun i (_ : j ≠ j.succAbove i) ↦
            (⟨i, rfl⟩ : ∃ k' : Fin (m + 1), j.succAbove k' = j.succAbove i))
          k hjk
      have h1 : Summable (fun a : ℕ ↦ (ν a).toReal) :=
        ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
      have hsum1 : ∑' a : ℕ, (ν a).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
      have hprod_1 : ∀ n : ℕ, (∑' y : Fin n → ℕ, ∏ i : Fin n, (ν (y i)).toReal) = 1 := by
        intro n
        induction n with
        | zero =>
          have h0 : (fun y : Fin 0 → ℕ ↦ ∏ i : Fin 0, (ν (y i)).toReal) = fun _ ↦ 1 := by
            ext y; simp
          rw [h0, tsum_fintype]
          simp
        | succ n ih =>
          let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
            { toFun := fun p ↦ Fin.cons p.1 p.2
              invFun := fun y ↦ (y 0, Fin.tail y)
              left_inv := fun ⟨a, z⟩ ↦ by ext i <;> simp
              right_inv := fun y ↦ Fin.cons_self_tail y }
          rw [← e.tsum_eq]
          have hcongr : (fun p : ℕ × (Fin n → ℕ) ↦ ∏ i : Fin (n + 1), (ν (e p i)).toReal) =
              fun p ↦ (ν p.1).toReal * ∏ i : Fin n, (ν (p.2 i)).toReal := by
            ext ⟨a, z⟩
            exact Fin.prod_univ_succ
              (fun m : Fin (n + 1) ↦ (ν (Fin.cons (α := fun _ ↦ ℕ) a z m)).toReal)
          rw [hcongr]
          have hrest_n := summable_fin_prod_cm n (fun a ↦ (ν a).toReal)
            (fun _ ↦ ENNReal.toReal_nonneg) h1
          have hp := Summable.mul_of_nonneg h1 hrest_n (fun _ ↦ ENNReal.toReal_nonneg)
            (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          rw [← h1.tsum_mul_tsum hrest_n hp, hsum1, ih, one_mul]
      -- Evaluate `∑' y : Fin (m + 1) → ℕ, (∏ i, (ν (y i)).toReal) * g₂ (y k')`
      let f₂ : (Fin (m + 1) → ℕ) → ℝ := fun y ↦ (∏ i : Fin (m + 1), (ν (y i)).toReal) * g₂ (y k')
      have hf₂_sum_and_val : Summable f₂ ∧ ∑' y, f₂ y = ∑' a : ℕ, (ν a).toReal * g₂ a := by
        have hcongr2 : (fun q : ℕ × (Fin m → ℕ) ↦ f₂ (insertNthEquivCM k' q)) =
            fun q ↦ ((ν q.1).toReal * g₂ q.1) * ∏ i : Fin m, (ν (q.2 i)).toReal := by
          ext ⟨b, z⟩
          dsimp only [f₂]
          change (∏ i : Fin (m + 1), (ν (Fin.insertNth (α := fun _ ↦ ℕ) k' b z i)).toReal) *
            g₂ (Fin.insertNth (α := fun _ ↦ ℕ) k' b z k') = _
          rw [Fin.prod_univ_succAbove _ k', Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k' b z]
          have hsub : (∏ i : Fin m,
              (ν (Fin.insertNth (α := fun _ ↦ ℕ) k' b z (k'.succAbove i))).toReal) =
              ∏ i : Fin m, (ν (z i)).toReal :=
            Finset.prod_congr rfl fun i _ ↦ by
              rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k' b z i]
          rw [hsub]; ring
        have hrest_m := summable_fin_prod_cm m (fun a ↦ (ν a).toReal)
          (fun _ ↦ ENNReal.toReal_nonneg) h1
        have hp2 := Summable.mul_of_nonneg hg₂ hrest_m
          (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg₂0 a))
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        have hp2' : Summable (fun q : ℕ × (Fin m → ℕ) ↦ f₂ (insertNthEquivCM k' q)) := by
          rw [hcongr2]; exact hp2
        refine ⟨((insertNthEquivCM k').summable_iff).mp hp2', ?_⟩
        rw [← (insertNthEquivCM k').tsum_eq, hcongr2,
          ← hg₂.tsum_mul_tsum hrest_m hp2, hprod_1 m, mul_one]
      -- Now split `Fin (m + 2) → ℕ` at `j`
      have hcongr1 : (fun p : ℕ × (Fin (m + 1) → ℕ) ↦
          (iidPMF (m + 2) ν (insertNthEquivCM j p)).toReal *
            g₁ (insertNthEquivCM j p j) * g₂ (insertNthEquivCM j p k)) =
          fun p ↦ ((ν p.1).toReal * g₁ p.1) * f₂ p.2 := by
        ext ⟨a, y⟩
        dsimp only [f₂]
        change (iidPMF (m + 2) ν (Fin.insertNth (α := fun _ ↦ ℕ) j a y)).toReal *
          g₁ (Fin.insertNth (α := fun _ ↦ ℕ) j a y j) *
          g₂ (Fin.insertNth (α := fun _ ↦ ℕ) j a y k) = _
        rw [iidPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ j,
          Fin.insertNth_apply_same (α := fun _ ↦ ℕ) j a y, ← hk',
          Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) j a y k']
        have hsub : (∏ i : Fin (m + 1),
            (ν (Fin.insertNth (α := fun _ ↦ ℕ) j a y (j.succAbove i))).toReal) =
            ∏ i : Fin (m + 1), (ν (y i)).toReal :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) j a y i]
        rw [hsub]; ring
      have hp1 := Summable.mul_of_nonneg hg₁ hf₂_sum_and_val.1
        (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg₁0 a))
        (fun y ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (hg₂0 _))
      rw [← (insertNthEquivCM j).tsum_eq, hcongr1,
        ← hg₁.tsum_mul_tsum hf₂_sum_and_val.1 hp1, hf₂_sum_and_val.2]

private lemma integrable_of_pmf_summable {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ℝ) (hf : Summable (fun a ↦ (p a).toReal * ‖f a‖)) :
    Integrable f p.toMeasure := by
  have hμ : p.toMeasure = Measure.sum (fun a ↦ p a • Measure.dirac a) := by
    rw [← p.toMeasure.sum_smul_dirac]
    congr 1; ext a
    rw [p.toMeasure_apply_singleton a (measurableSet_singleton a)]
  rw [hμ]
  exact integrable_sum_dirac (fun _ ↦ PMF.apply_ne_top _ _) hf

private lemma integral_pmf_eq_tsum {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ℝ) (hf : Integrable f p.toMeasure) :
    ∫ a, f a ∂p.toMeasure = ∑' a, (p a).toReal * f a := by
  rw [integral_countable hf]
  congr 1; ext a
  simp [Measure.real, PMF.toMeasure_apply_singleton, smul_eq_mul]

@[expose] public section

/-- Integrability of `(p(t) - (γ R₀) i(t))²` under `abmMeasure` when `ν` has finite variance. -/
theorem pIntensityCenteredDiff_sq_integrable
    {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {γ σ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (N T t : ℕ) :
    Integrable
      (fun ω : ABMSampleSpace (N + 1) T ↦
        (pIntensityCenteredDiff (N + 1) γ ε (offspringMean ν) ω t) ^ 2)
      (abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1) := by
  set M := N + 1
  set R₀ := offspringMean ν
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.succ_pos N
  let pM := abmTrajectoryPMF M T ν σ γ hσ0 hσ1 hγ0 hγ1
  have hsq_le : ∀ ω : ABMSampleSpace M T,
      (pIntensityCenteredDiff M γ ε R₀ ω t) ^ 2 ≤
        γ ^ 2 * ((Finset.univ.sum fun k : Fin M ↦ ((ω.1 k : ℝ) - R₀) ^ 2) / (M : ℝ)) := by
    intro ω
    rw [pIntensityCenteredDiff_def,
      pIntensityCenteredDiff_eq_sum (by omega : 1 ≤ M) γ ε R₀ ω.1 (extendSteps ω.2) t,
      mul_pow, div_pow]
    have hcs :
        (∑ k : Fin M, ((ω.1 k : ℝ) - R₀) *
          (if abmState M γ ε ω.1 (extendSteps ω.2) t k = .I then (1 : ℝ) else 0)) ^ 2 ≤
        (M : ℝ) * ∑ k : Fin M, ((ω.1 k : ℝ) - R₀) ^ 2 := by
      calc
        (∑ k : Fin M, ((ω.1 k : ℝ) - R₀) *
            (if abmState M γ ε ω.1 (extendSteps ω.2) t k = .I then (1 : ℝ) else 0)) ^ 2
          ≤ (∑ _k : Fin M, (1 : ℝ) ^ 2) *
              (∑ k : Fin M, (((ω.1 k : ℝ) - R₀) *
                (if abmState M γ ε ω.1 (extendSteps ω.2) t k = .I then (1 : ℝ) else 0)) ^ 2) := by
            simpa only [one_mul] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M ↦ (1 : ℝ))
                (fun k : Fin M ↦ ((ω.1 k : ℝ) - R₀) *
                  (if abmState M γ ε ω.1 (extendSteps ω.2) t k = .I then (1 : ℝ) else 0))
        _ ≤ (M : ℝ) * ∑ k : Fin M, ((ω.1 k : ℝ) - R₀) ^ 2 := by
            simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hMpos.le
            split_ifs <;> simp [sq_nonneg]
    calc
      γ ^ 2 / (M : ℝ) ^ 2 * _ ≤
          γ ^ 2 / (M : ℝ) ^ 2 * ((M : ℝ) * ∑ k : Fin M, ((ω.1 k : ℝ) - R₀) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = γ ^ 2 * ((∑ k : Fin M, ((ω.1 k : ℝ) - R₀) ^ 2) / (M : ℝ)) := by
        field_simp [hMpos.ne']
  have hdom_summ : Summable (fun ω : ABMSampleSpace M T ↦
      (pM ω).toReal * (γ ^ 2 * ((∑ k : Fin M, ((ω.1 k : ℝ) - R₀) ^ 2) / (M : ℝ)))) := by
    have hrew : (fun ω : ABMSampleSpace M T ↦
        (pM ω).toReal * (γ ^ 2 * ((∑ k : Fin M, ((ω.1 k : ℝ) - R₀) ^ 2) / (M : ℝ)))) =
        fun ω ↦ (γ ^ 2 / (M : ℝ)) * ∑ k : Fin M, (pM ω).toReal * ((ω.1 k : ℝ) - R₀) ^ 2 := by
      ext ω
      simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hrew]
    refine Summable.mul_left _ (summable_sum fun k _ ↦ ?_)
    have hslice : ∀ s : Fin T → StepData M,
        Summable (fun x : Fin M → ℕ ↦ (pM (x, s)).toReal * ((x k : ℝ) - R₀) ^ 2) := by
      intro s
      have heq : (fun x : Fin M → ℕ ↦ (pM (x, s)).toReal * ((x k : ℝ) - R₀) ^ 2) =
          fun x ↦ (iidPMF T (stepPMF M σ γ hσ0 hσ1 hγ0 hγ1) s).toReal *
            ((iidPMF M ν x).toReal * ((x k : ℝ) - R₀) ^ 2) := by
        ext x; dsimp only [pM]; rw [abmTrajectoryPMF_apply, ENNReal.toReal_mul]; ring
      rw [heq]; exact (summable_iidPMF_mul_coord_sq hν k).mul_left _
    have hs_prod : ∀ s : Fin T → StepData M,
        Summable (fun ω : ABMSampleSpace M T ↦
          if ω.2 = s then (pM ω).toReal * ((ω.1 k : ℝ) - R₀) ^ 2 else 0) := by
      intro s
      let es : (Fin M → ℕ) → ABMSampleSpace M T := fun x ↦ (x, s)
      have hes : Function.Injective es := fun _ _ h ↦ (Prod.ext_iff.mp h).1
      rw [← hes.summable_iff (fun ω hω ↦ by
        simp only [es, Set.mem_range, not_exists] at hω
        have hsne : ω.2 ≠ s := fun heq ↦ hω ω.1 (Prod.ext rfl heq.symm)
        simp [hsne])]
      have hcomp : ((fun ω : ABMSampleSpace M T ↦
          if ω.2 = s then (pM ω).toReal * ((ω.1 k : ℝ) - R₀) ^ 2 else 0) ∘ es) =
          fun x : Fin M → ℕ ↦ (pM (x, s)).toReal * ((x k : ℝ) - R₀) ^ 2 := by
        ext x; simp [es]
      rw [hcomp]
      exact hslice s
    have hsum_all := summable_sum (s := (Finset.univ : Finset (Fin T → StepData M)))
      (fun s _ ↦ hs_prod s)
    refine hsum_all.congr fun ω ↦ ?_
    simp
  refine integrable_of_pmf_summable pM _ ?_
  refine Summable.of_norm_bounded hdom_summ (fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_abs]
  rw [abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hsq_le ω) ENNReal.toReal_nonneg

/-- Second moment of `p(t) - (γ R₀) i(t)` vanishes as `N → ∞` for any offspring distribution `ν`
with finite variance (`Proposition p1` `L²` convergence). -/
theorem pIntensityCenteredDiff_sq_integral_tendsto_zero
    {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {γ σ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (T t : ℕ) :
    Tendsto (fun N : ℕ ↦
        ∫ ω : ABMSampleSpace (N + 1) T,
          (pIntensityCenteredDiff (N + 1) γ ε (offspringMean ν) ω t) ^ 2
          ∂(abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1))
      atTop (𝓝 0) := by
  set R₀ := offspringMean ν
  set V := offspringVariance ν
  have hm := hν.summable_mean
  have h1 : Summable (fun a : ℕ ↦ (ν a).toReal) :=
    ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum1 : ∑' a : ℕ, (ν a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
  have hR0 : 0 ≤ R₀ :=
    tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hYabs : Summable (fun a : ℕ ↦ (ν a).toReal * |(a : ℝ) - R₀|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_)
      (hm.add (h1.mul_left |R₀|))
    have habs : |(a : ℝ) - R₀| ≤ (a : ℝ) + |R₀| := by simpa using abs_sub_le (a : ℝ) 0 R₀
    calc
      (ν a).toReal * |(a : ℝ) - R₀| ≤ (ν a).toReal * ((a : ℝ) + |R₀|) :=
        mul_le_mul_of_nonneg_left habs ENNReal.toReal_nonneg
      _ = (a : ℝ) * (ν a).toReal + |R₀| * (ν a).toReal := by ring
  set M₁ : ℝ := ∑' a : ℕ, (ν a).toReal * |(a : ℝ) - R₀|
  have hM₁ : 0 ≤ M₁ := tsum_nonneg fun _ ↦ by positivity
  -- Tail `∑' a, (ν a).toReal * (if √√(N + 1) < |a - R₀| then |a - R₀| else 0) → 0`
  have htail_lim : Tendsto (fun N : ℕ ↦
      ∑' a : ℕ, (ν a).toReal *
        (if Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|
          then |(a : ℝ) - R₀| else 0))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hcomp := tendsto_tsum_compl_atTop_zero (fun a : ℕ ↦ (ν a).toReal * |(a : ℝ) - R₀|)
    rw [Metric.tendsto_atTop] at hcomp
    obtain ⟨S, hS⟩ := hcomp η hη
    let B : ℝ := ∑ a ∈ S, ((a : ℝ) + |R₀| + 1)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B ^ 4)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hS_sub :
        {a : ℕ | Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|} ⊆
          (S : Set ℕ)ᶜ := by
      intro a ha
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe] at ha ⊢
      intro haS
      have ha_le : |(a : ℝ) - R₀| ≤ B := by
        have h1' : |(a : ℝ) - R₀| ≤ (a : ℝ) + |R₀| + 1 := by
          have := abs_sub_le (a : ℝ) 0 R₀
          simp only [sub_zero, zero_sub, abs_neg, Nat.abs_cast] at this
          linarith
        exact h1'.trans
          (Finset.single_le_sum (f := fun b : ℕ ↦ (b : ℝ) + |R₀| + 1) (fun b _ ↦ by positivity) haS)
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun b _ ↦ by positivity
      have hNgt : (B ^ 2) ^ 2 < ((N + 1 : ℕ) : ℝ) := by
        have hNle : (N₀ : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ N + 1)
        nlinarith
      have hsqrt1 : B ^ 2 < Real.sqrt ((N + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (sq_nonneg B)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hNgt
      have hsqrt2 : B < Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
        rw [← Real.sqrt_sq hB0]
        exact Real.sqrt_lt_sqrt (sq_nonneg B) hsqrt1
      linarith
    have hle_compl :
        (∑' a : ℕ, (ν a).toReal *
          (if Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|
            then |(a : ℝ) - R₀| else 0)) ≤
        ∑' a : ↥(S : Set ℕ)ᶜ, (ν a.1).toReal * |(a.1 : ℝ) - R₀| := by
      have hrew :
          (∑' a : ↥(S : Set ℕ)ᶜ, (ν a.1).toReal * |(a.1 : ℝ) - R₀|) =
          ∑' a : ℕ, if a ∈ (S : Set ℕ)ᶜ then (ν a).toReal * |(a : ℝ) - R₀| else 0 := by
        rw [tsum_subtype (S : Set ℕ)ᶜ (fun a ↦ (ν a).toReal * |(a : ℝ) - R₀|)]
        congr 1 with a
        exact Set.indicator_apply _ _ a
      have hsum_lhs : Summable (fun a : ℕ ↦
          (ν a).toReal *
            (if Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|
              then |(a : ℝ) - R₀| else 0)) :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun a ↦ by
            split_ifs
            · exact le_rfl
            · exact mul_le_mul_of_nonneg_left (abs_nonneg _) ENNReal.toReal_nonneg) hYabs
      have hsum_rhs : Summable (fun a : ℕ ↦
          if a ∈ (S : Set ℕ)ᶜ then (ν a).toReal * |(a : ℝ) - R₀| else 0) :=
        Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun a ↦ by
            split_ifs
            · exact le_rfl
            · positivity) hYabs
      rw [hrew]
      refine hsum_lhs.tsum_le_tsum (fun a ↦ ?_) hsum_rhs
      by_cases ha : Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|
      · rw [ite_eq_left ha, ite_eq_left (hS_sub ha)]
      · rw [ite_eq_right ha, mul_zero]
        split_ifs <;> positivity
    have hS_lt := hS S subset_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hS_lt
    have hlhs_nn : 0 ≤ ∑' a : ℕ, (ν a).toReal *
        (if Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|
          then |(a : ℝ) - R₀| else 0) :=
      tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlhs_nn]
    exact hle_compl.trans_lt hS_lt
  -- Bound the integral at each `M = N + 1`
  have hbound : ∀ N : ℕ,
      (∫ ω : ABMSampleSpace (N + 1) T,
        (pIntensityCenteredDiff (N + 1) γ ε R₀ ω t) ^ 2
        ∂(abmMeasure (N + 1) T ν σ γ hσ0 hσ1 hγ0 hγ1)) ≤
      γ ^ 2 * (V / ((N + 1 : ℕ) : ℝ) +
        2 * M₁ * (∑' a : ℕ, (ν a).toReal *
          (if Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|
            then |(a : ℝ) - R₀| else 0)) +
        ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) /
          Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
    intro N
    set M := N + 1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_pos N)
    let μM := abmMeasure M T ν σ γ hσ0 hσ1 hγ0 hγ1
    let pM := abmTrajectoryPMF M T ν σ γ hσ0 hσ1 hγ0 hγ1
    have hV0 : 0 ≤ V := hν.variance_nonneg
    have hvar_eq : ∑' a : ℕ, (ν a).toReal * ((a : ℝ) - R₀) ^ 2 = V := by
      have hsq : (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - R₀) ^ 2) =
          (fun a : ℕ ↦ (a : ℝ) ^ 2 * (ν a).toReal - 2 * R₀ * ((a : ℝ) * (ν a).toReal) +
            R₀ ^ 2 * (ν a).toReal) := by ext a; ring
      rw [hsq, Summable.tsum_add (hν.sub (hm.mul_left (2 * R₀))) (h1.mul_left (R₀ ^ 2)),
        Summable.tsum_sub hν (hm.mul_left (2 * R₀)), tsum_mul_left, tsum_mul_left, hsum1]
      dsimp only [V, R₀]
      rw [offspringVariance_def, offspringSecondMoment_def, offspringMean_def]; ring
    have hsum_var : Summable (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - R₀) ^ 2) := by
      have hsq : (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - R₀) ^ 2) =
          (fun a : ℕ ↦ (a : ℝ) ^ 2 * (ν a).toReal - 2 * R₀ * ((a : ℝ) * (ν a).toReal) +
            R₀ ^ 2 * (ν a).toReal) := by ext a; ring
      rw [hsq]; exact (hν.sub (hm.mul_left (2 * R₀))).add (h1.mul_left (R₀ ^ 2))
    have hsum_var_abs : Summable (fun a : ℕ ↦ (ν a).toReal * |((a : ℝ) - R₀) ^ 2|) :=
      hsum_var.congr fun a ↦ by rw [abs_of_nonneg (sq_nonneg _)]
    have hint_diff : Integrable (fun ω : ABMSampleSpace M T ↦
        (pIntensityCenteredDiff M γ ε R₀ ω t) ^ 2) μM :=
      pIntensityCenteredDiff_sq_integrable hν hγ0 hγ1 hσ0 hσ1 N T t
    have hsumm_diff : Summable (fun ω : ABMSampleSpace M T ↦
        (pM ω).toReal * (pIntensityCenteredDiff M γ ε R₀ ω t) ^ 2) := by
      have hμ : μM = Measure.sum (fun ω ↦ pM ω • Measure.dirac ω) := by
        rw [← μM.sum_smul_dirac]
        congr 1; ext ω
        dsimp only [μM, pM]
        rw [abmMeasure_def, pM.toMeasure_apply_singleton ω (measurableSet_singleton ω)]
      rw [hμ] at hint_diff
      have h1' := (integrable_sum_dirac_iff (fun _ ↦ PMF.apply_ne_top _ _)).mp hint_diff
      refine h1'.congr fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (∫ ω : ABMSampleSpace M T,
        (pIntensityCenteredDiff M γ ε R₀ ω t) ^ 2 ∂pM.toMeasure) ≤ _
    rw [integral_pmf_eq_tsum pM _ hint_diff]
    -- Expand double sum over `j, k : Fin M` for each fixed `steps : Fin T → StepData M`
    have hsplit_prod :
        (∑' ω : ABMSampleSpace M T,
          (pM ω).toReal * (pIntensityCenteredDiff M γ ε R₀ ω t) ^ 2) =
        ∑ steps : Fin T → StepData M,
          (iidPMF T (stepPMF M σ γ hσ0 hσ1 hγ0 hγ1) steps).toReal *
            (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal *
              (pIntensityCenteredDiff M γ ε R₀ (x, steps) t) ^ 2) := by
      rw [← (Equiv.prodComm (Fin T → StepData M) (Fin M → ℕ)).tsum_eq]
      have hfun_comm : (fun p : (Fin T → StepData M) × (Fin M → ℕ) ↦
          (pM (Equiv.prodComm (Fin T → StepData M) (Fin M → ℕ) p)).toReal *
            (pIntensityCenteredDiff M γ ε R₀
              (Equiv.prodComm (Fin T → StepData M) (Fin M → ℕ) p) t) ^ 2) =
          fun p ↦ (pM (p.2, p.1)).toReal * (pIntensityCenteredDiff M γ ε R₀ (p.2, p.1) t) ^ 2 :=
        rfl
      have hsumm_comm : Summable (fun p : (Fin T → StepData M) × (Fin M → ℕ) ↦
          (pM (p.2, p.1)).toReal * (pIntensityCenteredDiff M γ ε R₀ (p.2, p.1) t) ^ 2) :=
        (Equiv.prodComm (Fin T → StepData M) (Fin M → ℕ)).summable_iff.mpr hsumm_diff
      have hsumm_slice : ∀ b : Fin T → StepData M,
          Summable (fun c : Fin M → ℕ ↦
            (pM ((b, c).2, (b, c).1)).toReal *
              (pIntensityCenteredDiff M γ ε R₀ ((b, c).2, (b, c).1) t) ^ 2) := by
        intro b
        let eb : (Fin M → ℕ) → ABMSampleSpace M T := fun c ↦ (c, b)
        have heb : Function.Injective eb := fun _ _ h ↦ (Prod.ext_iff.mp h).1
        exact hsumm_diff.comp_injective heb
      rw [hfun_comm, Summable.tsum_prod' hsumm_comm hsumm_slice]
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro s _
      rw [← tsum_mul_left]
      congr 1; ext x
      dsimp only [pM]
      rw [abmTrajectoryPMF_apply, ENNReal.toReal_mul]
      ring
    rw [hsplit_prod]
    have hsteps_sum1 :
        ∑ steps : Fin T → StepData M,
          (iidPMF T (stepPMF M σ γ hσ0 hσ1 hγ0 hγ1) steps).toReal = 1 := by
      have ht := (iidPMF T (stepPMF M σ γ hσ0 hσ1 hγ0 hγ1)).tsum_coe
      rw [tsum_fintype] at ht
      have h2 := congrArg ENNReal.toReal ht
      rw [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
      exact h2
    -- Bound the inner `x`-integral for each fixed `steps`
    have hinner_bound : ∀ steps : Fin T → StepData M,
        (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal *
          (pIntensityCenteredDiff M γ ε R₀ (x, steps) t) ^ 2) ≤
        γ ^ 2 * (V / (M : ℝ) +
          2 * M₁ * (∑' a : ℕ, (ν a).toReal *
            (if Real.sqrt (Real.sqrt (M : ℝ)) < |(a : ℝ) - R₀|
              then |(a : ℝ) - R₀| else 0)) +
          ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) / Real.sqrt (M : ℝ)) := by
      intro steps
      let A : (Fin M → ℕ) → Fin M → ℝ := fun x m ↦
        if abmState M γ ε x (extendSteps steps) t m = .I then 1 else 0
      have hA_bound : ∀ x m, |A x m| ≤ 1 := fun x m ↦ by dsimp [A]; split_ifs <;> norm_num
      have hterm_rew : ∀ x : Fin M → ℕ,
          (iidPMF M ν x).toReal * (pIntensityCenteredDiff M γ ε R₀ (x, steps) t) ^ 2 =
          (γ ^ 2 / (M : ℝ) ^ 2) *
            ∑ j : Fin M, ∑ k : Fin M,
              (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * (A x j * A x k) := by
        intro x
        rw [pIntensityCenteredDiff_def,
          pIntensityCenteredDiff_eq_sum (by omega : 1 ≤ M) γ ε R₀ x (extendSteps steps) t,
          mul_pow, div_pow, sq (∑ k : Fin M, _), Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        dsimp only [A]
        ring
      -- Summability of each `(j, k)` term
      have hsumm_jk : ∀ (j k : Fin M),
          Summable (fun x : Fin M → ℕ ↦
            (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * (A x j * A x k)) := by
        intro j k
        by_cases hjk : j = k
        · subst hjk
          refine Summable.of_norm_bounded (summable_iidPMF_mul_coord_sq hν j) (fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hA2 : |A x j * A x j| ≤ 1 := by dsimp [A]; split_ifs <;> norm_num
          have hsq_eq : |(x j : ℝ) - R₀| * |(x j : ℝ) - R₀| = ((x j : ℝ) - R₀) ^ 2 := by
            rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg _)]
          calc
            (iidPMF M ν x).toReal * |(x j : ℝ) - R₀| * |(x j : ℝ) - R₀| * |A x j * A x j|
              ≤ (iidPMF M ν x).toReal * |(x j : ℝ) - R₀| * |(x j : ℝ) - R₀| * 1 :=
                mul_le_mul_of_nonneg_left hA2 (by positivity)
            _ = (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) ^ 2 := by
                rw [mul_one, mul_assoc, hsq_eq]
        · refine Summable.of_norm_bounded (summable_iidPMF_mul_two_abs hν j k) (fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hA2 : |A x j * A x k| ≤ 1 := by dsimp [A]; split_ifs <;> norm_num
          calc
            (iidPMF M ν x).toReal * |(x j : ℝ) - R₀| * |(x k : ℝ) - R₀| * |A x j * A x k|
              ≤ (iidPMF M ν x).toReal * |(x j : ℝ) - R₀| * |(x k : ℝ) - R₀| * 1 :=
                mul_le_mul_of_nonneg_left hA2 (by positivity)
            _ = (iidPMF M ν x).toReal * |(x j : ℝ) - R₀| * |(x k : ℝ) - R₀| := mul_one _
      simp_rw [hterm_rew]
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ ↦
        summable_sum (fun k _ ↦ hsumm_jk j k))]
      have hsplit_diag :
          (∑ j : Fin M, ∑' x : Fin M → ℕ, ∑ k : Fin M,
            (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * (A x j * A x k)) =
          (∑ j : Fin M,
            ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x j : ℝ) - R₀) *
              (A x j * A x j)) +
          ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
            ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
              (A x j * A x k) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [Summable.tsum_finsetSum (fun k _ ↦ hsumm_jk j k),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      rw [hsplit_diag]
      -- Diagonal bound: `≤ M * V`
      have hdiag_le :
          (∑ j : Fin M,
            ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x j : ℝ) - R₀) *
              (A x j * A x j)) ≤ (M : ℝ) * V := by
        have h1_j : ∀ j : Fin M,
            (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x j : ℝ) - R₀) *
              (A x j * A x j)) ≤ V := by
          intro j
          have hle_pt : ∀ x : Fin M → ℕ,
              (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x j : ℝ) - R₀) * (A x j * A x j) ≤
              (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) ^ 2 := by
            intro x
            have hA2 : A x j * A x j ≤ 1 := by dsimp [A]; split_ifs <;> norm_num
            calc
              (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x j : ℝ) - R₀) * (A x j * A x j)
                = (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) ^ 2 * (A x j * A x j) := by ring
              _ ≤ (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left hA2 (by positivity)
              _ = (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) ^ 2 := mul_one _
          have htot_sum : ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal = 1 := by
            rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _),
              (iidPMF M ν).tsum_coe, ENNReal.toReal_one]
          have hcoord := tsum_iidPMF_coord_mul j
            (g := fun a : ℕ ↦ ((a : ℝ) - R₀) ^ 2)
            (h := fun _ : Fin M → ℕ ↦ (1 : ℝ))
            hsum_var_abs ⟨1, fun _ ↦ by norm_num⟩ (fun _ _ ↦ rfl)
          simp only [mul_one, htot_sum] at hcoord
          calc
            (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x j : ℝ) - R₀) *
                (A x j * A x j))
              ≤ ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) ^ 2 :=
                Summable.tsum_le_tsum hle_pt (hsumm_jk j j) (summable_iidPMF_mul_coord_sq hν j)
            _ = V := by rw [hcoord, hvar_eq]
        calc
          (∑ j : Fin M,
            ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x j : ℝ) - R₀) *
              (A x j * A x j)) ≤ ∑ _j : Fin M, V := Finset.sum_le_sum fun j _ ↦ h1_j j
          _ = (M : ℝ) * V := by simp
      -- Off-diagonal bound via `tsum_offDiag_cross_term_eq` and truncation at `√√M`
      let S_M : ℝ := Real.sqrt (M : ℝ)
      let B : ℝ := Real.sqrt S_M
      have hSM_pos : 0 < S_M := Real.sqrt_pos.mpr hMpos
      have hSM_sq : S_M ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
      have hB2 : B ^ 2 = S_M := Real.sq_sqrt hSM_pos.le
      let T_tail : ℝ := ∑' a : ℕ, (ν a).toReal *
        (if B < |(a : ℝ) - R₀| then |(a : ℝ) - R₀| else 0)
      have hoff_le :
          (∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
            ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
              (A x j * A x k)) ≤
          (M : ℝ) ^ 2 * (2 * M₁ * T_tail) +
            (M : ℝ) ^ 2 * (((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) / S_M) := by
        -- Bound each `(j, k)` with `k ∈ Finset.univ.erase j`
        have hjk_bound : ∀ j : Fin M, ∀ k ∈ Finset.univ.erase j,
            (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
              (A x j * A x k)) ≤
            2 * M₁ * T_tail +
              S_M * (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal *
                |A x k - A (Function.update x j 0) k|) := by
          intro j k hk
          have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
          rw [tsum_offDiag_cross_term_eq hν γ ε (extendSteps steps) t hjk]
          -- Pointwise truncation bound at `B = Real.sqrt M`
          have hpt : ∀ x : Fin M → ℕ,
              (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
                ((A x j - A (Function.update x k 0) j) * (A x k - A (Function.update x j 0) k)) ≤
              (iidPMF M ν x).toReal *
                ((if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀|) +
              (iidPMF M ν x).toReal *
                (|(x j : ℝ) - R₀| * (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0)) +
              S_M * ((iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|) := by
            intro x
            set yj : ℝ := (x j : ℝ) - R₀
            set yk : ℝ := (x k : ℝ) - R₀
            set dj : ℝ := A x j - A (Function.update x k 0) j
            set dk : ℝ := A x k - A (Function.update x j 0) k
            have hdj : |dj| ≤ 1 := by
              dsimp only [dj, A]; split_ifs <;> norm_num
            have hdk : |dk| ≤ 1 := by
              dsimp only [dk, A]; split_ifs <;> norm_num
            have hle_abs : yj * yk * (dj * dk) ≤ |yj| * |yk| * |dk| := by
              calc
                yj * yk * (dj * dk) ≤ |yj * yk * (dj * dk)| := le_abs_self _
                _ = |yj| * |yk| * (|dj| * |dk|) := by rw [abs_mul, abs_mul, abs_mul]
                _ ≤ |yj| * |yk| * (1 * |dk|) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hdj (abs_nonneg _)) (by positivity)
                _ = |yj| * |yk| * |dk| := by ring
            have hsplit_box : |yj| * |yk| * |dk| ≤
                (if B < |yj| then |yj| else 0) * |yk| +
                |yj| * (if B < |yk| then |yk| else 0) +
                S_M * |dk| := by
              by_cases hbj : B < |yj|
              · rw [ite_eq_left hbj]
                have h1' : |yj| * |yk| * |dk| ≤ |yj| * |yk| * 1 :=
                  mul_le_mul_of_nonneg_left hdk (by positivity)
                have h2' : 0 ≤ |yj| * (if B < |yk| then |yk| else 0) := by
                  split_ifs <;> positivity
                have h3' : 0 ≤ S_M * |dk| := by positivity
                linarith
              · rw [ite_eq_right hbj, zero_mul, zero_add]
                by_cases hbk : B < |yk|
                · rw [ite_eq_left hbk]
                  have h1' : |yj| * |yk| * |dk| ≤ |yj| * |yk| * 1 :=
                    mul_le_mul_of_nonneg_left hdk (by positivity)
                  have h3' : 0 ≤ S_M * |dk| := by positivity
                  linarith
                · rw [ite_eq_right hbk, mul_zero, zero_add]
                  push Not at hbj hbk
                  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
                  have hyjk : |yj| * |yk| ≤ B ^ 2 := by
                    calc
                      |yj| * |yk| ≤ B * B := mul_le_mul hbj hbk (abs_nonneg _) hB0
                      _ = B ^ 2 := (sq B).symm
                  rw [hB2] at hyjk
                  exact mul_le_mul_of_nonneg_right hyjk (abs_nonneg _)
            have hp0 := ENNReal.toReal_nonneg (a := iidPMF M ν x)
            have hmul := mul_le_mul_of_nonneg_left (hle_abs.trans hsplit_box) hp0
            convert hmul using 1 <;> ring
          -- Evaluate expectations of the three upper-bound terms
          have hsumm_box1 : Summable (fun x : Fin M → ℕ ↦
              (iidPMF M ν x).toReal *
                ((if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀|)) := by
            refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun x ↦ ?_)
              (summable_iidPMF_mul_two_abs hν j k)
            have hite : (if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) ≤
                |(x j : ℝ) - R₀| := by
              split_ifs
              · exact le_rfl
              · exact abs_nonneg _
            calc
              (iidPMF M ν x).toReal *
                  ((if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀|)
                ≤ (iidPMF M ν x).toReal * (|(x j : ℝ) - R₀| * |(x k : ℝ) - R₀|) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hite (abs_nonneg _)) ENNReal.toReal_nonneg
              _ = (iidPMF M ν x).toReal * |(x j : ℝ) - R₀| * |(x k : ℝ) - R₀| := by ring
          have hsumm_box2 : Summable (fun x : Fin M → ℕ ↦
              (iidPMF M ν x).toReal *
                (|(x j : ℝ) - R₀| * (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0))) := by
            refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun x ↦ ?_)
              (summable_iidPMF_mul_two_abs hν j k)
            have hite : (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0) ≤
                |(x k : ℝ) - R₀| := by
              split_ifs
              · exact le_rfl
              · exact abs_nonneg _
            calc
              (iidPMF M ν x).toReal *
                  (|(x j : ℝ) - R₀| * (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0))
                ≤ (iidPMF M ν x).toReal * (|(x j : ℝ) - R₀| * |(x k : ℝ) - R₀|) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hite (abs_nonneg _)) ENNReal.toReal_nonneg
              _ = (iidPMF M ν x).toReal * |(x j : ℝ) - R₀| * |(x k : ℝ) - R₀| := by ring
          have htot : Summable (fun x : Fin M → ℕ ↦ (iidPMF M ν x).toReal) :=
            ENNReal.summable_toReal (by rw [(iidPMF M ν).tsum_coe]; exact ENNReal.one_ne_top)
          have hsumm_box3 : Summable (fun x : Fin M → ℕ ↦
              (iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|) := by
            refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (htot.mul_right 2)
            have hdk : |A x k - A (Function.update x j 0) k| ≤ 2 := by
              have b1 := hA_bound x k
              have b2 := hA_bound (Function.update x j 0) k
              have hsub := abs_sub_le (A x k) 0 (A (Function.update x j 0) k)
              simp only [sub_zero, zero_sub, abs_neg] at hsub
              linarith
            exact mul_le_mul_of_nonneg_left hdk ENNReal.toReal_nonneg
          have hsumm_lhs : Summable (fun x : Fin M → ℕ ↦
              (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
                ((A x j - A (Function.update x k 0) j) *
                  (A x k - A (Function.update x j 0) k))) := by
            refine Summable.of_norm_bounded
              (hsumm_box1.add (hsumm_box2.add (hsumm_box3.mul_left S_M))) (fun x ↦ ?_)
            rw [Real.norm_eq_abs]
            have habs_le :
                |(iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
                  ((A x j - A (Function.update x k 0) j) *
                    (A x k - A (Function.update x j 0) k))| ≤
                (iidPMF M ν x).toReal *
                  ((if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀|) +
                (iidPMF M ν x).toReal *
                  (|(x j : ℝ) - R₀| * (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0)) +
                S_M * ((iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              set yj : ℝ := (x j : ℝ) - R₀
              set yk : ℝ := (x k : ℝ) - R₀
              set dj : ℝ := A x j - A (Function.update x k 0) j
              set dk : ℝ := A x k - A (Function.update x j 0) k
              have hdj : |dj| ≤ 1 := by dsimp only [dj, A]; split_ifs <;> norm_num
              have hdk : |dk| ≤ 1 := by dsimp only [dk, A]; split_ifs <;> norm_num
              have h1' : (iidPMF M ν x).toReal * |yj| * |yk| * |dj * dk| ≤
                  (iidPMF M ν x).toReal * (|yj| * |yk| * |dk|) := by
                rw [abs_mul]
                have h2' : |dj| * |dk| ≤ 1 * |dk| := mul_le_mul_of_nonneg_right hdj (abs_nonneg _)
                have h3' := mul_le_mul_of_nonneg_left h2'
                  (by positivity : 0 ≤ (iidPMF M ν x).toReal * |yj| * |yk|)
                convert h3' using 1; ring
              have hsplit_box : |yj| * |yk| * |dk| ≤
                  (if B < |yj| then |yj| else 0) * |yk| +
                  |yj| * (if B < |yk| then |yk| else 0) +
                  S_M * |dk| := by
                by_cases hbj : B < |yj|
                · rw [ite_eq_left hbj]
                  have h1'' : |yj| * |yk| * |dk| ≤ |yj| * |yk| * 1 :=
                    mul_le_mul_of_nonneg_left hdk (by positivity)
                  have h2'' : 0 ≤ |yj| * (if B < |yk| then |yk| else 0) := by
                    split_ifs <;> positivity
                  have h3'' : 0 ≤ S_M * |dk| := by positivity
                  linarith
                · rw [ite_eq_right hbj, zero_mul, zero_add]
                  by_cases hbk : B < |yk|
                  · rw [ite_eq_left hbk]
                    have h1'' : |yj| * |yk| * |dk| ≤ |yj| * |yk| * 1 :=
                      mul_le_mul_of_nonneg_left hdk (by positivity)
                    have h3'' : 0 ≤ S_M * |dk| := by positivity
                    linarith
                  · rw [ite_eq_right hbk, mul_zero, zero_add]
                    push Not at hbj hbk
                    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
                    have hyjk : |yj| * |yk| ≤ B ^ 2 := by
                      calc
                        |yj| * |yk| ≤ B * B := mul_le_mul hbj hbk (abs_nonneg _) hB0
                        _ = B ^ 2 := (sq B).symm
                    rw [hB2] at hyjk
                    exact mul_le_mul_of_nonneg_right hyjk (abs_nonneg _)
              have hmul := mul_le_mul_of_nonneg_left hsplit_box
                (ENNReal.toReal_nonneg (a := iidPMF M ν x))
              linarith [show (iidPMF M ν x).toReal * (|yj| * |yk| * |dk|) ≤
                (iidPMF M ν x).toReal * ((if B < |yj| then |yj| else 0) * |yk| +
                  |yj| * (if B < |yk| then |yk| else 0) + S_M * |dk|) from hmul]
            linarith [show (iidPMF M ν x).toReal *
                ((if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀|) +
              (iidPMF M ν x).toReal *
                (|(x j : ℝ) - R₀| * (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0)) +
              S_M * ((iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|) =
              ((iidPMF M ν x).toReal *
                ((if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀|) +
              ((iidPMF M ν x).toReal *
                (|(x j : ℝ) - R₀| * (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0)) +
              S_M * ((iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|))) by ring]
          have hint_le := Summable.tsum_le_tsum hpt hsumm_lhs
            ((hsumm_box1.add hsumm_box2).add (hsumm_box3.mul_left S_M))
          rw [Summable.tsum_add (hsumm_box1.add hsumm_box2) (hsumm_box3.mul_left S_M),
            Summable.tsum_add hsumm_box1 hsumm_box2, tsum_mul_left] at hint_le
          -- Evaluate `hsumm_box1` and `hsumm_box2` using `tsum_iidPMF_two_coord_mul_of_nonneg`
          have htail_sum : Summable (fun a : ℕ ↦
              (ν a).toReal * (if B < |(a : ℝ) - R₀| then |(a : ℝ) - R₀| else 0)) :=
            Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
              (fun a ↦ by
                split_ifs
                · exact le_rfl
                · exact mul_le_mul_of_nonneg_left (abs_nonneg _) ENNReal.toReal_nonneg) hYabs
          have hbox1_eval :
              (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal *
                ((if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀|)) =
              T_tail * M₁ := by
            have hrew : ∀ x : Fin M → ℕ,
                (iidPMF M ν x).toReal *
                  ((if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀|) =
                (iidPMF M ν x).toReal *
                  (if B < |(x j : ℝ) - R₀| then |(x j : ℝ) - R₀| else 0) * |(x k : ℝ) - R₀| :=
              fun _ ↦ by ring
            simp_rw [hrew]
            exact tsum_iidPMF_two_coord_mul_of_nonneg hjk
              (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ abs_nonneg _) htail_sum hYabs
          have hbox2_eval :
              (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal *
                (|(x j : ℝ) - R₀| * (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0))) =
              M₁ * T_tail := by
            have hrew : ∀ x : Fin M → ℕ,
                (iidPMF M ν x).toReal *
                  (|(x j : ℝ) - R₀| * (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0)) =
                (iidPMF M ν x).toReal * |(x j : ℝ) - R₀| *
                  (if B < |(x k : ℝ) - R₀| then |(x k : ℝ) - R₀| else 0) :=
              fun _ ↦ by ring
            simp_rw [hrew]
            exact tsum_iidPMF_two_coord_mul_of_nonneg hjk
              (fun _ ↦ abs_nonneg _) (fun _ ↦ by split_ifs <;> positivity) hYabs htail_sum
          rw [hbox1_eval, hbox2_eval] at hint_le
          linarith
        -- Sum over `k ∈ Finset.univ.erase j` and `j : Fin M`
        have hj_sum_le : ∀ j : Fin M,
            (∑ k ∈ Finset.univ.erase j,
              ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
                (A x j * A x k)) ≤
            (M : ℝ) * (2 * M₁ * T_tail) +
              S_M * ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) := by
          intro j
          have h1' := Finset.sum_le_sum (hjk_bound j)
          rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h1'
          have hcard_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
          have hfirst_le : ((M - 1 : ℕ) : ℝ) * (2 * M₁ * T_tail) ≤ (M : ℝ) * (2 * M₁ * T_tail) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          have htot : Summable (fun x : Fin M → ℕ ↦ (iidPMF M ν x).toReal) :=
            ENNReal.summable_toReal (by rw [(iidPMF M ν).tsum_coe]; exact ENNReal.one_ne_top)
          have hsumm_k : ∀ k ∈ Finset.univ.erase j,
              Summable (fun x : Fin M → ℕ ↦
                (iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|) := by
            intro k _
            refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (htot.mul_right 2)
            have hdk : |A x k - A (Function.update x j 0) k| ≤ 2 := by
              have b1 := hA_bound x k
              have b2 := hA_bound (Function.update x j 0) k
              have hsub := abs_sub_le (A x k) 0 (A (Function.update x j 0) k)
              simp only [sub_zero, zero_sub, abs_neg] at hsub
              linarith
            exact mul_le_mul_of_nonneg_left hdk ENNReal.toReal_nonneg
          have hsum_diff :
              (∑ k ∈ Finset.univ.erase j,
                ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|) ≤
              (2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1 := by
            rw [← Summable.tsum_finsetSum hsumm_k]
            have hsumm_dt : Summable (fun x : Fin M → ℕ ↦
                (iidPMF M ν x).toReal *
                  (stateDiffCount M γ ε x (Function.update x j 0) (extendSteps steps) t : ℝ)) :=
              Summable.of_nonneg_of_le (fun _ ↦ by positivity)
                (fun x ↦ by
                  have hleM :
                      stateDiffCount M γ ε x (Function.update x j 0) (extendSteps steps) t ≤ M :=
                    (Finset.card_le_univ _).trans_eq (Finset.card_fin M)
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hleM) ENNReal.toReal_nonneg)
                (htot.mul_right (M : ℝ))
            have hle_dt :
                (∑' x : Fin M → ℕ, ∑ k ∈ Finset.univ.erase j,
                  (iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|) ≤
                ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal *
                  (stateDiffCount M γ ε x (Function.update x j 0) (extendSteps steps) t : ℝ) := by
              refine Summable.tsum_le_tsum (fun x ↦ ?_)
                (summable_sum hsumm_k) hsumm_dt
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hcard_eq :
                  (stateDiffCount M γ ε x (Function.update x j 0) (extendSteps steps) t : ℝ) =
                  ∑ k : Fin M,
                    if abmState M γ ε x (extendSteps steps) t k ≠
                      abmState M γ ε (Function.update x j 0) (extendSteps steps) t k
                    then (1 : ℝ) else 0 := by
                rw [stateDiffCount_def]
                rw [Finset.card_filter, Nat.cast_sum]
                apply Finset.sum_congr rfl; intro k _
                split_ifs <;> simp
              rw [hcard_eq]
              refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ ↦ abs_nonneg _)).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              by_cases hdiff : abmState M γ ε x (extendSteps steps) t k =
                  abmState M γ ε (Function.update x j 0) (extendSteps steps) t k
              · simp [A, hdiff]
              · simp only [ne_eq, hdiff, not_false_eq_true, ↓reduceIte]
                dsimp only [A]
                by_cases hzk : abmState M γ ε x (extendSteps steps) t k = .I <;>
                by_cases hzk' :
                  abmState M γ ε (Function.update x j 0) (extendSteps steps) t k = .I <;>
                simp [hzk, hzk']
            exact hle_dt.trans (expected_stateDiffCount_le hν hγ0 ε j (extendSteps steps) t)
          have hsecond_le :
              S_M * (∑ k ∈ Finset.univ.erase j,
                ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * |A x k - A (Function.update x j 0) k|) ≤
              S_M * ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) :=
            mul_le_mul_of_nonneg_left hsum_diff hSM_pos.le
          linarith
        calc
          (∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
            ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
              (A x j * A x k))
            ≤ ∑ _j : Fin M, ((M : ℝ) * (2 * M₁ * T_tail) +
                S_M * ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1)) :=
              Finset.sum_le_sum fun j _ ↦ hj_sum_le j
          _ = (M : ℝ) ^ 2 * (2 * M₁ * T_tail) +
                (M : ℝ) ^ 2 * (((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) / S_M) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hSM_pos.ne']
              calc
                S_M * ((M : ℝ) * 2 * M₁ * T_tail +
                    S_M * ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1))
                  = (M : ℝ) * 2 * M₁ * T_tail * S_M +
                      S_M ^ 2 * ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) := by ring
                _ = (M : ℝ) * (2 * M₁ * T_tail * S_M +
                      ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1)) := by
                    rw [hSM_sq]; ring
      calc
        (γ ^ 2 / (M : ℝ) ^ 2) *
            ((∑ j : Fin M,
              ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x j : ℝ) - R₀) *
                (A x j * A x j)) +
            ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
              ∑' x : Fin M → ℕ, (iidPMF M ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
                (A x j * A x k))
          ≤ (γ ^ 2 / (M : ℝ) ^ 2) *
              ((M : ℝ) * V +
                ((M : ℝ) ^ 2 * (2 * M₁ * T_tail) +
                  (M : ℝ) ^ 2 * (((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) / S_M))) :=
            mul_le_mul_of_nonneg_left (add_le_add hdiag_le hoff_le) (by positivity)
        _ = γ ^ 2 * (V / (M : ℝ) + 2 * M₁ * T_tail +
              ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) / S_M) := by
            field_simp [hMpos.ne']; ring
    calc
      (∑ steps : Fin T → StepData M,
        (iidPMF T (stepPMF M σ γ hσ0 hσ1 hγ0 hγ1) steps).toReal *
          (∑' x : Fin M → ℕ, (iidPMF M ν x).toReal *
            (pIntensityCenteredDiff M γ ε R₀ (x, steps) t) ^ 2))
        ≤ ∑ steps : Fin T → StepData M,
            (iidPMF T (stepPMF M σ γ hσ0 hσ1 hγ0 hγ1) steps).toReal *
              (γ ^ 2 * (V / (M : ℝ) +
                2 * M₁ * (∑' a : ℕ, (ν a).toReal *
                  (if Real.sqrt (Real.sqrt (M : ℝ)) < |(a : ℝ) - R₀|
                    then |(a : ℝ) - R₀| else 0)) +
                ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) / Real.sqrt (M : ℝ))) :=
          Finset.sum_le_sum fun steps _ ↦
            mul_le_mul_of_nonneg_left (hinner_bound steps) ENNReal.toReal_nonneg
      _ = γ ^ 2 * (V / (M : ℝ) +
            2 * M₁ * (∑' a : ℕ, (ν a).toReal *
              (if Real.sqrt (Real.sqrt (M : ℝ)) < |(a : ℝ) - R₀|
                then |(a : ℝ) - R₀| else 0)) +
            ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) / Real.sqrt (M : ℝ)) := by
          rw [← Finset.sum_mul, hsteps_sum1, one_mul]
  -- Conclude `Tendsto ... atTop (𝓝 0)` by squeeze
  have hrhs_lim : Tendsto (fun N : ℕ ↦
      γ ^ 2 * (V / ((N + 1 : ℕ) : ℝ) +
        2 * M₁ * (∑' a : ℕ, (ν a).toReal *
          (if Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|
            then |(a : ℝ) - R₀| else 0)) +
        ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) /
          Real.sqrt ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hsqrt_nat : Tendsto (fun N : ℕ ↦ Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((max b 0) ^ 2)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hNle : (max b 0) ^ 2 < ((N + 1 : ℕ) : ℝ) := by
        have : (N₀ : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ N + 1)
        linarith
      have hsq := Real.sqrt_lt_sqrt (sq_nonneg _) hNle
      rw [Real.sqrt_sq (le_max_right b 0)] at hsq
      exact (le_max_left b 0).trans hsq.le
    have h1_lim : Tendsto (fun N : ℕ ↦ V / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    have h2_lim : Tendsto (fun N : ℕ ↦
        2 * M₁ * (∑' a : ℕ, (ν a).toReal *
          (if Real.sqrt (Real.sqrt ((N + 1 : ℕ) : ℝ)) < |(a : ℝ) - R₀|
            then |(a : ℝ) - R₀| else 0)))
        atTop (𝓝 0) := by
      simpa using htail_lim.const_mul (2 * M₁)
    have h3_lim : Tendsto (fun N : ℕ ↦
        ((2 * (t : ℝ) + 1) * (1 + 2 * γ * R₀) ^ t - 1) /
          Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_nat
    simpa using ((h1_lim.add h2_lim).add h3_lim).const_mul (γ ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
    (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound

end

end Papers.arxiv_2212_04545

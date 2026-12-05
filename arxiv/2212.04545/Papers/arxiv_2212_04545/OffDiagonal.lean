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

public import Papers.arxiv_2212_04545.Distributions
public import Papers.arxiv_2212_04545.ProductMeasure

/-!
# Off-Diagonal Perturbation Cancellation for Centered Contact Intensity

This module establishes the algebraic decomposition `pIntensityCenteredDiff_eq_sum` and
the off-diagonal expectation reduction `tsum_offDiag_cross_term_eq` for `j ≠ k`, proving
that all 8 single-coordinate perturbation cross-terms vanish by cohort-entry independence.

All declarations are confined to `namespace Papers.arxiv_2212_04545`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2212_04545

@[expose] public section


/-- Centered discrepancy `D_N(t) = p(t) - (γ R₀) i(t)` on `ABMSampleSpace N T`. -/
noncomputable def pIntensityCenteredDiff (N : ℕ) {T : ℕ} (γ ε R₀ : ℝ)
    (ω : ABMSampleSpace N T) (t : ℕ) : ℝ :=
  pIntensity N γ ε ω.1 (extendSteps ω.2) t - (γ * R₀) * iFrac N γ ε ω.1 (extendSteps ω.2) t

lemma pIntensityCenteredDiff_def (N : ℕ) {T : ℕ} (γ ε R₀ : ℝ)
    (ω : ABMSampleSpace N T) (t : ℕ) :
    pIntensityCenteredDiff N γ ε R₀ ω t =
      pIntensity N γ ε ω.1 (extendSteps ω.2) t -
        (γ * R₀) * iFrac N γ ε ω.1 (extendSteps ω.2) t := rfl

/-- Algebraic expansion `p(t) - (γ R₀) i(t) = (γ / N) ∑_k (X_k - R₀) 1_{z_{k,t} = I}`. -/
theorem pIntensityCenteredDiff_eq_sum {N : ℕ} (hN : 1 ≤ N) (γ ε R₀ : ℝ)
    (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    pIntensity N γ ε x steps t - (γ * R₀) * iFrac N γ ε x steps t =
      (γ / (N : ℝ)) * ∑ k : Fin N,
        ((x k : ℝ) - R₀) * (if abmState N γ ε x steps t k = .I then (1 : ℝ) else 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [pIntensity_def, pIntensityStep_def, iFrac_def, iCount_def]
  have hcast_sum :
      ((Finset.univ.filter fun k : Fin N ↦ abmState N γ ε x steps t k = .I).card : ℝ) =
        ∑ k : Fin N, (if abmState N γ ε x steps t k = .I then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  have hsum_split :
      (∑ k : Fin N, ((x k : ℝ) - R₀) *
        (if abmState N γ ε x steps t k = .I then (1 : ℝ) else 0)) =
      (∑ k : Fin N, if abmState N γ ε x steps t k = .I then (x k : ℝ) else 0) -
        R₀ * ∑ k : Fin N, (if abmState N γ ε x steps t k = .I then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hcast_sum, hsum_split]
  field_simp [hNpos.ne']

private def insertNthEquiv {n : ℕ} (k : Fin (n + 1)) :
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

private lemma insertNth_eq_update {n : ℕ} (k : Fin (n + 1)) (a : ℕ) (y : Fin n → ℕ) :
    Fin.insertNth (α := fun _ ↦ ℕ) k a y =
      Function.update (Fin.insertNth (α := fun _ ↦ ℕ) k 0 y) k a := by
  ext m
  refine Fin.succAboveCases k ?_ ?_ m
  · rw [Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k a y, Function.update_self]
  · intro i
    rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k a y i,
      Function.update_of_ne (k.succAbove_ne i),
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k 0 y i]

private lemma summable_fin_prod (n : ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf : Summable f) :
    Summable (fun y : Fin n → ℕ ↦ ∏ m : Fin n, f (y m)) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    have h0 : (fun y : Fin 0 → ℕ ↦ ∏ m : Fin 0, f (y m)) = fun _ ↦ 1 := by
      ext y; simp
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

private lemma summable_centered_abs {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν) :
    Summable (fun a : ℕ ↦ (ν a).toReal * |(a : ℝ) - offspringMean ν|) := by
  set R₀ := offspringMean ν
  have hm := hν.summable_mean
  have h1 : Summable (fun a : ℕ ↦ (ν a).toReal) :=
    ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_)
    (hm.add (h1.mul_left |R₀|))
  have habs : |(a : ℝ) - R₀| ≤ (a : ℝ) + |R₀| := by simpa using abs_sub_le (a : ℝ) 0 R₀
  calc
    (ν a).toReal * |(a : ℝ) - R₀| ≤ (ν a).toReal * ((a : ℝ) + |R₀|) :=
      mul_le_mul_of_nonneg_left habs ENNReal.toReal_nonneg
    _ = (a : ℝ) * (ν a).toReal + |R₀| * (ν a).toReal := by ring

private lemma summable_fin_prod_centered {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    (n : ℕ) (k' : Fin n) {C' : ℝ} (hC' : 0 ≤ C') :
    Summable (fun y : Fin n → ℕ ↦
      (∏ i : Fin n, (ν (y i)).toReal) * |(y k' : ℝ) - offspringMean ν| * C') := by
  cases n with
  | zero => exact Fin.elim0 k'
  | succ m =>
    set R₀ := offspringMean ν
    have hYabs := summable_centered_abs hν
    have h1 : Summable (fun a : ℕ ↦ (ν a).toReal) :=
      ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
    have hrest := summable_fin_prod m (fun a ↦ (ν a).toReal) (fun _ ↦ ENNReal.toReal_nonneg) h1
    have hrew :
        (fun q : ℕ × (Fin m → ℕ) ↦
          (∏ i : Fin (m + 1), (ν (insertNthEquiv k' q i)).toReal) *
            |(insertNthEquiv k' q k' : ℝ) - R₀| * C') =
        (fun q : ℕ × (Fin m → ℕ) ↦
          ((ν q.1).toReal * |(q.1 : ℝ) - R₀| * C') *
            (∏ r : Fin m, (ν (q.2 r)).toReal)) := by
      ext ⟨b, z⟩
      change (∏ i : Fin (m + 1), (ν (Fin.insertNth (α := fun _ ↦ ℕ) k' b z i)).toReal) *
        |(Fin.insertNth (α := fun _ ↦ ℕ) k' b z k' : ℝ) - R₀| * C' =
        ((ν b).toReal * |(b : ℝ) - R₀| * C') * (∏ r : Fin m, (ν (z r)).toReal)
      rw [Fin.prod_univ_succAbove _ k', Fin.insertNth_apply_same (α := fun _ ↦ ℕ) k' b z]
      have hsub : (∏ r : Fin m,
          (ν (Fin.insertNth (α := fun _ ↦ ℕ) k' b z (k'.succAbove r))).toReal) =
          ∏ r : Fin m, (ν (z r)).toReal :=
        Finset.prod_congr rfl fun r _ ↦ by
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) k' b z r]
      rw [hsub]; ring
    have hprod : Summable (fun q : ℕ × (Fin m → ℕ) ↦
        ((ν q.1).toReal * |(q.1 : ℝ) - R₀| * C') * (∏ r : Fin m, (ν (q.2 r)).toReal)) :=
      Summable.mul_of_nonneg (hYabs.mul_right C') hrest
        (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    rw [← hrew] at hprod
    exact ((insertNthEquiv k').summable_iff).mp hprod

private lemma summable_iidPMF_pair_mul {N : ℕ} {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    {j k : Fin N} (hjk : j ≠ k) {H : (Fin N → ℕ) → ℝ} (hH : ∃ C, ∀ x, |H x| ≤ C) :
    Summable (fun x : Fin N → ℕ ↦
      (iidPMF N ν x).toReal * ((x j : ℝ) - offspringMean ν) *
        ((x k : ℝ) - offspringMean ν) * H x) := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ n =>
    set R₀ := offspringMean ν
    obtain ⟨C, hC⟩ := hH
    set C' : ℝ := max C 0
    have hC' : 0 ≤ C' := le_max_right C 0
    obtain ⟨k', hk'⟩ : ∃ k' : Fin n, j.succAbove k' = k :=
      Fin.succAboveCases j (fun h : j ≠ j ↦ absurd rfl h)
        (fun i (_ : j ≠ j.succAbove i) ↦ (⟨i, rfl⟩ : ∃ k' : Fin n, j.succAbove k' = j.succAbove i))
        k hjk
    have hYabs := summable_centered_abs hν
    have hrest := summable_fin_prod_centered hν n k' hC'
    have hbound1 := Summable.mul_of_nonneg hYabs hrest
      (fun _ ↦ by positivity)
      (fun y ↦ mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        (abs_nonneg _)) hC')
    refine ((insertNthEquiv j).summable_iff).mp ?_
    refine hbound1.of_norm_bounded (fun ⟨a, y⟩ ↦ ?_)
    change ‖(iidPMF (n + 1) ν (Fin.insertNth (α := fun _ ↦ ℕ) j a y)).toReal *
        ((Fin.insertNth (α := fun _ ↦ ℕ) j a y j : ℝ) - R₀) *
        ((Fin.insertNth (α := fun _ ↦ ℕ) j a y k : ℝ) - R₀) *
        H (Fin.insertNth (α := fun _ ↦ ℕ) j a y)‖ ≤
      ((ν a).toReal * |(a : ℝ) - R₀|) *
        ((∏ i : Fin n, (ν (y i)).toReal) * |(y k' : ℝ) - R₀| * C')
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      iidPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ j,
      Fin.insertNth_apply_same (α := fun _ ↦ ℕ) j a y, ← hk',
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) j a y k']
    have hsub : (∏ i : Fin n,
        (ν (Fin.insertNth (α := fun _ ↦ ℕ) j a y (j.succAbove i))).toReal) =
        ∏ i : Fin n, (ν (y i)).toReal :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) j a y i]
    rw [hsub]
    have hle : |H (Fin.insertNth (α := fun _ ↦ ℕ) j a y)| ≤ C' := (hC _).trans (le_max_left C 0)
    calc
      (ν a).toReal * (∏ i : Fin n, (ν (y i)).toReal) *
          |(a : ℝ) - R₀| * |(y k' : ℝ) - R₀| * |H (Fin.insertNth (α := fun _ ↦ ℕ) j a y)|
        ≤ (ν a).toReal * (∏ i : Fin n, (ν (y i)).toReal) *
            |(a : ℝ) - R₀| * |(y k' : ℝ) - R₀| * C' :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((ν a).toReal * |(a : ℝ) - R₀|) *
            ((∏ i : Fin n, (ν (y i)).toReal) * |(y k' : ℝ) - R₀| * C') := by ring

private lemma tsum_iidPMF_pair_centered_left_eq_zero {N : ℕ} {ν : PMF ℕ}
    (hν : HasFiniteOffspringVariance ν) {j k : Fin N} (hjk : j ≠ k)
    {G : (Fin N → ℕ) → ℝ} (hG_bound : ∃ C, ∀ x, |G x| ≤ C)
    (hG_indep : ∀ x a, G (Function.update x j a) = G x) :
    ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - offspringMean ν) *
      ((x k : ℝ) - offspringMean ν) * G x = 0 := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ n =>
    set R₀ := offspringMean ν
    obtain ⟨C, hC⟩ := hG_bound
    set C' : ℝ := max C 0
    have hC' : 0 ≤ C' := le_max_right C 0
    obtain ⟨k', hk'⟩ : ∃ k' : Fin n, j.succAbove k' = k :=
      Fin.succAboveCases j (fun h : j ≠ j ↦ absurd rfl h)
        (fun i (_ : j ≠ j.succAbove i) ↦ (⟨i, rfl⟩ : ∃ k' : Fin n, j.succAbove k' = j.succAbove i))
        k hjk
    have h1 : Summable (fun a : ℕ ↦ (ν a).toReal) :=
      ENNReal.summable_toReal (by rw [ν.tsum_coe]; exact ENNReal.one_ne_top)
    have hm := hν.summable_mean
    have hYsum : Summable (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - R₀)) := by
      have heq : (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - R₀)) =
          (fun a : ℕ ↦ (a : ℝ) * (ν a).toReal - R₀ * (ν a).toReal) := by ext a; ring
      rw [heq]; exact hm.sub (h1.mul_left R₀)
    have hYabs := summable_centered_abs hν
    have hrest_bound := summable_fin_prod_centered hν n k' hC'
    have hrest_sum : Summable (fun y : Fin n → ℕ ↦
        (∏ i : Fin n, (ν (y i)).toReal) * ((y k' : ℝ) - R₀) *
          G (Fin.insertNth (α := fun _ ↦ ℕ) j 0 y)) := by
      refine hrest_bound.of_norm_bounded (fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)]
      have hle : |G (Fin.insertNth (α := fun _ ↦ ℕ) j 0 y)| ≤ C' := (hC _).trans (le_max_left C 0)
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    let F : ℕ × (Fin n → ℕ) → ℝ := fun p ↦
      ((ν p.1).toReal * ((p.1 : ℝ) - R₀)) *
        ((∏ i : Fin n, (ν (p.2 i)).toReal) * ((p.2 k' : ℝ) - R₀) *
          G (Fin.insertNth (α := fun _ ↦ ℕ) j 0 p.2))
    have hsplit : (fun p : ℕ × (Fin n → ℕ) ↦
        (iidPMF (n + 1) ν (insertNthEquiv j p)).toReal *
          ((insertNthEquiv j p j : ℝ) - R₀) *
          ((insertNthEquiv j p k : ℝ) - R₀) * G (insertNthEquiv j p)) = F := by
      ext ⟨a, y⟩
      change (iidPMF (n + 1) ν (Fin.insertNth (α := fun _ ↦ ℕ) j a y)).toReal *
        ((Fin.insertNth (α := fun _ ↦ ℕ) j a y j : ℝ) - R₀) *
        ((Fin.insertNth (α := fun _ ↦ ℕ) j a y k : ℝ) - R₀) *
        G (Fin.insertNth (α := fun _ ↦ ℕ) j a y) = F (a, y)
      rw [iidPMF_apply, ENNReal.toReal_prod, Fin.prod_univ_succAbove _ j,
        Fin.insertNth_apply_same (α := fun _ ↦ ℕ) j a y, ← hk',
        Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) j a y k',
        insertNth_eq_update, hG_indep]
      have hsub : (∏ i : Fin n,
          (ν (Function.update (Fin.insertNth (α := fun _ ↦ ℕ) j 0 y) j a (j.succAbove i))).toReal) =
          ∏ i : Fin n, (ν (y i)).toReal :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [← insertNth_eq_update, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) j a y i]
      rw [hsub]
      dsimp only [F]
      ring
    have hprod_sum : Summable (fun p : ℕ × (Fin n → ℕ) ↦
        ((ν p.1).toReal * ((p.1 : ℝ) - R₀)) *
          ((∏ i : Fin n, (ν (p.2 i)).toReal) * ((p.2 k' : ℝ) - R₀) *
            G (Fin.insertNth (α := fun _ ↦ ℕ) j 0 p.2))) := by
      refine (Summable.mul_of_nonneg hYabs hrest_sum.norm
        (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _)).of_norm_bounded (fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg]
    have htsum_eq :
        ∑' x : Fin (n + 1) → ℕ, (iidPMF (n + 1) ν x).toReal * ((x j : ℝ) - R₀) *
          ((x k : ℝ) - R₀) * G x =
        (∑' a : ℕ, (ν a).toReal * ((a : ℝ) - R₀)) *
          (∑' y : Fin n → ℕ,
            (∏ i : Fin n, (ν (y i)).toReal) * ((y k' : ℝ) - R₀) *
              G (Fin.insertNth (α := fun _ ↦ ℕ) j 0 y)) :=
      (((insertNthEquiv j).tsum_eq _).symm.trans (congrArg tsum hsplit)).trans
        (hYsum.tsum_mul_tsum hrest_sum hprod_sum).symm
    have hsum1 : ∑' a : ℕ, (ν a).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ν.tsum_coe, ENNReal.toReal_one]
    have hzero : ∑' a : ℕ, (ν a).toReal * ((a : ℝ) - R₀) = 0 := by
      have heq : (fun a : ℕ ↦ (ν a).toReal * ((a : ℝ) - R₀)) =
          (fun a : ℕ ↦ (a : ℝ) * (ν a).toReal - R₀ * (ν a).toReal) := by ext a; ring
      rw [heq, Summable.tsum_sub hm (h1.mul_left R₀), tsum_mul_left, hsum1]
      dsimp only [R₀]; rw [offspringMean_def]; ring
    rw [htsum_eq, hzero, zero_mul]

private lemma tsum_iidPMF_pair_centered_right_eq_zero {N : ℕ} {ν : PMF ℕ}
    (hν : HasFiniteOffspringVariance ν) {j k : Fin N} (hjk : j ≠ k)
    {G : (Fin N → ℕ) → ℝ} (hG_bound : ∃ C, ∀ x, |G x| ≤ C)
    (hG_indep : ∀ x a, G (Function.update x k a) = G x) :
    ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - offspringMean ν) *
      ((x k : ℝ) - offspringMean ν) * G x = 0 := by
  have hcomm :
      (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal * ((x j : ℝ) - offspringMean ν) *
        ((x k : ℝ) - offspringMean ν) * G x) =
      (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal * ((x k : ℝ) - offspringMean ν) *
        ((x j : ℝ) - offspringMean ν) * G x) := by
    ext x; ring
  rw [hcomm]
  exact tsum_iidPMF_pair_centered_left_eq_zero hν hjk.symm hG_bound hG_indep

/-- Off-diagonal cross-term reduction for `j ≠ k`: all 8 perturbation terms independent of `X_j` or
`X_k` vanish, leaving only `𝔼[(X_j - R₀)(X_k - R₀)(A_j - A_j^{(k)})(A_k - A_k^{(j)})]`. -/
theorem tsum_offDiag_cross_term_eq {N : ℕ} {ν : PMF ℕ} (hν : HasFiniteOffspringVariance ν)
    (γ ε : ℝ) (steps : ℕ → StepData N) (t : ℕ) {j k : Fin N} (hjk : j ≠ k) :
    let R₀ := offspringMean ν
    let A : (Fin N → ℕ) → Fin N → ℝ := fun x m ↦
      if abmState N γ ε x steps t m = .I then 1 else 0
    ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
        (A x j * A x k) =
      ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
        ((A x j - A (Function.update x k 0) j) * (A x k - A (Function.update x j 0) k)) := by
  intro R₀ A
  let Ajk : (Fin N → ℕ) → ℝ := fun x ↦ A (Function.update (Function.update x j 0) k 0) j
  let Akj : (Fin N → ℕ) → ℝ := fun x ↦ A (Function.update (Function.update x j 0) k 0) k
  let dAj : (Fin N → ℕ) → ℝ := fun x ↦ A (Function.update x k 0) j - Ajk x
  let dAk : (Fin N → ℕ) → ℝ := fun x ↦ A (Function.update x j 0) k - Akj x
  let rAj : (Fin N → ℕ) → ℝ := fun x ↦ A x j - A (Function.update x k 0) j
  let rAk : (Fin N → ℕ) → ℝ := fun x ↦ A x k - A (Function.update x j 0) k
  have hA_bound : ∀ x m, |A x m| ≤ 1 := fun x m ↦ by dsimp [A]; split_ifs <;> norm_num
  have hAj_indep : ∀ x a, A (Function.update x j a) j = A x j := fun x a ↦ by
    dsimp [A]
    rw [abmState_apply_indep_own_x (fun m hm ↦ Function.update_of_ne hm _ _) steps t]
  have hAk_indep : ∀ x a, A (Function.update x k a) k = A x k := fun x a ↦ by
    dsimp [A]
    rw [abmState_apply_indep_own_x (fun m hm ↦ Function.update_of_ne hm _ _) steps t]
  have hAj_k_indep_j : ∀ x a, A (Function.update (Function.update x j a) k 0) j =
      A (Function.update x k 0) j := fun x a ↦ by
    dsimp [A]
    have hcomm : Function.update (Function.update x j a) k 0 =
        Function.update (Function.update x k 0) j a :=
      Function.update_comm hjk _ _ _
    rw [hcomm, abmState_apply_indep_own_x (fun m hm ↦ Function.update_of_ne hm _ _) steps t]
  have hAk_j_indep_k : ∀ x a, A (Function.update (Function.update x k a) j 0) k =
      A (Function.update x j 0) k := fun x a ↦ by
    dsimp [A]
    have hcomm : Function.update (Function.update x k a) j 0 =
        Function.update (Function.update x j 0) k a :=
      Function.update_comm (Ne.symm hjk) _ _ _
    rw [hcomm, abmState_apply_indep_own_x (fun m hm ↦ Function.update_of_ne hm _ _) steps t]
  have hupd_j0 : ∀ (x : Fin N → ℕ) (a : ℕ),
      Function.update (Function.update x j a) j 0 = Function.update x j 0 := by
    intro x a; ext m; by_cases hm : m = j <;> simp [hm]
  have hupd_k0 : ∀ (x : Fin N → ℕ) (a : ℕ),
      Function.update (Function.update x k a) k 0 = Function.update x k 0 := by
    intro x a; ext m; by_cases hm : m = k <;> simp [hm]
  have hAjk_indep_j : ∀ (x : Fin N → ℕ) (a : ℕ), Ajk (Function.update x j a) = Ajk x :=
    fun x a ↦ by dsimp [Ajk]; rw [hupd_j0]
  have hAkj_indep_j : ∀ (x : Fin N → ℕ) (a : ℕ), Akj (Function.update x j a) = Akj x :=
    fun x a ↦ by dsimp [Akj]; rw [hupd_j0]
  have hAjk_indep_k : ∀ (x : Fin N → ℕ) (a : ℕ), Ajk (Function.update x k a) = Ajk x :=
    fun x a ↦ by
      dsimp [Ajk]
      rw [Function.update_comm (Ne.symm hjk) _ _ _, hupd_k0,
        Function.update_comm hjk (0 : ℕ) (0 : ℕ) x]
  have hAkj_indep_k : ∀ (x : Fin N → ℕ) (a : ℕ), Akj (Function.update x k a) = Akj x :=
    fun x a ↦ by
      dsimp [Akj]
      rw [Function.update_comm (Ne.symm hjk) _ _ _, hupd_k0,
        Function.update_comm hjk (0 : ℕ) (0 : ℕ) x]
  have hsumm_pair : ∀ (H : (Fin N → ℕ) → ℝ), (∃ C, ∀ x, |H x| ≤ C) →
      Summable (fun x : Fin N → ℕ ↦
        (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * H x) :=
    fun _ hH ↦ summable_iidPMF_pair_mul hν hjk hH
  have hvanish_j : ∀ (G : (Fin N → ℕ) → ℝ), (∃ C, ∀ x, |G x| ≤ C) →
      (∀ x a, G (Function.update x j a) = G x) →
      ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * G x = 0 :=
    fun _ hC hG ↦ tsum_iidPMF_pair_centered_left_eq_zero hν hjk hC hG
  have hvanish_k : ∀ (G : (Fin N → ℕ) → ℝ), (∃ C, ∀ x, |G x| ≤ C) →
      (∀ x a, G (Function.update x k a) = G x) →
      ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * G x = 0 :=
    fun _ hC hG ↦ tsum_iidPMF_pair_centered_right_eq_zero hν hjk hC hG
  -- Expand `A x j * A x k = G₀ x + rAj x * rAk x` where `G₀` is a sum of 8 vanishing terms
  let G₀ : (Fin N → ℕ) → ℝ := fun x ↦
    (Ajk x + dAj x) * (Akj x + dAk x) + rAj x * (Akj x + dAk x) + (Ajk x + dAj x) * rAk x
  have hdecomp : ∀ x, A x j * A x k = G₀ x + rAj x * rAk x := by
    intro x
    dsimp only [G₀, dAj, dAk, rAj, rAk]
    ring
  have hG₀_zero :
      ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * G₀ x = 0 := by
    have hG₀_split : ∀ x, G₀ x =
        ((Ajk x + dAj x + rAj x) * (Akj x + dAk x)) + ((Ajk x + dAj x) * rAk x) := by
      intro x; dsimp only [G₀]; ring
    have h1 :
        ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
          ((Ajk x + dAj x + rAj x) * (Akj x + dAk x)) = 0 := by
      apply hvanish_j
      · refine ⟨6, fun x ↦ ?_⟩
        dsimp only [Ajk, dAj, rAj, Akj, dAk]
        have b1 := hA_bound x j
        have b2 := hA_bound (Function.update x k 0) j
        have b3 := hA_bound (Function.update (Function.update x j 0) k 0) j
        have b4 := hA_bound (Function.update x j 0) k
        have b5 := hA_bound (Function.update (Function.update x j 0) k 0) k
        have h1' : |A (Function.update (Function.update x j 0) k 0) j +
            (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j) +
            (A x j - A (Function.update x k 0) j)| ≤ 1 := by
          have : A (Function.update (Function.update x j 0) k 0) j +
              (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j) +
              (A x j - A (Function.update x k 0) j) = A x j := by ring
          rw [this]; exact b1
        have h2' : |A (Function.update (Function.update x j 0) k 0) k +
            (A (Function.update x j 0) k -
              A (Function.update (Function.update x j 0) k 0) k)| ≤ 6 := by
          have htri := abs_add_le (A (Function.update (Function.update x j 0) k 0) k)
            (A (Function.update x j 0) k - A (Function.update (Function.update x j 0) k 0) k)
          have hsub := abs_sub_le (A (Function.update x j 0) k) 0
            (A (Function.update (Function.update x j 0) k 0) k)
          simp only [sub_zero, zero_sub, abs_neg] at hsub
          linarith
        rw [abs_mul]
        nlinarith [abs_nonneg (A (Function.update (Function.update x j 0) k 0) j +
            (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j) +
            (A x j - A (Function.update x k 0) j)),
          abs_nonneg (A (Function.update (Function.update x j 0) k 0) k +
            (A (Function.update x j 0) k - A (Function.update (Function.update x j 0) k 0) k))]
      · intro x a
        dsimp only [Ajk, dAj, rAj, Akj, dAk]
        rw [hAj_indep x a, hAj_k_indep_j x a, hupd_j0 x a]
    have h2 :
        ∑' x : Fin N → ℕ, (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
          ((Ajk x + dAj x) * rAk x) = 0 := by
      apply hvanish_k
      · refine ⟨4, fun x ↦ ?_⟩
        dsimp only [Ajk, dAj, rAk]
        have b1 := hA_bound (Function.update x k 0) j
        have b2 := hA_bound x k
        have b3 := hA_bound (Function.update x j 0) k
        have h1' : |A (Function.update (Function.update x j 0) k 0) j +
            (A (Function.update x k 0) j -
              A (Function.update (Function.update x j 0) k 0) j)| ≤ 1 := by
          have : A (Function.update (Function.update x j 0) k 0) j +
              (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j) =
              A (Function.update x k 0) j := by ring
          rw [this]; exact b1
        have h2' : |A x k - A (Function.update x j 0) k| ≤ 4 := by
          have hsub := abs_sub_le (A x k) 0 (A (Function.update x j 0) k)
          simp only [sub_zero, zero_sub, abs_neg] at hsub
          linarith
        rw [abs_mul]
        nlinarith [abs_nonneg (A (Function.update (Function.update x j 0) k 0) j +
            (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j)),
          abs_nonneg (A x k - A (Function.update x j 0) k)]
      · intro x a
        dsimp only [Ajk, dAj, rAk]
        rw [hAk_indep x a, hAk_j_indep_k x a,
          Function.update_comm (Ne.symm hjk) a 0 x, hupd_k0 x a,
          Function.update_comm hjk (0 : ℕ) (0 : ℕ) x]
        ring
    have hs1 := hsumm_pair (fun x ↦ (Ajk x + dAj x + rAj x) * (Akj x + dAk x))
      ⟨6, fun x ↦ by
        dsimp only [Ajk, dAj, rAj, Akj, dAk]
        have : A (Function.update (Function.update x j 0) k 0) j +
            (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j) +
            (A x j - A (Function.update x k 0) j) = A x j := by ring
        rw [this, abs_mul]
        have b1 := hA_bound x j
        have b4 := hA_bound (Function.update x j 0) k
        have b5 := hA_bound (Function.update (Function.update x j 0) k 0) k
        have h2' : |A (Function.update (Function.update x j 0) k 0) k +
            (A (Function.update x j 0) k -
              A (Function.update (Function.update x j 0) k 0) k)| ≤ 6 := by
          have htri := abs_add_le (A (Function.update (Function.update x j 0) k 0) k)
            (A (Function.update x j 0) k - A (Function.update (Function.update x j 0) k 0) k)
          have hsub := abs_sub_le (A (Function.update x j 0) k) 0
            (A (Function.update (Function.update x j 0) k 0) k)
          simp only [sub_zero, zero_sub, abs_neg] at hsub
          linarith
        nlinarith [abs_nonneg (A x j),
          abs_nonneg (A (Function.update (Function.update x j 0) k 0) k +
            (A (Function.update x j 0) k - A (Function.update (Function.update x j 0) k 0) k))]⟩
    have hs2 := hsumm_pair (fun x ↦ (Ajk x + dAj x) * rAk x)
      ⟨4, fun x ↦ by
        dsimp only [Ajk, dAj, rAk]
        have : A (Function.update (Function.update x j 0) k 0) j +
            (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j) =
            A (Function.update x k 0) j := by ring
        rw [this, abs_mul]
        have b1 := hA_bound (Function.update x k 0) j
        have b2 := hA_bound x k
        have b3 := hA_bound (Function.update x j 0) k
        have h2' : |A x k - A (Function.update x j 0) k| ≤ 4 := by
          have hsub := abs_sub_le (A x k) 0 (A (Function.update x j 0) k)
          simp only [sub_zero, zero_sub, abs_neg] at hsub
          linarith
        nlinarith [abs_nonneg (A (Function.update x k 0) j),
          abs_nonneg (A x k - A (Function.update x j 0) k)]⟩
    have hG₀_eq :
        (fun x : Fin N → ℕ ↦ (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * G₀ x) =
        (fun x : Fin N → ℕ ↦
          (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
            ((Ajk x + dAj x + rAj x) * (Akj x + dAk x)) +
          (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) *
            ((Ajk x + dAj x) * rAk x)) := by
      ext x; rw [hG₀_split x]; ring
    rw [hG₀_eq, Summable.tsum_add hs1 hs2, h1, h2, add_zero]
  have hsG₀ := hsumm_pair G₀ ⟨10, fun x ↦ by
    have hG₀x : G₀ x = (Ajk x + dAj x + rAj x) * (Akj x + dAk x) + (Ajk x + dAj x) * rAk x := by
      dsimp only [G₀]; ring
    rw [hG₀x]
    have htri := abs_add_le ((Ajk x + dAj x + rAj x) * (Akj x + dAk x)) ((Ajk x + dAj x) * rAk x)
    have h1' : |(Ajk x + dAj x + rAj x) * (Akj x + dAk x)| ≤ 6 := by
      dsimp only [Ajk, dAj, rAj, Akj, dAk]
      have : A (Function.update (Function.update x j 0) k 0) j +
          (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j) +
          (A x j - A (Function.update x k 0) j) = A x j := by ring
      rw [this, abs_mul]
      have b1 := hA_bound x j
      have b4 := hA_bound (Function.update x j 0) k
      have b5 := hA_bound (Function.update (Function.update x j 0) k 0) k
      have h2' : |A (Function.update (Function.update x j 0) k 0) k +
          (A (Function.update x j 0) k -
            A (Function.update (Function.update x j 0) k 0) k)| ≤ 6 := by
        have htri2 := abs_add_le (A (Function.update (Function.update x j 0) k 0) k)
          (A (Function.update x j 0) k - A (Function.update (Function.update x j 0) k 0) k)
        have hsub2 := abs_sub_le (A (Function.update x j 0) k) 0
          (A (Function.update (Function.update x j 0) k 0) k)
        simp only [sub_zero, zero_sub, abs_neg] at hsub2
        linarith
      nlinarith [abs_nonneg (A x j),
        abs_nonneg (A (Function.update (Function.update x j 0) k 0) k +
          (A (Function.update x j 0) k - A (Function.update (Function.update x j 0) k 0) k))]
    have h2' : |(Ajk x + dAj x) * rAk x| ≤ 4 := by
      dsimp only [Ajk, dAj, rAk]
      have : A (Function.update (Function.update x j 0) k 0) j +
          (A (Function.update x k 0) j - A (Function.update (Function.update x j 0) k 0) j) =
          A (Function.update x k 0) j := by ring
      rw [this, abs_mul]
      have b1 := hA_bound (Function.update x k 0) j
      have b2 := hA_bound x k
      have b3 := hA_bound (Function.update x j 0) k
      have h3' : |A x k - A (Function.update x j 0) k| ≤ 4 := by
        have hsub2 := abs_sub_le (A x k) 0 (A (Function.update x j 0) k)
        simp only [sub_zero, zero_sub, abs_neg] at hsub2
        linarith
      nlinarith [abs_nonneg (A (Function.update x k 0) j),
        abs_nonneg (A x k - A (Function.update x j 0) k)]
    linarith⟩
  have hsr := hsumm_pair (fun x ↦ rAj x * rAk x) ⟨4, fun x ↦ by
    dsimp only [rAj, rAk]
    have b1 := hA_bound x j
    have b2 := hA_bound (Function.update x k 0) j
    have b3 := hA_bound x k
    have b4 := hA_bound (Function.update x j 0) k
    have h1' : |A x j - A (Function.update x k 0) j| ≤ 2 := by
      have hsub := abs_sub_le (A x j) 0 (A (Function.update x k 0) j)
      simp only [sub_zero, zero_sub, abs_neg] at hsub
      linarith
    have h2' : |A x k - A (Function.update x j 0) k| ≤ 2 := by
      have hsub := abs_sub_le (A x k) 0 (A (Function.update x j 0) k)
      simp only [sub_zero, zero_sub, abs_neg] at hsub
      linarith
    rw [abs_mul]
    nlinarith [abs_nonneg (A x j - A (Function.update x k 0) j),
      abs_nonneg (A x k - A (Function.update x j 0) k)]⟩
  have htot_eq :
      (fun x : Fin N → ℕ ↦
        (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * (A x j * A x k)) =
      (fun x : Fin N → ℕ ↦
        (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * G₀ x +
        (iidPMF N ν x).toReal * ((x j : ℝ) - R₀) * ((x k : ℝ) - R₀) * (rAj x * rAk x)) := by
    ext x; rw [hdecomp x]; ring
  rw [htot_eq, Summable.tsum_add hsG₀ hsr, hG₀_zero, zero_add]


end

end Papers.arxiv_2212_04545

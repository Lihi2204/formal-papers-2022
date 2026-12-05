module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import Papers.arxiv_2210_08543.ErrataAndBallot
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Pitman's Discrete Brownian Meander Central Measure (`arXiv:2210.08543`)

Lean 4 formalization of Pitman's discrete Brownian meander central measure construction in
Section 3.2 of A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`, `main.tex`, lines 200–206, before
`\end{document}`), under standard Lean axioms:

- `meanderKernel`, `instIsMarkovKernelMeanderKernel`, `meanderInitMeasure`,
  `instIsProbabilityMeasureMeanderInit`, `meanderMeasure`, `meanderMeasure_def`,
  `instIsProbabilityMeasureMeanderMeasure`: construction of the discrete Brownian meander on
  `ℕ → Fin 2` via `ProbabilityTheory.Kernel.trajMeasure`.
- `meanderMeasure_prefixCyl`: exact cylinder weights `(2 * count_1(w) - m + 1) / 2 ^ m` on
  lattice prefixes `w : Fin m → Fin 2` and `0` otherwise.
- `isLatticeCentral_meanderMeasure`: proof that `meanderMeasure` is concentrated on
  `latticeSequences (Fin 2)` and has uniform conditional distribution on equal-multiset
  prefixes (`IsLatticeCentral (Fin 2) meanderMeasure`).
- `hasEmpiricalFreqs_meanderMeasure`: proof via fourth-moment concentration and Borel–Cantelli
  that `meanderMeasure` has almost-sure empirical frequencies `(1 / 2, 1 / 2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology
/-! ### 3. Pitman's discrete Brownian meander central measure (Section 3.2) -/

section BrownianMeander

private def meanderStepProb (n : ℕ) (u : Π _ : Finset.Iic n, Fin 2) (b : Fin 2) : ℝ :=
  let k := (Finset.univ.filter fun i : Finset.Iic n ↦ u i = 1).card
  if n + 1 ≤ 2 * k then
    if b = 1 then ((2 * k - n + 1 : ℕ) : ℝ) / (2 * ((2 * k - n : ℕ) : ℝ))
    else ((2 * k - n - 1 : ℕ) : ℝ) / (2 * ((2 * k - n : ℕ) : ℝ))
  else
    if b = 1 then 1 else 0

private theorem meanderStepProb_nonneg (n : ℕ) (u : Π _ : Finset.Iic n, Fin 2) (b : Fin 2) :
    0 ≤ meanderStepProb n u b := by
  dsimp only [meanderStepProb]; split_ifs <;> positivity

private theorem meanderStepProb_sum_ofReal_eq_one (n : ℕ) (u : Π _ : Finset.Iic n, Fin 2) :
    ∑ b : Fin 2, ENNReal.ofReal (meanderStepProb n u b) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ meanderStepProb_nonneg n u b),
    ENNReal.ofReal_eq_one]
  simp only [Fin.sum_univ_two, meanderStepProb, zero_ne_one, ↓reduceIte]
  split_ifs with hnk
  · set k := (Finset.univ.filter fun i : Finset.Iic n ↦ u i = 1).card
    have hge1 : 1 ≤ 2 * k - n := by omega
    have hnum_real :
        ((2 * k - n - 1 : ℕ) : ℝ) + ((2 * k - n + 1 : ℕ) : ℝ) =
          2 * ((2 * k - n : ℕ) : ℝ) := by exact_mod_cast (show _ = _ by omega)
    have hden : (2 * ((2 * k - n : ℕ) : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < ((2 * k - n : ℕ) : ℝ) := Nat.cast_pos.mpr hge1; positivity
    rw [← add_div, hnum_real, div_self hden]
  · norm_num

private def meanderStepPMF (n : ℕ) (u : Π _ : Finset.Iic n, Fin 2) : PMF (Fin 2) :=
  PMF.ofFintype (fun b : Fin 2 ↦ ENNReal.ofReal (meanderStepProb n u b))
    (meanderStepProb_sum_ofReal_eq_one n u)

/-- One-step Doob `h`-transform Markov transition kernel at time `n` for Pitman's discrete
Brownian meander on `Fin 2`. -/
def meanderKernel (n : ℕ) : Kernel (Π _ : Finset.Iic n, Fin 2) (Fin 2) :=
  Kernel.ofFunOfCountable fun u ↦ (meanderStepPMF n u).toMeasure

/-- `meanderKernel n` is a Markov kernel for every `n : ℕ`. -/
instance instIsMarkovKernelMeanderKernel (n : ℕ) : IsMarkovKernel (meanderKernel n) :=
  ⟨fun u ↦ by change IsProbabilityMeasure ((meanderStepPMF n u).toMeasure); infer_instance⟩

/-- Initial distribution `δ_1` on `Fin 2` for Pitman's discrete Brownian meander. -/
def meanderInitMeasure : Measure (Fin 2) := Measure.dirac (1 : Fin 2)

/-- `meanderInitMeasure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureMeanderInit :
    IsProbabilityMeasure meanderInitMeasure := by rw [meanderInitMeasure]; infer_instance

/-- Pitman's discrete Brownian meander measure on `ℕ → Fin 2`, constructed via Ionescu–Tulcea
from `meanderInitMeasure` and `meanderKernel`. -/
def meanderMeasure : Measure (ℕ → Fin 2) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ Fin 2) meanderInitMeasure meanderKernel

/-- Definitional unfolding of `meanderMeasure`. -/
theorem meanderMeasure_def :
    meanderMeasure =
      Kernel.trajMeasure (X := fun _ : ℕ ↦ Fin 2) meanderInitMeasure meanderKernel := by rfl

/-- `meanderMeasure` is a probability measure on `ℕ → Fin 2`. -/
instance instIsProbabilityMeasureMeanderMeasure : IsProbabilityMeasure meanderMeasure := by
  rw [meanderMeasure_def]; infer_instance

private def finSuccToIic {n : ℕ} (w : Fin (n + 1) → Fin 2) : Π _ : Finset.Iic n, Fin 2 :=
  fun i ↦ w ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩

private theorem frestrictLe_preimage_singleton {n : ℕ} (w : Fin (n + 1) → Fin 2) :
    (Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin 2) n) ⁻¹' {finSuccToIic w} = prefixCyl w := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_prefixCyl, funext_iff,
    Preorder.frestrictLe_apply, finSuccToIic]
  refine ⟨fun h i ↦ ?_, fun h i ↦ h ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩⟩
  have h1 := h ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩
  simpa using h1

private theorem meanderMeasure_Iic_singleton (n : ℕ) (w : Fin (n + 1) → Fin 2) :
    let _ := Classical.dec (IsLatticePrefix w)
    meanderMeasure (prefixCyl w) =
      if IsLatticePrefix w then
        ENNReal.ofReal (((2 * Multiset.count 1 (prefixMultiset w) - (n + 1) + 1 : ℕ) : ℝ) /
          (2 : ℝ) ^ (n + 1))
      else 0 := by
  classical
  induction n with
  | zero =>
    rw [← frestrictLe_preimage_singleton w,
      ← Measure.map_apply (Preorder.measurable_frestrictLe 0) (measurableSet_singleton _),
      meanderMeasure_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      meanderInitMeasure, Measure.map_dirac' (MeasurableEquiv.measurable _) _,
      Measure.dirac_apply _ _]
    have hlat : IsLatticePrefix w ↔ w 0 = 1 := by
      rw [isLatticePrefix_fin2_iff]
      refine ⟨fun h ↦ by
        have h1 := h 1 le_rfl; by_contra hne; have h0 := fin2_eq_zero_of_ne_one hne
        have hemp : (Finset.univ.filter fun i : Fin 1 ↦ (i : ℕ) < 1 ∧ w i = 1) = ∅ := by
          ext i; fin_cases i; simp [h0]
        rw [hemp, Finset.card_empty] at h1; omega, fun hw1 m hm ↦ ?_⟩
      cases m with
      | zero => simp
      | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0
        have huniv : (Finset.univ.filter fun i : Fin 1 ↦ (i : ℕ) < 1 ∧ w i = 1) = Finset.univ := by
          ext i; fin_cases i; simp [hw1]
        rw [huniv, Finset.card_univ, Fintype.card_fin]; omega
    have heq : (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin 2)).symm (1 : Fin 2) =
        finSuccToIic w ↔ w 0 = 1 := by
      simp only [funext_iff, MeasurableEquiv.piUnique_symm_apply, finSuccToIic]
      refine ⟨fun h ↦ (h ⟨0, Finset.mem_Iic.mpr le_rfl⟩).symm, fun h i ↦ ?_⟩
      rcases i with ⟨idx, hi⟩; have hidx : idx = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hi)
      subst hidx; exact h.symm
    by_cases hw1 : w 0 = 1
    · have hl := hlat.mpr hw1
      have hcnt : Multiset.count 1 (prefixMultiset w) = 1 := by
        rw [count_prefixMultiset]
        have huniv : (Finset.univ.filter fun i : Fin 1 ↦ w i = 1) = Finset.univ := by
          ext i; fin_cases i; simp [hw1]
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      simp only [hl, ↓reduceIte, hcnt, MeasurableEquiv.piUnique_symm_apply,
        Set.indicator_singleton, Pi.one_apply]
      rw [show uniqueElim (1 : Fin 2) = finSuccToIic w from heq.mpr hw1, Pi.single_eq_same]
      norm_num
    · have hl : ¬ IsLatticePrefix w := fun h ↦ hw1 (hlat.mp h)
      simp only [hl, ↓reduceIte, MeasurableEquiv.piUnique_symm_apply,
        Set.indicator_singleton, Pi.one_apply]
      exact Pi.single_eq_of_ne (fun h ↦ hw1 (heq.mp h)) _
  | succ n ih =>
    let v : Fin (n + 1) → Fin 2 := Fin.init w
    let b : Fin 2 := w (Fin.last (n + 1))
    have hw_eq : (Fin.snoc v b : Fin (n + 2) → Fin 2) = w := Fin.snoc_init_self w
    have hstep : meanderMeasure (prefixCyl w) =
        meanderMeasure (prefixCyl v) * meanderKernel n (finSuccToIic v) {b} := by
      have hmap :
          (meanderMeasure.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin 2) (n + 1))) =
            (Kernel.partialTraj (X := fun _ : ℕ ↦ Fin 2) meanderKernel n (n + 1)) ∘ₘ
              (meanderMeasure.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin 2) n)) := by
        rw [meanderMeasure_def, Kernel.trajMeasure,
          Measure.map_comp _ _ (Preorder.measurable_frestrictLe (n + 1)),
          Measure.map_comp _ _ (Preorder.measurable_frestrictLe n),
          Kernel.traj_map_frestrictLe, Kernel.traj_map_frestrictLe,
          Kernel.partialTraj_succ_eq_comp zero_le, Measure.comp_assoc]
      rw [← frestrictLe_preimage_singleton w,
        ← Measure.map_apply (Preorder.measurable_frestrictLe (n + 1)) (measurableSet_singleton _),
        hmap, Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
        ← frestrictLe_preimage_singleton v,
        ← Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton _)]
      have hpt : ∀ u : Π _ : Finset.Iic n, Fin 2,
          Kernel.partialTraj (X := fun _ : ℕ ↦ Fin 2) meanderKernel n (n + 1) u
            {finSuccToIic w} =
            Set.indicator {finSuccToIic v} (fun u' ↦ meanderKernel n u' {b}) u := by
        intro u
        have hmeas : Measurable (IicProdIoc (X := fun _ : ℕ ↦ Fin 2) n (n + 1)) :=
          (MeasurableEquiv.IicProdIoc (X := fun _ : ℕ ↦ Fin 2) (Nat.le_succ n)).measurable
        rw [Kernel.partialTraj_succ_self,
          Kernel.map_apply' _ hmeas _ (measurableSet_singleton _)]
        have hpre :
            (IicProdIoc (X := fun _ : ℕ ↦ Fin 2) n (n + 1)) ⁻¹' {finSuccToIic w} =
              {finSuccToIic v} ×ˢ
                {MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Fin 2) n b} := by
          ext ⟨u₁, u₂⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, funext_iff,
            IicProdIoc, finSuccToIic]
          refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu₁, hu₂⟩ ⟨idx, hidx⟩ ↦ ?_⟩
          · have hi := h ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩
            simp only [Finset.mem_Iic.mp i.2, ↓reduceDIte] at hi
            simpa [v, Fin.init] using hi
          · have hj := h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
            simp only [Nat.not_succ_le_self, ↓reduceDIte] at hj
            rcases j with ⟨jval, hjmem⟩
            rw [Finset.mem_Ioc] at hjmem
            have hj_eq : jval = n + 1 := by omega
            subst hj_eq; exact hj
          · by_cases hle : idx ≤ n
            · simp only [hle, ↓reduceDIte]
              simpa [v, Fin.init] using hu₁ ⟨idx, Finset.mem_Iic.mpr hle⟩
            · simp only [hle, ↓reduceDIte]
              have hidx_eq : idx = n + 1 := by have := Finset.mem_Iic.mp hidx; omega
              subst hidx_eq; exact hu₂ ⟨n + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self n, le_rfl⟩⟩
        rw [hpre, Kernel.prod_apply_prod,
          Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
          Kernel.map_apply' _
            (MeasurableEquiv.measurable
              (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Fin 2) n)) _
            (measurableSet_singleton _)]
        have hpre2 : (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Fin 2) n) ⁻¹'
            {MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Fin 2) n b} = {b} := by
          ext c
          simp [(MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ Fin 2) n).injective.eq_iff]
        rw [hpre2]
        by_cases hu : u = finSuccToIic v
        · subst hu; simp
        · simp [hu]
      simp_rw [hpt]
      rw [lintegral_indicator (measurableSet_singleton _), MeasureTheory.lintegral_singleton]
      exact mul_comm _ _
    rw [hstep, ih v]
    have hlat_w : IsLatticePrefix w ↔
        IsLatticePrefix v ∧ n + 2 ≤ 2 * Multiset.count 1 (prefixMultiset w) :=
      hw_eq ▸ isLatticePrefix_snoc_iff v b
    have hcnt_w : Multiset.count 1 (prefixMultiset w) =
        Multiset.count 1 (prefixMultiset v) + if b = 1 then 1 else 0 :=
      hw_eq ▸ count_one_prefixMultiset_snoc v b
    have hcnt_u : (Finset.univ.filter fun i : Finset.Iic n ↦ finSuccToIic v i = 1).card =
        Multiset.count 1 (prefixMultiset v) := by
      rw [count_prefixMultiset]
      refine Finset.card_bij (fun i _ ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
    by_cases hv : IsLatticePrefix v
    · simp only [hv, ↓reduceIte]
      set k := Multiset.count 1 (prefixMultiset v)
      have hnk : n + 1 ≤ 2 * k := by
        have hle := (isLatticePrefix_fin2_iff v).mp hv (n + 1) le_rfl
        have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) < n + 1 ∧ v i = 1) =
            Finset.univ.filter fun i : Fin (n + 1) ↦ v i = 1 := by
          ext i; simp [Nat.le_of_lt_succ i.2]
        rw [hfilt, ← count_prefixMultiset] at hle; exact hle
      have hk_kern : meanderKernel n (finSuccToIic v) {b} =
          ENNReal.ofReal (meanderStepProb n (finSuccToIic v) b) := by
        change (meanderStepPMF n (finSuccToIic v)).toMeasure {b} = _
        rw [(meanderStepPMF n (finSuccToIic v)).toMeasure_apply_singleton b
          (measurableSet_singleton b), meanderStepPMF, PMF.ofFintype_apply]
      rw [hk_kern, ← ENNReal.ofReal_mul (by positivity)]
      simp only [meanderStepProb, hcnt_u, hnk, ↓reduceIte]
      by_cases hb : b = 1
      · simp only [hb, ↓reduceIte] at hcnt_w ⊢
        have hw_lat : IsLatticePrefix w := hlat_w.mpr ⟨hv, by omega⟩
        simp only [hw_lat, ↓reduceIte, hcnt_w]; congr 1
        rw [show 2 * (k + 1) - (n + 1 + 1) + 1 = 2 * k - n + 1 by omega,
          show 2 * k - n = 2 * k - (n + 1) + 1 by omega, pow_succ]
        have hpos : ((2 * k - (n + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp; ring
      · have hb0 : b = 0 := fin2_eq_zero_of_ne_one hb
        simp only [hb0, zero_ne_one, ↓reduceIte, add_zero] at hcnt_w ⊢
        rcases eq_or_lt_of_le hnk with heq | hlt
        · have hnotw : ¬ IsLatticePrefix w := fun hw ↦ by have := (hlat_w.mp hw).2; omega
          simp [hnotw, show 2 * k - n - 1 = 0 by omega]
        · have hw_lat : IsLatticePrefix w := hlat_w.mpr ⟨hv, by omega⟩
          simp only [hw_lat, ↓reduceIte, hcnt_w]; congr 1
          rw [show 2 * k - (n + 1 + 1) + 1 = 2 * k - n - 1 by omega,
            show 2 * k - n = 2 * k - (n + 1) + 1 by omega, pow_succ]
          have hpos : ((2 * k - (n + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp; ring
    · have hnotw : ¬ IsLatticePrefix w := fun hw ↦ hv (hlat_w.mp hw).1
      simp only [hv, hnotw, ↓reduceIte, zero_mul]

/-- **Cylinder weights of Pitman's discrete Brownian meander**: for every finite prefix
`w : Fin m → Fin 2`, `meanderMeasure (prefixCyl w)` equals `(2 * count_1(w) - m + 1) / 2 ^ m` when
`w` is a lattice prefix, and `0` otherwise. -/
theorem meanderMeasure_prefixCyl {m : ℕ} (w : Fin m → Fin 2) [Decidable (IsLatticePrefix w)] :
    meanderMeasure (prefixCyl w) =
      if IsLatticePrefix w then
        ENNReal.ofReal (((2 * Multiset.count 1 (prefixMultiset w) - m + 1 : ℕ) : ℝ) /
          (2 : ℝ) ^ m)
      else 0 := by
  classical
  cases m with
  | zero =>
    have huniv : prefixCyl w = Set.univ := by ext x; simp [mem_prefixCyl]
    have hlat : IsLatticePrefix w := by
      rw [isLatticePrefix_fin2_iff]; intro k hk; cases Nat.le_zero.mp hk; simp
    have hmult : prefixMultiset w = 0 := by simp [prefixMultiset_def]
    rw [huniv, measure_univ]
    simp [hlat, hmult]
  | succ n => convert meanderMeasure_Iic_singleton n w

private theorem prefixMultiset_append {n r : ℕ} (w : Fin n → Fin 2) (u : Fin r → Fin 2) :
    prefixMultiset (Fin.append w u) = prefixMultiset w + prefixMultiset u := by
  ext a
  rw [Multiset.count_add, count_prefixMultiset, count_prefixMultiset, count_prefixMultiset]
  have hdisj : Disjoint
      ((Finset.univ.filter fun j : Fin n ↦ w j = a).map (Fin.castAddEmb r))
      ((Finset.univ.filter fun j : Fin r ↦ u j = a).map (Fin.natAddEmb n)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rcases Finset.mem_map.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨j₂, _, heq⟩
    have hval := congrArg Fin.val heq
    simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd] at hval
    omega
  have hunion :
      ((Finset.univ.filter fun j : Fin n ↦ w j = a).map (Fin.castAddEmb r)) ∪
        ((Finset.univ.filter fun j : Fin r ↦ u j = a).map (Fin.natAddEmb n)) =
      Finset.univ.filter fun i : Fin (n + r) ↦ Fin.append w u i = a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_map, Fin.coe_castAddEmb, Fin.natAddEmb_apply]
    refine ⟨?_, fun hval ↦ ?_⟩
    · rintro (⟨j, hval, rfl⟩ | ⟨j, hval, rfl⟩)
      · simpa [Fin.append_left] using hval
      · simpa [Fin.append_right] using hval
    · by_cases hin : (i : ℕ) < n
      · left; refine ⟨⟨i.1, hin⟩, ?_, Fin.ext rfl⟩
        have hi_eq : (⟨(i : ℕ), hin⟩ : Fin n).castAdd r = i := Fin.ext rfl
        rw [← hi_eq, Fin.append_left] at hval; exact hval
      · right; have hir : (i : ℕ) - n < r := by have := i.2; omega
        refine ⟨⟨(i : ℕ) - n, hir⟩, ?_, Fin.ext (by dsimp [Fin.natAdd]; omega)⟩
        have hi_eq : Fin.natAdd n ⟨(i : ℕ) - n, hir⟩ = i :=
          Fin.ext (by dsimp [Fin.natAdd]; omega)
        rw [← hi_eq, Fin.append_right] at hval; exact hval
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private theorem isLatticePrefix_append_iff {n r : ℕ} {w₁ w₂ : Fin n → Fin 2}
    (hw₁ : IsLatticePrefix w₁) (hw₂ : IsLatticePrefix w₂)
    (hm : prefixMultiset w₁ = prefixMultiset w₂) (u : Fin r → Fin 2) :
    IsLatticePrefix (Fin.append w₁ u) ↔ IsLatticePrefix (Fin.append w₂ u) := by
  have hcnt_eq : Multiset.count 1 (prefixMultiset w₁) = Multiset.count 1 (prefixMultiset w₂) :=
    congrArg (Multiset.count 1) hm
  have haux : ∀ {v₁ v₂ : Fin n → Fin 2}, IsLatticePrefix v₂ →
      Multiset.count 1 (prefixMultiset v₁) = Multiset.count 1 (prefixMultiset v₂) →
      IsLatticePrefix (Fin.append v₁ u) → IsLatticePrefix (Fin.append v₂ u) := by
    intro v₁ v₂ hv₂ hcnt hv₁u
    rw [isLatticePrefix_fin2_iff] at hv₁u hv₂ ⊢
    intro m hm_le
    rcases le_or_gt m n with hmn | hmn
    · have h1 := hv₂ m hmn
      have hcard :
          (Finset.univ.filter fun i : Fin (n + r) ↦ (i : ℕ) < m ∧ Fin.append v₂ u i = 1).card =
            (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m ∧ v₂ j = 1).card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hmn⟩)
          (fun i hi ↦ by
            have hlt : (i : ℕ) < n := lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hmn
            have hi_eq : (⟨(i : ℕ), hlt⟩ : Fin n).castAdd r = i := Fin.ext rfl
            have hval := (Finset.mem_filter.mp hi).2.2
            rw [← hi_eq, Fin.append_left] at hval
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1, hval⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j hj ↦ ⟨j.castAdd r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hj).2.1, by
            rw [Fin.append_left]; exact (Finset.mem_filter.mp hj).2.2⟩, Fin.ext rfl⟩)
      rwa [hcard]
    · have hsplit : ∀ v : Fin n → Fin 2,
          (Finset.univ.filter fun i : Fin (n + r) ↦ (i : ℕ) < m ∧ Fin.append v u i = 1).card =
            Multiset.count 1 (prefixMultiset v) +
              (Finset.univ.filter fun j : Fin r ↦ n + (j : ℕ) < m ∧ u j = 1).card := by
        intro v
        rw [count_prefixMultiset]
        have hdisj : Disjoint
            ((Finset.univ.filter fun j : Fin n ↦ v j = 1).map (Fin.castAddEmb r))
            ((Finset.univ.filter fun j : Fin r ↦ n + (j : ℕ) < m ∧ u j = 1).map
              (Fin.natAddEmb n)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_map.mp h1 with ⟨j₁, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨j₂, _, heq⟩
          have hval := congrArg Fin.val heq
          simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd]
            at hval
          omega
        have hunion :
            ((Finset.univ.filter fun j : Fin n ↦ v j = 1).map (Fin.castAddEmb r)) ∪
              ((Finset.univ.filter fun j : Fin r ↦ n + (j : ℕ) < m ∧ u j = 1).map
                (Fin.natAddEmb n)) =
            Finset.univ.filter fun i : Fin (n + r) ↦ (i : ℕ) < m ∧ Fin.append v u i = 1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Fin.coe_castAddEmb, Fin.natAddEmb_apply]
          refine ⟨?_, fun ⟨him, hval⟩ ↦ ?_⟩
          · rintro (⟨j, hval, rfl⟩ | ⟨j, ⟨hjm, hval⟩, rfl⟩)
            · exact ⟨lt_trans j.2 hmn, by rw [Fin.append_left]; exact hval⟩
            · exact ⟨hjm, by rw [Fin.append_right]; exact hval⟩
          · by_cases hin : (i : ℕ) < n
            · left; refine ⟨⟨i.1, hin⟩, ?_, Fin.ext rfl⟩
              have hi_eq : (⟨(i : ℕ), hin⟩ : Fin n).castAdd r = i := Fin.ext rfl
              rw [← hi_eq, Fin.append_left] at hval; exact hval
            · right; have hir : (i : ℕ) - n < r := by have := i.2; omega
              have him' : n + ((⟨(i : ℕ) - n, hir⟩ : Fin r) : ℕ) < m := by dsimp; omega
              refine ⟨⟨(i : ℕ) - n, hir⟩, ⟨him', ?_⟩,
                Fin.ext (by dsimp [Fin.natAdd]; omega)⟩
              have hi_eq : Fin.natAdd n ⟨(i : ℕ) - n, hir⟩ = i :=
                Fin.ext (by dsimp [Fin.natAdd]; omega)
              rw [← hi_eq, Fin.append_right] at hval; exact hval
        rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      have h1 := hv₁u m hm_le
      rw [hsplit v₁, hcnt, ← hsplit v₂] at h1
      exact h1
  exact ⟨haux hw₂ hcnt_eq, haux hw₁ hcnt_eq.symm⟩

/-- **Section 3.2 (`main.tex`, lines 202–206)**: Pitman's discrete Brownian meander `meanderMeasure`
is a lattice-central measure on `Fin 2`. -/
theorem isLatticeCentral_meanderMeasure : IsLatticeCentral (Fin 2) meanderMeasure := by
  classical
  rw [isLatticeCentral_iff]
  refine ⟨?_, ?_⟩
  · have hcompl :
        (latticeSequences (Fin 2))ᶜ ⊆
          ⋃ (n : ℕ) (w ∈ (Finset.univ : Finset (Fin n → Fin 2)).filter
            fun w ↦ ¬ IsLatticePrefix w), prefixCyl w := by
      intro x hx
      rw [Set.mem_compl_iff, mem_latticeSequences, isLatticeSeq_iff] at hx
      push Not at hx
      obtain ⟨a, b, hba, n, hlt⟩ := hx
      rw [Set.mem_iUnion]; refine ⟨n, ?_⟩; rw [Set.mem_iUnion₂]
      refine ⟨fun i : Fin n ↦ x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        mem_prefixCyl.mpr fun _ ↦ rfl⟩
      intro hw
      have hle := (isLatticePrefix_iff _).mp hw hba n le_rfl
      have hcnt : ∀ c : Fin 2,
          (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n ∧ x i = c).card =
            prefixCount x n c := fun c ↦ by
        rw [prefixCount_def]
        refine Finset.card_bij (fun i _ ↦ (i : ℕ))
          (fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦
          ⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_range.mp (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩, rfl⟩
      rw [hcnt b, hcnt a] at hle; omega
    refine measure_mono_null hcompl (measure_iUnion_null fun n ↦ measure_iUnion_null fun w ↦ ?_)
    by_cases hw : ¬ IsLatticePrefix w
    · have hmem : w ∈ (Finset.univ : Finset (Fin n → Fin 2)).filter
          fun w ↦ ¬ IsLatticePrefix w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      simp [hmem, meanderMeasure_prefixCyl, hw]
    · have hnmem : w ∉ (Finset.univ : Finset (Fin n → Fin 2)).filter
          fun w ↦ ¬ IsLatticePrefix w := fun h ↦ hw (Finset.mem_filter.mp h).2
      simp [hnmem]
  · intro n w₁ w₂ hw₁ hw₂ hm B hB
    let μ₁ : Measure (ℕ → Fin 2) := (meanderMeasure.restrict (prefixCyl w₁)).map (shiftTail n)
    let μ₂ : Measure (ℕ → Fin 2) := (meanderMeasure.restrict (prefixCyl w₂)).map (shiftTail n)
    have hμ₁ : μ₁ B = meanderMeasure (prefixCyl w₁ ∩ (shiftTail n) ⁻¹' B) := by
      rw [Measure.map_apply (measurable_shiftTail n) hB,
        Measure.restrict_apply ((measurable_shiftTail n) hB), Set.inter_comm]
    have hμ₂ : μ₂ B = meanderMeasure (prefixCyl w₂ ∩ (shiftTail n) ⁻¹' B) := by
      rw [Measure.map_apply (measurable_shiftTail n) hB,
        Measure.restrict_apply ((measurable_shiftTail n) hB), Set.inter_comm]
    rw [← hμ₁, ← hμ₂]
    suffices hμ_eq : μ₁ = μ₂ by rw [hμ_eq]
    refine measure_eq_of_fin_marginals_eq fun r S _ ↦ ?_
    have hsingleton : ∀ u : Fin r → Fin 2,
        μ₁.map (prefixProj (Fin 2) r) {u} = μ₂.map (prefixProj (Fin 2) r) {u} := by
      intro u
      have hpre_eq : ∀ w : Fin n → Fin 2,
          prefixCyl w ∩ (shiftTail n) ⁻¹' ((prefixProj (Fin 2) r) ⁻¹' {u}) =
            prefixCyl (Fin.append w u) := by
        intro w; ext x
        simp only [Set.mem_inter_iff, mem_prefixCyl, Set.mem_preimage, Set.mem_singleton_iff,
          funext_iff, prefixProj_apply, shiftTail_apply]
        refine ⟨fun ⟨hw, hu⟩ ⟨idx, hidx⟩ ↦ ?_, fun hwu ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
        · by_cases hin : idx < n
          · have hi_eq : (⟨idx, hin⟩ : Fin n).castAdd r = ⟨idx, hidx⟩ := Fin.ext rfl
            rw [← hi_eq, Fin.append_left]; exact hw ⟨idx, hin⟩
          · have hir : idx - n < r := by omega
            have hi_eq : Fin.natAdd n ⟨idx - n, hir⟩ = ⟨idx, hidx⟩ :=
              Fin.ext (by dsimp [Fin.natAdd]; omega)
            rw [← hi_eq, Fin.append_right]
            have hsub : n + (idx - n) = idx := by omega
            simpa [hsub] using hu ⟨idx - n, hir⟩
        · simpa [Fin.append_left] using hwu (i.castAdd r)
        · simpa [Fin.append_right] using hwu (Fin.natAdd n j)
      rw [Measure.map_apply (measurable_prefixProj r) (measurableSet_singleton u),
        Measure.map_apply (measurable_prefixProj r) (measurableSet_singleton u),
        Measure.map_apply (measurable_shiftTail n)
          ((measurable_prefixProj r) (measurableSet_singleton u)),
        Measure.map_apply (measurable_shiftTail n)
          ((measurable_prefixProj r) (measurableSet_singleton u)),
        Measure.restrict_apply ((measurable_shiftTail n)
          ((measurable_prefixProj r) (measurableSet_singleton u))),
        Measure.restrict_apply ((measurable_shiftTail n)
          ((measurable_prefixProj r) (measurableSet_singleton u))),
        Set.inter_comm _ (prefixCyl w₁), Set.inter_comm _ (prefixCyl w₂),
        hpre_eq w₁, hpre_eq w₂, meanderMeasure_prefixCyl, meanderMeasure_prefixCyl]
      have hmult_app : prefixMultiset (Fin.append w₁ u) = prefixMultiset (Fin.append w₂ u) := by
        rw [prefixMultiset_append, prefixMultiset_append, hm]
      have hlat_app := isLatticePrefix_append_iff hw₁ hw₂ hm u
      by_cases hl : IsLatticePrefix (Fin.append w₁ u)
      · have hl2 : IsLatticePrefix (Fin.append w₂ u) := hlat_app.mp hl
        simp [hl, hl2, hmult_app]
      · have hl2 : ¬ IsLatticePrefix (Fin.append w₂ u) := fun h ↦ hl (hlat_app.mpr h)
        simp [hl, hl2]
    have hS_eq : S = ⋃ u ∈ S.toFinite.toFinset, ({u} : Set (Fin r → Fin 2)) := by ext u; simp
    rw [hS_eq, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun u _ ↦ measurableSet_singleton u),
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun u _ ↦ measurableSet_singleton u)]
    exact Finset.sum_congr rfl fun u _ ↦ hsingleton u

private def walkHeight {n : ℕ} (w : Fin n → Fin 2) : ℤ :=
  2 * (Multiset.count 1 (prefixMultiset w) : ℤ) - n

private theorem walkHeight_snoc {n : ℕ} (v : Fin n → Fin 2) (b : Fin 2) :
    walkHeight (Fin.snoc v b : Fin (n + 1) → Fin 2) = walkHeight v + if b = 1 then 1 else -1 := by
  simp only [walkHeight, count_one_prefixMultiset_snoc]
  split_ifs <;> push_cast <;> omega

private theorem sum_walkHeight_sq_and_fourth (n : ℕ) :
    (∑ w : Fin n → Fin 2, (walkHeight w : ℝ) ^ 2 = (n : ℝ) * (2 : ℝ) ^ n) ∧
      (∑ w : Fin n → Fin 2, (walkHeight w : ℝ) ^ 4 ≤ 3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
  induction n with
  | zero =>
    exact ⟨by simp [walkHeight, prefixMultiset_def], by simp [walkHeight, prefixMultiset_def]⟩
  | succ n ih =>
    rcases ih with ⟨ih2, ih4⟩
    let e := (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin 2).symm
    have hreindex : ∀ f : (Fin (n + 1) → Fin 2) → ℝ,
        ∑ w : Fin (n + 1) → Fin 2, f w =
          ∑ v : Fin n → Fin 2,
            (f (Fin.snoc v 0 : Fin (n + 1) → Fin 2) + f (Fin.snoc v 1 : Fin (n + 1) → Fin 2)) := by
      intro f
      rw [Fintype.sum_equiv e f (fun p ↦ f (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2))
        (fun w ↦ by
          have hsnoc : (Fin.snoc (e w).2 (e w).1 : Fin (n + 1) → Fin 2) = w :=
            (Fin.snocEquiv _).apply_symm_apply w
          rw [hsnoc]), Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [Fin.sum_univ_two]
    have h2 : ∑ w : Fin (n + 1) → Fin 2, (walkHeight w : ℝ) ^ 2 =
        ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n + 1) := by
      rw [hreindex]
      have hpt : ∀ v : Fin n → Fin 2,
          (walkHeight (Fin.snoc v 0 : Fin (n + 1) → Fin 2) : ℝ) ^ 2 +
            (walkHeight (Fin.snoc v 1 : Fin (n + 1) → Fin 2) : ℝ) ^ 2 =
            2 * (walkHeight v : ℝ) ^ 2 + 2 := fun v ↦ by
        simp only [walkHeight_snoc, zero_ne_one, ↓reduceIte, Int.cast_add, Int.cast_neg,
          Int.cast_one]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ih2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [pow_succ]; ring
    refine ⟨h2, ?_⟩
    rw [hreindex]
    have hpt4 : ∀ v : Fin n → Fin 2,
        (walkHeight (Fin.snoc v 0 : Fin (n + 1) → Fin 2) : ℝ) ^ 4 +
          (walkHeight (Fin.snoc v 1 : Fin (n + 1) → Fin 2) : ℝ) ^ 4 =
          2 * (walkHeight v : ℝ) ^ 4 + 12 * (walkHeight v : ℝ) ^ 2 + 2 := fun v ↦ by
      simp only [walkHeight_snoc, zero_ne_one, ↓reduceIte, Int.cast_add, Int.cast_neg,
        Int.cast_one]; ring
    simp_rw [hpt4, Finset.sum_add_distrib, ← Finset.mul_sum, ih2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [pow_succ]
    have h2pow : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hlin : (6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 2) * (2 : ℝ) ^ n ≤
        (6 * (n : ℝ) ^ 2 + 12 * (n : ℝ) + 6) * (2 : ℝ) ^ n := by gcongr; norm_num
    ring_nf at ih4 hlin ⊢; linarith

private theorem meanderMeasure_dev_le (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    meanderMeasure { x : ℕ → Fin 2 | ε ≤ |(prefixCount x n 1 : ℝ) / n - 1 / 2| } ≤
      ENNReal.ofReal (6 / (16 * ε ^ 4 * (n : ℝ))) := by
  classical
  let S : Finset (Fin n → Fin 2) :=
    (Finset.univ : Finset (Fin n → Fin 2)).filter
      fun w ↦ IsLatticePrefix w ∧ 2 * ε * (n : ℝ) ≤ |(walkHeight w : ℝ)|
  have hsub :
      { x : ℕ → Fin 2 | ε ≤ |(prefixCount x n 1 : ℝ) / n - 1 / 2| } ⊆
        (latticeSequences (Fin 2))ᶜ ∪ ⋃ w ∈ S, prefixCyl w := by
    intro x hx
    by_cases hxL : x ∈ latticeSequences (Fin 2)
    · right; rw [Set.mem_iUnion₂]
      refine ⟨fun i : Fin n ↦ x i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        mem_prefixCyl.mpr fun _ ↦ rfl⟩
      · have heq : prependPrefix (fun i : Fin n ↦ x i) (shiftTail n x) = x :=
          prependPrefix_shiftTail_eq (mem_prefixCyl.mpr fun _ ↦ rfl)
        exact isLatticePrefix_of_prependPrefix_mem_latticeSequences (heq ▸ hxL)
      · have hcnt : Multiset.count 1 (prefixMultiset fun i : Fin n ↦ x i) = prefixCount x n 1 := by
          rw [count_prefixMultiset, prefixCount_def]
          refine Finset.card_bij (fun i _ ↦ (i : ℕ))
            (fun i hi ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦
            ⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hw_eq : |(walkHeight fun i : Fin n ↦ x i : ℝ)| =
            2 * (n : ℝ) * |(prefixCount x n 1 : ℝ) / n - 1 / 2| := by
          simp only [walkHeight, hcnt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
            Int.cast_natCast]
          have hdiv : 2 * (prefixCount x n 1 : ℝ) - (n : ℝ) =
              2 * (n : ℝ) * ((prefixCount x n 1 : ℝ) / n - 1 / 2) := by field_simp
          rw [hdiv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
        rw [hw_eq]
        have hx' : ε ≤ |(prefixCount x n 1 : ℝ) / n - 1 / 2| := hx
        nlinarith
    · exact Or.inl hxL
  have hnull : meanderMeasure (latticeSequences (Fin 2))ᶜ = 0 :=
    ((isLatticeCentral_iff.mp isLatticeCentral_meanderMeasure).1)
  have hterm : ∀ w ∈ S,
      meanderMeasure (prefixCyl w) ≤
        ENNReal.ofReal (((n + 1 : ℝ) / (2 : ℝ) ^ n) *
          ((walkHeight w : ℝ) / (2 * ε * (n : ℝ))) ^ 4) := by
    intro w hw
    obtain ⟨hw_lat, hw_dev⟩ := (Finset.mem_filter.mp hw).2
    rw [meanderMeasure_prefixCyl]; simp only [hw_lat, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcnt_le : Multiset.count 1 (prefixMultiset w) ≤ n := by
      rw [count_prefixMultiset]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
    have hnum_le : ((2 * Multiset.count 1 (prefixMultiset w) - n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (show 2 * Multiset.count 1 (prefixMultiset w) - n + 1 ≤ n + 1 by omega)
    have hden_pos : (0 : ℝ) < 2 * ε * (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
    have hratio : 1 ≤ ((walkHeight w : ℝ) / (2 * ε * (n : ℝ))) ^ 4 := by
      have habs1 : 1 ≤ |(walkHeight w : ℝ)| / (2 * ε * (n : ℝ)) :=
        (one_le_div hden_pos).mpr hw_dev
      have hp : 1 ^ 4 ≤ (|(walkHeight w : ℝ)| / (2 * ε * (n : ℝ))) ^ 4 :=
        pow_le_pow_left₀ zero_le_one habs1 4
      have habs4 : (|(walkHeight w : ℝ)| / (2 * ε * (n : ℝ))) ^ 4 =
          ((walkHeight w : ℝ) / (2 * ε * (n : ℝ))) ^ 4 := by
        rw [div_pow, div_pow, show |(walkHeight w : ℝ)| ^ 4 = (walkHeight w : ℝ) ^ 4 by
          calc |(walkHeight w : ℝ)| ^ 4 = (|(walkHeight w : ℝ)| ^ 2) ^ 2 := by ring
            _ = ((walkHeight w : ℝ) ^ 2) ^ 2 := by rw [sq_abs]
            _ = (walkHeight w : ℝ) ^ 4 := by ring]
      linarith
    calc
      ((2 * Multiset.count 1 (prefixMultiset w) - n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        ≤ ((n : ℝ) + 1) / (2 : ℝ) ^ n := by gcongr
      _ = ((n + 1 : ℝ) / (2 : ℝ) ^ n) * 1 := by ring
      _ ≤ ((n + 1 : ℝ) / (2 : ℝ) ^ n) * ((walkHeight w : ℝ) / (2 * ε * (n : ℝ))) ^ 4 := by
          gcongr
  calc
    meanderMeasure { x : ℕ → Fin 2 | ε ≤ |(prefixCount x n 1 : ℝ) / n - 1 / 2| }
      ≤ meanderMeasure ((latticeSequences (Fin 2))ᶜ ∪ ⋃ w ∈ S, prefixCyl w) :=
        measure_mono hsub
    _ ≤ meanderMeasure (latticeSequences (Fin 2))ᶜ + meanderMeasure (⋃ w ∈ S, prefixCyl w) :=
        measure_union_le _ _
    _ ≤ ∑ w ∈ S, meanderMeasure (prefixCyl w) := by
        rw [hnull, zero_add]; exact measure_biUnion_finset_le S _
    _ ≤ ∑ w ∈ S, ENNReal.ofReal (((n + 1 : ℝ) / (2 : ℝ) ^ n) *
          ((walkHeight w : ℝ) / (2 * ε * (n : ℝ))) ^ 4) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ w : Fin n → Fin 2, ENNReal.ofReal (((n + 1 : ℝ) / (2 : ℝ) ^ n) *
          ((walkHeight w : ℝ) / (2 * ε * (n : ℝ))) ^ 4) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
    _ = ENNReal.ofReal (∑ w : Fin n → Fin 2,
          ((n + 1 : ℝ) / (2 : ℝ) ^ n) * ((walkHeight w : ℝ) / (2 * ε * (n : ℝ))) ^ 4) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    _ ≤ ENNReal.ofReal (6 / (16 * ε ^ 4 * (n : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hfactor :
            (∑ w : Fin n → Fin 2,
              ((n + 1 : ℝ) / (2 : ℝ) ^ n) * ((walkHeight w : ℝ) / (2 * ε * (n : ℝ))) ^ 4) =
              (((n + 1 : ℝ) / (2 : ℝ) ^ n) / (2 * ε * (n : ℝ)) ^ 4) *
                ∑ w : Fin n → Fin 2, (walkHeight w : ℝ) ^ 4 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; ring
        rw [hfactor]
        have h4 := (sum_walkHeight_sq_and_fourth n).2
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
        calc
          (((n + 1 : ℝ) / (2 : ℝ) ^ n) / (2 * ε * (n : ℝ)) ^ 4) *
              ∑ w : Fin n → Fin 2, (walkHeight w : ℝ) ^ 4
            ≤ (((n + 1 : ℝ) / (2 : ℝ) ^ n) / (2 * ε * (n : ℝ)) ^ 4) *
                (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by gcongr
          _ = 3 * ((n : ℝ) + 1) / (16 * ε ^ 4 * (n : ℝ) ^ 2) := by
              have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
              have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hε0 : ε ≠ 0 := hε.ne'
              field_simp; ring
          _ ≤ 3 * (2 * (n : ℝ)) / (16 * ε ^ 4 * (n : ℝ) ^ 2) := by gcongr
          _ = 6 / (16 * ε ^ 4 * (n : ℝ)) := by
              have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hε0 : ε ≠ 0 := hε.ne'
              field_simp; ring

private theorem tendsto_of_tendsto_sq_subseq {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n)
    (hf_mono : Monotone f) {L : ℝ}
    (hsub : Tendsto (fun m : ℕ ↦ f ((m + 1) ^ 2) / (((m + 1) ^ 2 : ℕ) : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 L) := by
  let idx : ℕ → ℕ := fun n ↦ Nat.sqrt n - 1
  have hidx_tendsto : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    refine ⟨(B + 1) ^ 2, fun n hn ↦ ?_⟩
    have h1 : B + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    dsimp [idx]; omega
  have hlower_ratio :
      Tendsto (fun m : ℕ ↦ ((((m + 1) ^ 2 : ℕ) : ℝ) / (((m + 2) ^ 2 : ℕ) : ℝ)))
        atTop (𝓝 1) := by
    have hlin : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have h1 : ∀ m : ℕ, ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 - 1 / ((m : ℝ) + 2) := fun m ↦ by
        have hne : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      simp_rw [h1]
      have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    simpa [Nat.cast_pow, div_pow] using hlin.pow 2
  have hupper_ratio :
      Tendsto (fun m : ℕ ↦ ((((m + 2) ^ 2 : ℕ) : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ)))
        atTop (𝓝 1) := by
    simpa [inv_div] using hlower_ratio.inv₀ one_ne_zero
  have hlow :
      Tendsto (fun n : ℕ ↦
        (f ((idx n + 1) ^ 2) / (((idx n + 1) ^ 2 : ℕ) : ℝ)) *
          ((((idx n + 1) ^ 2 : ℕ) : ℝ) / (((idx n + 2) ^ 2 : ℕ) : ℝ))) atTop (𝓝 L) := by
    simpa using (hsub.comp hidx_tendsto).mul (hlower_ratio.comp hidx_tendsto)
  have hsub_shift :
      Tendsto (fun m : ℕ ↦ f ((m + 2) ^ 2) / (((m + 2) ^ 2 : ℕ) : ℝ)) atTop (𝓝 L) := by
    have hcomp := hsub.comp (tendsto_add_atTop_nat 1)
    convert hcomp using 2 with m; congr 2
  have hhigh :
      Tendsto (fun n : ℕ ↦
        (f ((idx n + 2) ^ 2) / (((idx n + 2) ^ 2 : ℕ) : ℝ)) *
          ((((idx n + 2) ^ 2 : ℕ) : ℝ) / (((idx n + 1) ^ 2 : ℕ) : ℝ))) atTop (𝓝 L) := by
    simpa using (hsub_shift.comp hidx_tendsto).mul (hupper_ratio.comp hidx_tendsto)
  have hbounds : ∀ n : ℕ, 1 ≤ n → (idx n + 1) ^ 2 ≤ n ∧ n ≤ (idx n + 2) ^ 2 := by
    intro n hn
    have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
    refine ⟨?_, ?_⟩
    · have : idx n + 1 = Nat.sqrt n := by dsimp [idx]; omega
      rw [this, sq]; exact Nat.sqrt_le n
    · have : idx n + 2 = Nat.sqrt n + 1 := by dsimp [idx]; omega
      rw [this, sq]; exact Nat.le_of_lt (Nat.lt_succ_sqrt n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hsq1, hsq2⟩ := hbounds n hn
    have h1 : (((idx n + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsq1
    have h2 : (n : ℝ) ≤ (((idx n + 2) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hsq2
    have hpos1 : (0 : ℝ) < (((idx n + 1) ^ 2 : ℕ) : ℝ) := by positivity
    have hposn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos2 : (0 : ℝ) < (((idx n + 2) ^ 2 : ℕ) : ℝ) := by positivity
    calc
      (f ((idx n + 1) ^ 2) / (((idx n + 1) ^ 2 : ℕ) : ℝ)) *
          ((((idx n + 1) ^ 2 : ℕ) : ℝ) / (((idx n + 2) ^ 2 : ℕ) : ℝ))
        = f ((idx n + 1) ^ 2) / (((idx n + 2) ^ 2 : ℕ) : ℝ) := by field_simp
      _ ≤ f n / (n : ℝ) := div_le_div₀ (hf_nonneg _) (hf_mono hsq1) hposn h2
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hsq1, hsq2⟩ := hbounds n hn
    have h1 : (((idx n + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsq1
    have h2 : (n : ℝ) ≤ (((idx n + 2) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hsq2
    have hpos1 : (0 : ℝ) < (((idx n + 1) ^ 2 : ℕ) : ℝ) := by positivity
    have hposn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos2 : (0 : ℝ) < (((idx n + 2) ^ 2 : ℕ) : ℝ) := by positivity
    calc
      f n / (n : ℝ) ≤ f ((idx n + 2) ^ 2) / (((idx n + 1) ^ 2 : ℕ) : ℝ) :=
        div_le_div₀ (hf_nonneg _) (hf_mono hsq2) hpos1 h1
      _ = (f ((idx n + 2) ^ 2) / (((idx n + 2) ^ 2 : ℕ) : ℝ)) *
            ((((idx n + 2) ^ 2 : ℕ) : ℝ) / (((idx n + 1) ^ 2 : ℕ) : ℝ)) := by field_simp

private theorem tendsto_prefixCount_one_ae_of_dev (μ : Measure (ℕ → Fin 2))
    (hdev : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε →
      μ { x : ℕ → Fin 2 | ε ≤ |(prefixCount x n 1 : ℝ) / n - 1 / 2| } ≤
        ENNReal.ofReal (6 / (16 * ε ^ 4 * (n : ℝ)))) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (prefixCount x n 1 : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have hbc : ∀ k : ℕ, ∀ᵐ x ∂μ,
      ∀ᶠ m in atTop,
        |(prefixCount x ((m + 1) ^ 2) 1 : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ) - 1 / 2| <
          1 / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E : ℕ → Set (ℕ → Fin 2) := fun m ↦
      { x | ε ≤ |(prefixCount x ((m + 1) ^ 2) 1 : ℝ) / (((m + 1) ^ 2 : ℕ) : ℝ) - 1 / 2| }
    have hsum_inv : Summable (fun m : ℕ ↦ (6 / (16 * ε ^ 4)) / ((m : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) := by
        have h0 := (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1)
        convert h0 using 1; ext m
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
      convert h1.mul_left (6 / (16 * ε ^ 4)) using 1; ext m; ring
    have hsum_fin : (∑' m : ℕ, μ (E m)) ≠ ⊤ := by
      have htsum_bound : ∑' m : ℕ, μ (E m) ≤
          ENNReal.ofReal (∑' m : ℕ, (6 / (16 * ε ^ 4)) / ((m : ℝ) + 1) ^ 2) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_inv]
        refine tsum_le_tsum fun m ↦ ?_
        have hpos : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
        refine (hdev ((m + 1) ^ 2) hpos ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
        have hdiv : 6 / (16 * ε ^ 4 * (((m + 1) ^ 2 : ℕ) : ℝ)) =
            (6 / (16 * ε ^ 4)) / ((m : ℝ) + 1) ^ 2 := by push_cast; field_simp
        exact hdiv.le
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_bound
    filter_upwards [ae_eventually_notMem hsum_fin] with x hx
    filter_upwards [hx] with m hm
    exact lt_of_not_ge hm
  filter_upwards [ae_all_iff.mpr hbc] with x hx
  refine tendsto_of_tendsto_sq_subseq (fun _ ↦ Nat.cast_nonneg _)
    (fun _ _ hmn ↦ Nat.cast_le.mpr (prefixCount_mono x hmn 1)) ?_
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hx k)
  refine ⟨M, fun m hm ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hM m hm).trans ?_
  rw [one_div_lt (by positivity) hδ]; linarith

/-- **Section 3.2 (`main.tex`, lines 202–206)**: Pitman's discrete Brownian meander
`meanderMeasure` has almost-sure empirical frequencies `(1 / 2, 1 / 2)` on `Fin 2`. -/
theorem hasEmpiricalFreqs_meanderMeasure :
    HasEmpiricalFreqs meanderMeasure fairFin2Freqs := by
  have hae1 : ∀ᵐ x ∂meanderMeasure,
      Tendsto (fun n : ℕ ↦ (prefixCount x n 1 : ℝ) / n) atTop (𝓝 (1 / 2)) :=
    tendsto_prefixCount_one_ae_of_dev meanderMeasure meanderMeasure_dev_le
  rw [hasEmpiricalFreqs_iff]
  intro a
  fin_cases a
  · change ∀ᵐ x ∂meanderMeasure,
      Tendsto (fun n : ℕ ↦ (prefixCount x n 0 : ℝ) / n) atTop (𝓝 (fairFin2Freqs 0))
    filter_upwards [hae1] with x hx
    have h0 : (fun n : ℕ ↦ (prefixCount x n 0 : ℝ) / n) =ᶠ[atTop]
        fun n : ℕ ↦ 1 - (prefixCount x n 1 : ℝ) / n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hsum : (prefixCount x n 0 : ℝ) + (prefixCount x n 1 : ℝ) = (n : ℝ) := by
        have hs := sum_prefixCount x n; rw [Fin.sum_univ_two] at hs; exact_mod_cast hs
      have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp; linarith
    rw [tendsto_congr' h0, fairFin2Freqs_apply]
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (prefixCount x n 1 : ℝ) / n) atTop
        (𝓝 ((1 : ℝ) - 1 / 2)) := tendsto_const_nhds.sub hx
    norm_num at hsub; exact hsub
  · change ∀ᵐ x ∂meanderMeasure,
      Tendsto (fun n : ℕ ↦ (prefixCount x n 1 : ℝ) / n) atTop (𝓝 (fairFin2Freqs 1))
    simpa [fairFin2Freqs_apply] using hae1

end BrownianMeander

end Papers.arxiv_2210_08543

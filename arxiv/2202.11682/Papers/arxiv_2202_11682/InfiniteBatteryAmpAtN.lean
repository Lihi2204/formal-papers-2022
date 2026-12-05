module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.InfiniteBatteryAmpHelpers
public import Papers.arxiv_2202_11682.InfiniteBatteryHamming

import PaperLib.InformationTheory.ChannelCapacity.CausalStateFactorization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2202_11682.InfiniteBatteryConcat

/-!
# Finite-Block B-Sub-Block Energy-Forwarding Code Construction

Constructs the finite-block `B`-sub-block causal energy-forwarding block code
(`exists_ampBlockCode_at_N`) for Theorem 2 achievability, proving zero-initial-battery causality,
vanishing decoding error, message rate, state amplification (`blockESUReduction`), and peak/average
AoI bounds. All theorems are proved under standard Lean axioms only.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_11682

section AmpAtN

private lemma toOuterMeasure_blockFullPMF_state {q : ℝ} {N M K : ℕ} (hM : 0 < M)
    (C : InfBatteryBlockCode N M K) (S : Set (Fin N → Bool)) :
    ((C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM).toOuterMeasure
      {z | z.2.2.1 ∈ S}).toReal =
      ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure S).toReal := by
  let PF := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
  rw [PMF.toReal_toOuterMeasure_apply_fintype, PMF.toReal_toOuterMeasure_apply_fintype,
    ← InformationTheory.CausalStateBlockCode.map_state_blockFullPMF
      (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM C]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z ↦ z.2.2.1) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hme : (PF.map (fun z ↦ z.2.2.1) e).toReal = ∑ z with z.2.2.1 = e, (PF z).toReal := by
    have heq : PF.map (fun z ↦ z.2.2.1) e = ∑ z with z.2.2.1 = e, PF z := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ ↦ by
        by_cases h : z.2.2.1 = e <;> [simp [h]; simp [h, Ne.symm h]]
    rw [heq, ENNReal.toReal_sum fun z _ ↦ PF.apply_ne_top z]
  by_cases he : e ∈ S
  · simp only [Set.indicator, Set.mem_ofPred_eq, he, ↓reduceIte]
    dsimp only [PF] at hme; rw [hme]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hze : z.2.2.1 = e := (Finset.mem_filter.mp hz).2
    simp [hze, he]
  · simp only [Set.indicator, Set.mem_ofPred_eq, he, ↓reduceIte]
    exact Finset.sum_eq_zero fun z hz ↦ by
      have hze : z.2.2.1 = e := (Finset.mem_filter.mp hz).2
      simp [hze, he]

private lemma entropyRVBits_pi_bernoulli {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L : ℕ) :
    InformationTheory.entropyRVBits
      (PMF.pi fun _ : Fin L ↦ InformationTheory.bernoulliPMF q) id =
      (L : ℝ) * InformationTheory.realBinaryEntropyBits q := by
  rw [show (id : (Fin L → Bool) → Fin L → Bool) = fun e idx ↦ e idx from rfl,
    InformationTheory.entropyRVBits_pi_fin]
  have hterm : ∀ idx : Fin L,
      InformationTheory.condEntropyRVBits
        (PMF.pi fun _ : Fin L ↦ InformationTheory.bernoulliPMF q)
        (fun e ↦ e idx) (fun e (j : Fin idx.1) ↦ e ⟨j.1, j.2.trans idx.2⟩) =
      InformationTheory.realBinaryEntropyBits q := fun idx ↦ by
    let emb1 : Fin 1 → Fin L := fun _ ↦ idx
    have hemb1 : Function.Injective emb1 := fun _ _ _ ↦ Subsingleton.elim _ _
    let eq1 : (Fin 1 → Bool) ≃ Bool :=
      ⟨fun w ↦ w 0, fun x _ ↦ x,
        fun w ↦ funext fun i ↦ congrArg w (Subsingleton.elim _ _), fun _ ↦ rfl⟩
    have hmap1 : (PMF.pi fun _ : Fin L ↦ InformationTheory.bernoulliPMF q).map (fun e ↦ e idx) =
        InformationTheory.bernoulliPMF q := by
      rw [show (fun e : Fin L → Bool ↦ e idx) = eq1 ∘ (fun e (i : Fin 1) ↦ e (emb1 i)) from rfl,
        ← PMF.map_comp, PMF.map_pi_comp_injective _ hemb1]
      ext x
      rw [PMF.map_apply, tsum_eq_single (eq1.symm x)]
      · simp [PMF.pi_apply, eq1]
      · intro w hw
        split_ifs with h
        · exact absurd (eq1.eq_symm_apply.mpr h.symm) hw
        · rfl
    have hind_pi : InformationTheory.condEntropyRVBits
        (PMF.pi fun _ : Fin L ↦ InformationTheory.bernoulliPMF q)
        (fun e ↦ e idx) (fun e (j : Fin idx.1) ↦ e ⟨j.1, j.2.trans idx.2⟩) =
        InformationTheory.entropyRVBits
          (PMF.pi fun _ : Fin L ↦ InformationTheory.bernoulliPMF q) (fun e ↦ e idx) := by
      rw [InformationTheory.condEntropyRVBits_eq_entropyRVBits_iff]
      intro b pref
      let embP : Fin idx.1 → Fin L := fun j ↦ ⟨j.1, j.2.trans idx.2⟩
      have hembP : Function.Injective embP := fun j₁ j₂ h ↦ by
        dsimp only [embP] at h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      let embJ : Fin (idx.1 + 1) → Fin L := fun j ↦
        if h : j.1 < idx.1 then ⟨j.1, h.trans idx.2⟩ else idx
      have hembJ : Function.Injective embJ := fun j₁ j₂ h ↦ by
        dsimp only [embJ] at h
        by_cases h1 : j₁.1 < idx.1 <;> by_cases h2 : j₂.1 < idx.1
        · simp only [h1, h2, ↓reduceDIte] at h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · simp only [h1, h2, ↓reduceDIte] at h
          have hv : j₁.1 = idx.1 := congrArg Fin.val h
          omega
        · simp only [h1, h2, ↓reduceDIte] at h
          have hv : idx.1 = j₂.1 := congrArg Fin.val h
          omega
        · exact Fin.ext (by have := j₁.2; have := j₂.2; omega)
      let eqJ : (Fin (idx.1 + 1) → Bool) ≃ Bool × (Fin idx.1 → Bool) :=
        { toFun := fun f ↦ (f ⟨idx.1, Nat.lt_succ_self _⟩, fun j ↦ f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          invFun := fun p j ↦ if h : j.1 < idx.1 then p.2 ⟨j.1, h⟩ else p.1
          left_inv := fun f ↦ by
            funext j; dsimp only; by_cases h : j.1 < idx.1
            · simp only [h, ↓reduceDIte]
            · simp only [h, ↓reduceDIte]; congr 1
              exact Fin.ext (by have := j.2; dsimp; omega)
          right_inv := fun p ↦ by ext <;> simp }
      have hmapJ : (PMF.pi fun _ : Fin L ↦ InformationTheory.bernoulliPMF q).map
          (fun e ↦ (e idx, fun j : Fin idx.1 ↦ e ⟨j.1, j.2.trans idx.2⟩)) =
          (PMF.pi fun _ : Fin (idx.1 + 1) ↦ InformationTheory.bernoulliPMF q).map eqJ := by
        have hcomp : (PMF.pi fun _ : Fin (idx.1 + 1) ↦ InformationTheory.bernoulliPMF q) =
            (PMF.pi fun _ : Fin L ↦ InformationTheory.bernoulliPMF q).map
              (fun e j ↦ e (embJ j)) :=
          (PMF.map_pi_comp_injective (fun _ : Fin L ↦ InformationTheory.bernoulliPMF q) hembJ).symm
        rw [hcomp, PMF.map_comp]
        congr 1; funext e; ext
        · simp [eqJ, embJ]
        · simp [eqJ, embJ, Fin.is_lt]
      have hmapP : (PMF.pi fun _ : Fin L ↦ InformationTheory.bernoulliPMF q).map
          (fun e (j : Fin idx.1) ↦ e ⟨j.1, j.2.trans idx.2⟩) =
          PMF.pi fun _ : Fin idx.1 ↦ InformationTheory.bernoulliPMF q :=
        PMF.map_pi_comp_injective _ hembP
      rw [hmapJ, hmap1, hmapP, PMF.map_apply, tsum_eq_single (eqJ.symm (b, pref))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply, Fin.prod_univ_castSucc]
        rw [mul_comm]; congr 1
        · simp [eqJ]
        · refine Finset.prod_congr rfl fun j _ ↦ by simp [eqJ, j.2]
      · intro w hw
        split_ifs with h
        · exact absurd (eqJ.eq_symm_apply.mpr h.symm) hw
        · rfl
    rw [hind_pi, InformationTheory.entropyRVBits_def, hmap1,
      ← PMF.map_id (InformationTheory.bernoulliPMF q), ← InformationTheory.entropyRVBits_def]
    exact entropyRVBits_bernoulliPMF hq0 hq1
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma toOuterMeasure_badU_le {q ε_sub γ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hγ_pos : 0 < γ) {B N m k : ℕ} (hBm : B * m ≤ N) (hkm : k ≤ m)
    {Gall : Set (Fin N → Bool)}
    (hGall_le : ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      Gallᶜ).toReal ≤ (B : ℝ) * ε_sub) :
    ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      (Gallᶜ ∪ ⋃ b : Fin (B - 1),
        {e : Fin N → Bool | (fun i : Fin k ↦ e ⟨b.1 * m + i.1, by
          have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m (by omega)
          have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
          have := i.2; omega⟩) ∉ hammingTypicalSet k q γ})).toReal ≤
      (B : ℝ) * ε_sub + (B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) := by
  let μN := (PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toMeasure
  let μk := (PMF.pi (fun _ : Fin k ↦ InformationTheory.bernoulliPMF q)).toMeasure
  let Tset := hammingTypicalSet k q γ
  let slice : (Fin N → Bool) → Fin (B - 1) → Fin k → Bool := fun e b i ↦
    e ⟨b.1 * m + i.1, by
      have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
      have := i.2; omega⟩
  have hslice_k : ∀ b : Fin (B - 1),
      μN {e : Fin N → Bool | slice e b ∉ Tset} = μk (Tset : Set _)ᶜ := fun b ↦ by
    let emb : Fin k → Fin N := fun i ↦ ⟨b.1 * m + i.1, by
      have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
      have := i.2; omega⟩
    have hemb : Function.Injective emb := fun i₁ i₂ h ↦
      Fin.ext (by have hval : b.1 * m + i₁.1 = b.1 * m + i₂.1 := congrArg Fin.val h; omega)
    have hmap : μN.map (fun e ↦ slice e b) = μk := by
      dsimp only [μN, μk]
      rw [PMF.toMeasure_map (f := fun e ↦ slice e b) _ Measurable.of_discrete,
        PMF.map_pi_comp_injective _ hemb]
    rw [show {e : Fin N → Bool | slice e b ∉ Tset} = (fun e ↦ slice e b) ⁻¹' (Tset : Set _)ᶜ
      from rfl, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hmap]
  have hle_m : μN (Gallᶜ ∪ ⋃ b : Fin (B - 1), {e | slice e b ∉ Tset}) ≤
      μN Gallᶜ + ((B - 1 : ℕ) : ℝ≥0∞) * μk (Tset : Set _)ᶜ := by
    have h1 := measure_union_le (μ := μN) Gallᶜ (⋃ b : Fin (B - 1), {e | slice e b ∉ Tset})
    have h2 : μN (⋃ b : Fin (B - 1), {e | slice e b ∉ Tset}) ≤
        ∑ b : Fin (B - 1), μN {e | slice e b ∉ Tset} := measure_iUnion_fintype_le μN _
    have h3 : ∑ b : Fin (B - 1), μN {e | slice e b ∉ Tset} =
        ((B - 1 : ℕ) : ℝ≥0∞) * μk (Tset : Set _)ᶜ := by
      simp_rw [hslice_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact h1.trans (add_le_add_right (h2.trans_eq h3) (μN Gallᶜ))
  have htr := (ENNReal.toReal_le_toReal (measure_ne_top μN _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μN _,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μk _)⟩)).mpr hle_m
  rw [ENNReal.toReal_add (measure_ne_top μN _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μk _)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
  have hpiN : ∀ s, ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      s).toReal = (μN s).toReal := fun s ↦ by
    rw [show μN s = _ from PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
  have hpik : ((PMF.pi (fun _ : Fin k ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      (Tset : Set _)ᶜ).toReal = (μk (Tset : Set _)ᶜ).toReal := by
    rw [show μk _ = _ from PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
  have hham_bd := toOuterMeasure_compl_hammingTypicalSet_le hq0.le hq1 hγ_pos.le k
  have hB1_le : ((B - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B 1
  have hmul_k : ((B - 1 : ℕ) : ℝ) * (μk (Tset : Set _)ᶜ).toReal ≤
      (B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) := by
    rw [← hpik]
    exact mul_le_mul hB1_le hham_bd ENNReal.toReal_nonneg (Nat.cast_nonneg B)
  rw [hpiN] at hGall_le ⊢
  linarith [htr, hGall_le, hmul_k]

/-- Finite-block `B`-sub-block energy-forwarding block code construction at block length `N`:
given a sub-block codebook `cw : Fin Msub → Fin m → Bool` with `Mmsg * Mst ≤ Msub` and Hamming
compression cardinality `Mst = |hammingTypicalSet k q γ| + 1`, produces an energy-causal block code
`C : InfBatteryBlockCode N M 1` achieving target error, rate, state amplification, and AoI bounds.
-/
lemma exists_ampBlockCode_at_N {c_p c_a q R Δ_a ε ε_sub γ : ℝ}
    {V' : InterUpdatePMF} {B N m k Mmsg Mst Msub : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hε : 0 < ε) (hγ_pos : 0 < γ)
    (hεsub_le1 : ε_sub ≤ ε / 16) (hεsub_le2 : ε_sub ≤ ε / (16 * (B : ℝ) * ((B : ℝ) + 1)))
    (hV'_peak' : V'.peakAoI ≤ c_p) (hV'_avg' : V'.avgAoI ≤ c_a) (hB2 : 2 ≤
      B) (hm1 : 0 < m) (hBm : B * m ≤ N)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hMmsg_pos : 0 < Mmsg)
    (hMst_eq : Mst = (hammingTypicalSet k q γ).card + 1)
    (hN_le : (N : ℝ) ≤ (B : ℝ) * (m : ℝ) + (B : ℝ))
    (hpk : (V'.peakAoI + ε_sub) * ((N : ℝ) / ((B * m : ℕ) : ℝ)) ≤ V'.peakAoI + ε / 2)
    (hrm : ((N - B * m : ℕ) : ℝ) ^ 2 / (N : ℝ) +
      1 / 2 * ((N - B * m : ℕ) : ℝ) / (N : ℝ) ≤ ε / 4)
    (hrt : R - ε ≤ ((B : ℝ) * (m : ℝ) / (N : ℝ)) * (Real.logb 2 (Mmsg : ℝ) / (m : ℝ)))
    (herr_sum : 1 / (N : ℝ) + (B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) +
      (B : ℝ) * ε_sub ≤ ε / 4)
    (hamp : ((B - 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ) * InformationTheory.realBinaryEntropyBits q ≥
      Δ_a - 3 * ε / 4)
    (cw : Fin Msub → Fin m → Bool) (Gm : Set (Fin m → Bool))
    (hprod_le : Mmsg * Mst ≤ Msub) (hinj : Function.Injective cw)
    (hlast : ∀ w : Fin Msub, cw w ⟨m - 1, Nat.sub_lt hm1 Nat.one_pos⟩ = true)
    (hpeak_sub : ∀ w : Fin Msub, blockPeakAoI (cw w) ≤ V'.peakAoI + ε_sub)
    (havg_sub : ∀ w : Fin Msub, blockAvgAoI (cw w) ≤ V'.avgAoI + ε_sub)
    (hfeas_sub : ∀ w : Fin Msub, ∀ e ∈ Gm, ∀ j : Fin m,
      (∑ i : Fin m with i.1 ≤ j.1, if cw w i then 1 else 0) ≤
        ∑ i : Fin m with i.1 ≤ j.1, if e i then 1 else 0)
    (hGm : (m : ℝ) * ((PMF.pi (fun _ : Fin m ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      Gmᶜ).toReal ≤ ε_sub) :
    ∃ (M : ℕ) (hM : 0 < M) (C : InfBatteryBlockCode N M 1),
      IsInfBatteryCausalCode 0 C ∧
      C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤ ε ∧
      R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
      Δ_a - ε ≤ C.blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel hM ∧
      codePeakAoI q hM C ≤ c_p + ε ∧ codeAvgAoI q hM C ≤ c_a + ε := by
  classical
  have hBpos : 0 < B := by omega
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hBpos hm1) hBm
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hMst_pos : 0 < Mst := hMst_eq ▸ Nat.succ_pos _
  let M : ℕ := Mmsg ^ B
  have hM : 0 < M := Nat.pow_pos hMmsg_pos
  -- Bijection `Fin M ≃ (Fin B → Fin Mmsg)` and injection `Fin Mmsg × Fin Mst ↪ Fin Msub`.
  let eMsg : Fin M ≃ (Fin B → Fin Mmsg) :=
    (Equiv.cast (by simp [M, Fintype.card_fin])).trans
      (Fintype.equivFin (Fin B → Fin Mmsg)).symm
  let packSub : Fin Mmsg × Fin Mst → Fin Msub := fun p ↦
    ⟨p.1.1 * Mst + p.2.1, by
      have h1 : (p.1.1 + 1) * Mst ≤ Mmsg * Mst := Nat.mul_le_mul_right Mst p.1.2
      have h2 : (p.1.1 + 1) * Mst = p.1.1 * Mst + Mst := by ring
      have := p.2.2; omega⟩
  have hpack_inj : Function.Injective packSub := by
    intro p₁ p₂ heq
    have hval : p₁.1.1 * Mst + p₁.2.1 = p₂.1.1 * Mst + p₂.2.1 := congrArg Fin.val heq
    have h1 : p₁.1.1 = p₂.1.1 := by
      have hd1 : (p₁.1.1 * Mst + p₁.2.1) / Mst = p₁.1.1 := by
        rw [Nat.mul_comm p₁.1.1 Mst, Nat.mul_add_div hMst_pos, Nat.div_eq_of_lt p₁.2.2, add_zero]
      have hd2 : (p₂.1.1 * Mst + p₂.2.1) / Mst = p₂.1.1 := by
        rw [Nat.mul_comm p₂.1.1 Mst, Nat.mul_add_div hMst_pos, Nat.div_eq_of_lt p₂.2.2, add_zero]
      rw [← hd1, ← hd2, hval]
    have h2 : p₁.2.1 = p₂.2.1 := by rw [h1] at hval; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  -- Compression map `encSt : (Fin k → Bool) → Fin Mst` injective on `hammingTypicalSet k q
  -- γ`.
  let Tset := hammingTypicalSet k q γ
  let eTyp : {u // u ∈ Tset} ≃ Fin Tset.card :=
    (Fintype.equivFin {u // u ∈ Tset}).trans (Equiv.cast (by simp))
  let encSt : (Fin k → Bool) → Fin Mst := fun u ↦
    if h : u ∈ Tset then ⟨(eTyp ⟨u, h⟩).1, hMst_eq ▸ Nat.lt_succ_of_lt (eTyp ⟨u, h⟩).2⟩
    else ⟨Tset.card, hMst_eq ▸ Nat.lt_succ_self _⟩
  let decSt : Fin Mst → (Fin k → Bool) := fun s ↦
    if h : s.1 < Tset.card then (eTyp.symm ⟨s.1, h⟩).1 else (fun _ ↦ false)
  have hdecSt_encSt : ∀ u ∈ Tset, decSt (encSt u) = u := fun u hu ↦ by
    dsimp only [encSt, decSt]
    simp only [hu, ↓reduceDIte, (eTyp ⟨u, hu⟩).2]
    have hfin : (⟨(eTyp ⟨u, hu⟩).1, (eTyp ⟨u, hu⟩).2⟩ : Fin Tset.card) = eTyp ⟨u, hu⟩ := rfl
    rw [hfin, eTyp.symm_apply_apply]
  -- Helper to extract the `k`-bit energy prefix of sub-block `b` from `e : Fin N → Bool`.
  let energySlice : (Fin N → Bool) → Fin B → Fin k → Bool := fun e b i ↦
    e ⟨b.1 * m + i.1, by
      have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
      have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
      have := i.2; omega⟩
  -- Causal desired transmission `want msg t h` at slot `t` given `h : Fin (t.1 + 1) → Bool`.
  let want : Fin M → (t : Fin N) → (Fin (t.1 + 1) → Bool) → Bool := fun msg t h ↦
    if ht : t.1 < B * m then
      let b : Fin B := ⟨t.1 / m, (Nat.div_lt_iff_lt_mul hm1).mpr ht⟩
      let j : Fin m := ⟨t.1 % m, Nat.mod_lt t.1 hm1⟩
      let sIdx : Fin Mst :=
        if hb0 : b.1 = 0 then ⟨0, hMst_pos⟩
        else
          let u : Fin k → Bool := fun i ↦
            h ⟨(b.1 - 1) * m + i.1, by
              have hbm : (b.1 - 1) * m + m = b.1 * m := by
                have := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
                calc (b.1 - 1) * m + m = (b.1 - 1 + 1) * m := by ring
                  _ = b.1 * m := by rw [this]
              have hle : b.1 * m ≤ t.1 := Nat.div_mul_le_self t.1 m
              have := i.2; omega⟩
          encSt u
      cw (packSub (eMsg msg b, sIdx)) j
    else false
  -- Sub-block sequence `subCode msg e : Fin B → Fin m → Bool`.
  let subCode : Fin M → (Fin N → Bool) → Fin B → Fin m → Bool := fun msg e b ↦
    let sIdx : Fin Mst :=
      if hb0 : b.1 = 0 then ⟨0, hMst_pos⟩
      else encSt (energySlice e ⟨b.1 - 1, by omega⟩)
    cw (packSub (eMsg msg b, sIdx))
  have hwant_eq_concat : ∀ msg e t,
      want msg t (InformationTheory.statePrefix t e) =
        concatBlocks (N := N) (subCode msg e) t := by
    intro msg e t
    rw [concatBlocks_apply]; dsimp only [want]
    by_cases ht : t.1 < B * m
    · simp only [ht, ↓reduceDIte, subCode]
      congr 1; congr 1; congr 1
      split_ifs with hb0
      · rfl
      · congr 1; funext i
        rw [InformationTheory.statePrefix_def]
    · simp only [ht, ↓reduceDIte]
  -- Decoder for each sub-block `b : Fin B`: invert `cw ∘ packSub`.
  let decSub : (Fin m → Bool) → Fin Mmsg × Fin Mst := fun y ↦
    if h : ∃ p : Fin Mmsg × Fin Mst, cw (packSub p) = y then h.choose
    else (⟨0, hMmsg_pos⟩, ⟨0, hMst_pos⟩)
  have hdecSub_cw : ∀ p, decSub (cw (packSub p)) = p := fun p ↦ by
    have hex : ∃ p', cw (packSub p') = cw (packSub p) := ⟨p, rfl⟩
    simp only [decSub, hex, ↓reduceDIte]
    exact hpack_inj (hinj hex.choose_spec)
  let blockSlice : (Fin N → Bool) → Fin B → Fin m → Bool := fun y b j ↦
    y ⟨b.1 * m + j.1, by
      have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
      have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
      have := j.2; omega⟩
  let dec : (Fin N → Bool) → Fin M := fun y ↦
    eMsg.symm fun b ↦ (decSub (blockSlice y b)).1
  let C : InfBatteryBlockCode N M 1 :=
    ⟨PMF.pure 0, fun t msg _ h ↦ causalClip (want msg) t h, dec⟩
  have hC_causal : IsInfBatteryCausalCode 0 C := by
    rw [isInfBatteryCausalCode_iff]; intro msg k0 e t
    have hseq : ∀ i : Fin N, codeInputSeq C msg k0 e i = causalClipAux (want msg) e i.1 :=
      fun i ↦ by rw [codeInputSeq_apply]; exact causalClip_statePrefix (want msg) e i
    simp_rw [hseq, zero_add]
    have hL : (∑ i : Fin N with i ≤ t, if causalClipAux (want msg) e i.1 then 1 else 0) =
        ∑ j ∈ Finset.range (t.1 + 1), if causalClipAux (want msg) e j then 1 else 0 :=
      Finset.sum_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hR : (∑ i : Fin N with i ≤ t, if e i then 1 else 0) =
        ∑ j ∈ Finset.range (t.1 + 1), extBoolBlock e j :=
      Finset.sum_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩, rfl⟩)
        (fun i _ ↦ by simp [extBoolBlock_apply, i.2])
    rw [hL, hR]; exact sum_causalClipAux_le (want msg) e (t.1 + 1)
  -- Good event `G_all`: every sub-block `b < B` has `blockSlice e b ∈ Gm`.
  let Gall : Set (Fin N → Bool) := {e | ∀ b : Fin B, blockSlice e b ∈ Gm}
  have hC_good : ∀ msg e, e ∈ Gall →
      codeInputSeq C msg 0 e = concatBlocks (N := N) (subCode msg e) := fun msg e he ↦ by
    have hfeasN : ∀ t : Fin N,
        (∑ i : Fin N with i ≤ t,
          if want msg i (InformationTheory.statePrefix i e) then 1 else 0) ≤
        ∑ i : Fin N with i ≤ t, if e i then 1 else 0 := by
      intro t
      simp_rw [hwant_eq_concat msg e]
      exact concatBlocks_energy_feasible hm1 hBm (subCode msg e) e
        (fun b j ↦ hfeas_sub _ (blockSlice e b) (he b) j) t
    funext i; rw [codeInputSeq_apply]
    change causalClip (want msg) i (InformationTheory.statePrefix i e) = _
    rw [causalClip_statePrefix]
    exact (causalClipAux_eq_want_of_feasible (want msg) e hfeasN i).trans
      (hwant_eq_concat msg e i)
  -- Probability of `Gallᶜ`: union bound over `B` disjoint sub-blocks gives `≤ B * P(Gmᶜ)`.
  have hGall_prob :
      ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gallᶜ).toReal ≤
      (B : ℝ) * ((PMF.pi (fun _ : Fin m ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gmᶜ).toReal := by
    let μN := (PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toMeasure
    let μm := (PMF.pi (fun _ : Fin m ↦ InformationTheory.bernoulliPMF q)).toMeasure
    have hsub : Gallᶜ ⊆ ⋃ b : Fin B, {e : Fin N → Bool | blockSlice e b ∈ Gmᶜ} := by
      intro e he; simp only [Set.mem_compl_iff, Gall, Set.mem_ofPred_eq, not_forall] at he
      rcases he with ⟨b, hb⟩; exact Set.mem_iUnion.mpr ⟨b, hb⟩
    have hslice_eq : ∀ b : Fin B,
        μN {e : Fin N → Bool | blockSlice e b ∈ Gmᶜ} = μm Gmᶜ := fun b ↦ by
      let emb : Fin m → Fin N := fun j ↦ ⟨b.1 * m + j.1, by
        have h1 : (b.1 + 1) * m ≤ B * m := Nat.mul_le_mul_right m b.2
        have h2 : (b.1 + 1) * m = b.1 * m + m := by ring
        have := j.2; omega⟩
      have hemb : Function.Injective emb := fun j₁ j₂ h ↦
        Fin.ext (by have hval : b.1 * m + j₁.1 = b.1 * m + j₂.1 := congrArg Fin.val h; omega)
      have hmap : μN.map (fun e ↦ blockSlice e b) = μm := by
        dsimp only [μN, μm]
        rw [PMF.toMeasure_map (f := fun e ↦ blockSlice e b) _ Measurable.of_discrete,
          PMF.map_pi_comp_injective _ hemb]
      rw [show {e : Fin N → Bool | blockSlice e b ∈ Gmᶜ} =
        (fun e ↦ blockSlice e b) ⁻¹' Gmᶜ from rfl,
        ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hmap]
    have hle_m : μN Gallᶜ ≤ (B : ℝ≥0∞) * μm Gmᶜ := by
      calc μN Gallᶜ ≤ μN (⋃ b : Fin B, {e : Fin N → Bool | blockSlice e b ∈ Gmᶜ}) :=
            measure_mono hsub
        _ ≤ ∑ b : Fin B, μN {e : Fin N → Bool | blockSlice e b ∈ Gmᶜ} :=
            measure_iUnion_fintype_le μN _
        _ = ∑ _b : Fin B, μm Gmᶜ := Finset.sum_congr rfl fun b _ ↦ hslice_eq b
        _ = (B : ℝ≥0∞) * μm Gmᶜ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := (ENNReal.toReal_le_toReal (measure_ne_top μN _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top B) (measure_ne_top μm _))).mpr hle_m
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    have hpiN : ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gallᶜ).toReal = (μN Gallᶜ).toReal := by
      rw [show μN Gallᶜ = _ from PMF.toMeasure_apply_eq_toOuterMeasure_apply _
        MeasurableSet.of_discrete]
    have hpim : ((PMF.pi (fun _ : Fin m ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gmᶜ).toReal = (μm Gmᶜ).toReal := by
      rw [show μm Gmᶜ = _ from PMF.toMeasure_apply_eq_toOuterMeasure_apply _
        MeasurableSet.of_discrete]
    rwa [hpiN, hpim]
  have hGm_le : ((PMF.pi (fun _ : Fin m ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      Gmᶜ).toReal ≤ ε_sub := by
    have hmge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    exact (le_mul_of_one_le_left ENNReal.toReal_nonneg hmge1).trans hGm
  have hNGall_le : (N : ℝ) *
      ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
      Gallᶜ).toReal ≤ ε / 8 := by
    have hεsub_le : ε_sub ≤ ε / (16 * (B : ℝ) * ((B : ℝ) + 1)) := hεsub_le2
    have hN_mul : (N : ℝ) ≤ (2 * (B : ℝ)) * (m : ℝ) := by
      have hmge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hB_le : (B : ℝ) ≤ (B : ℝ) * (m : ℝ) := le_mul_of_one_le_right hBp.le hmge1
      linarith [hN_le, hB_le]
    have h2B_le : 2 * (B : ℝ) ≤ (B : ℝ) * ((B : ℝ) + 1) := by
      have hB2r : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
      nlinarith
    calc (N : ℝ) * ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
          Gallᶜ).toReal
        ≤ ((2 * (B : ℝ)) * (m : ℝ)) * ((B : ℝ) *
            ((PMF.pi (fun _ : Fin m ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
              Gmᶜ).toReal) :=
          mul_le_mul hN_mul hGall_prob ENNReal.toReal_nonneg (by positivity)
      _ = (2 * (B : ℝ) * (B : ℝ)) * ((m : ℝ) *
            ((PMF.pi (fun _ : Fin m ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
              Gmᶜ).toReal) := by ring
      _ ≤ (2 * (B : ℝ) * (B : ℝ)) * ε_sub :=
          mul_le_mul_of_nonneg_left hGm (by positivity)
      _ ≤ (2 * (B : ℝ) * (B : ℝ)) * (ε / (16 * (B : ℝ) * ((B : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hεsub_le (by positivity)
      _ ≤ (2 * (B : ℝ) * ((B : ℝ) + 1)) * (ε / (16 * (B : ℝ) * ((B : ℝ) + 1))) := by
          have hfac : 0 ≤ ε / (16 * (B : ℝ) * ((B : ℝ) + 1)) := by positivity
          have hBB : 2 * (B : ℝ) * (B : ℝ) ≤ 2 * (B : ℝ) * ((B : ℝ) + 1) := by
            have : (B : ℝ) ≤ (B : ℝ) + 1 := by linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
          exact mul_le_mul_of_nonneg_right hBB hfac
      _ = ε / 8 := by field_simp [hBp.ne', (by positivity : (B : ℝ) + 1 ≠ 0)]; ring
  -- Helper to lift state-marginal sums to `PF = C.blockFullPMF`.
  let PF := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
  have hPF_sum : ∑ z, (PF z).toReal = 1 := by
    have h1 : ∑ z, PF z = 1 := by simpa [tsum_fintype] using PF.tsum_coe
    rw [← ENNReal.toReal_sum fun z _ ↦ PF.apply_ne_top z, h1, ENNReal.toReal_one]
  have hprob_state : ∀ S : Set (Fin N → Bool),
      (PF.toOuterMeasure {z | z.2.2.1 ∈ S}).toReal =
        ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
          S).toReal := toOuterMeasure_blockFullPMF_state hM C
  -- 1. Error bound: `C.blockAvgError ≤ P(Gallᶜ) ≤ ε`.
  have herr_bd : C.blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel hM ≤
      ε := by
    have hle : C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤
        ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
          Gallᶜ).toReal := by
      rw [InformationTheory.CausalStateBlockCode.blockAvgError_def, ← hprob_state Gallᶜ,
        PMF.toReal_toOuterMeasure_apply_fintype, PMF.toReal_toOuterMeasure_apply_fintype]
      refine Finset.sum_le_sum fun ⟨msg, k0, e, y⟩ _ ↦ ?_
      change ({z | C.decoder z.2.2.2 ≠ z.1} : Set _).indicator (fun z ↦ (PF z).toReal)
          (msg, k0, e, y) ≤
        ({z | z.2.2.1 ∈ Gallᶜ} : Set _).indicator (fun z ↦ (PF z).toReal) (msg, k0, e, y)
      by_cases hP0 : PF (msg, k0, e, y) = 0
      · simp only [Set.indicator, hP0, ENNReal.toReal_zero, ite_self, le_rfl]
      · have hy := eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hP0
        have hk0 : k0 = 0 := Subsingleton.elim k0 0; subst hk0
        by_cases he : e ∈ Gall
        · have hdec_eq : C.decoder y = msg := by
            have hsub_eq : ∀ b : Fin B, blockSlice y b = subCode msg e b := fun b ↦ by
              funext j; dsimp only [blockSlice]; rw [hy, hC_good msg e he]
              exact concatBlocks_sub hm1 hBm (subCode msg e) b j
            change eMsg.symm (fun b ↦ (decSub (blockSlice y b)).1) = msg
            have hfun : (fun b ↦ (decSub (blockSlice y b)).1) = eMsg msg := by
              funext b; rw [hsub_eq b]; dsimp only [subCode]; rw [hdecSub_cw]
            rw [hfun, eMsg.symm_apply_apply]
          simp only [Set.indicator, Set.mem_ofPred_eq, ne_eq, hdec_eq, not_true_eq_false,
            ↓reduceIte, Set.mem_compl_iff, he, le_rfl]
        · have hmem : e ∈ Gallᶜ := he
          simp only [Set.indicator, Set.mem_ofPred_eq, hmem, ↓reduceIte]
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    have hGall_le :
        ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gallᶜ).toReal ≤ (B : ℝ) * ε_sub :=
      hGall_prob.trans (mul_le_mul_of_nonneg_left hGm_le hBp.le)
    have hBε_le : (B : ℝ) * ε_sub ≤ ε / 16 := by
      have h1 : ε_sub ≤ ε / (16 * (B : ℝ) * ((B : ℝ) + 1)) := hεsub_le2
      have h2 := mul_le_mul_of_nonneg_left h1 hBp.le
      have h3 : (B : ℝ) * (ε / (16 * (B : ℝ) * ((B : ℝ) + 1))) =
        ε / (16 * ((B : ℝ) + 1)) := by
        field_simp [hBp.ne', (by positivity : (B : ℝ) + 1 ≠ 0)]
      have h4 : ε / (16 * ((B : ℝ) + 1)) ≤ ε / 16 :=
        div_le_div_of_nonneg_left hε.le (by norm_num) (by nlinarith)
      linarith
    linarith
  -- 2. Rate bound: `R - ε ≤ logb 2 M / N`.
  have hrate_bd : R - ε ≤ Real.logb 2 (M : ℝ) / (N : ℝ) := by
    have hlogM : Real.logb 2 (M : ℝ) / (N : ℝ) =
        ((B : ℝ) * (m : ℝ) / (N : ℝ)) * (Real.logb 2 (Mmsg : ℝ) / (m : ℝ)) := by
      dsimp only [M]; rw [Nat.cast_pow, Real.logb_pow]; field_simp [hmp.ne', hNp.ne']
    rw [hlogM]; exact hrt
  -- 3. State amplification bound via Bits Fano on `U : (Fin N → Bool) → (Fin (B - 1) → Fin k
  -- → Bool)`.
  have hamp_bd : Δ_a - ε ≤
      C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM := by
    let U : (Fin N → Bool) → (Fin (B - 1) → Fin k → Bool) := fun e b ↦
      energySlice e ⟨b.1, by omega⟩
    let gHat : (Fin N → Bool) → (Fin (B - 1) → Fin k → Bool) := fun y b ↦
      decSt (decSub (blockSlice y ⟨b.1 + 1, by omega⟩)).2
    -- Error event `{z | gHat z.2.2.2 ≠ U z.2.2.1}` is contained in `Gallᶜ ∪ ⋃ b, slice b ∉
    -- Tset`.
    let BadU : Set (Fin N → Bool) :=
      Gallᶜ ∪ ⋃ b : Fin (B - 1), {e | energySlice e ⟨b.1, by omega⟩ ∉ Tset}
    have hBadU_prob :
        ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        BadU).toReal ≤ (B : ℝ) * ε_sub + (B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) :=
      toOuterMeasure_badU_le hq0 hq1 hγ_pos hBm hkm
        (hGall_prob.trans (mul_le_mul_of_nonneg_left hGm_le hBp.le))
    have herrU_le : (PF.toOuterMeasure {z | gHat z.2.2.2 ≠ U z.2.2.1}).toReal ≤
        (B : ℝ) * ε_sub + (B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ))) := by
      have hle : (PF.toOuterMeasure {z | gHat z.2.2.2 ≠ U z.2.2.1}).toReal ≤
          (PF.toOuterMeasure {z | z.2.2.1 ∈ BadU}).toReal := by
        rw [PMF.toReal_toOuterMeasure_apply_fintype, PMF.toReal_toOuterMeasure_apply_fintype]
        refine Finset.sum_le_sum fun ⟨msg, k0, e, y⟩ _ ↦ ?_
        by_cases hP0 : PF (msg, k0, e, y) = 0
        · simp [Set.indicator, hP0]
        · have hy := eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hP0
          have hk0 : k0 = 0 := Subsingleton.elim k0 0; subst hk0
          by_cases hbad : e ∈ BadU
          · simp only [Set.indicator, Set.mem_ofPred_eq, hbad, ↓reduceIte]
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
          · have hG : e ∈ Gall := by
              by_contra hng; exact hbad (Or.inl hng)
            have hT : ∀ b : Fin (B - 1), energySlice e ⟨b.1, by omega⟩ ∈ Tset := fun b ↦ by
              by_contra hnt; exact hbad (Or.inr (Set.mem_iUnion.mpr ⟨b, hnt⟩))
            have hge : gHat y = U e := by
              funext b
              have hsl : blockSlice y ⟨b.1 + 1, by omega⟩ =
                  subCode msg e ⟨b.1 + 1, by omega⟩ := by
                funext j; dsimp only [blockSlice]; rw [hy, hC_good msg e hG]
                exact concatBlocks_sub hm1 hBm (subCode msg e) ⟨b.1 + 1, by omega⟩ j
              dsimp only [gHat, U]
              rw [hsl]; dsimp only [subCode]
              have hne0 : b.1 + 1 ≠ 0 := Nat.succ_ne_zero b.1
              simp only [hne0, ↓reduceDIte, hdecSub_cw]
              have hsub1 : (⟨b.1 + 1 - 1, by omega⟩ : Fin B) = ⟨b.1, by omega⟩ :=
                Fin.ext (by simp)
              rw [hsub1]
              exact hdecSt_encSt _ (hT b)
            simp [Set.indicator, hge, hbad]
      rw [hprob_state BadU] at hle
      exact hle.trans hBadU_prob
    -- Apply Bits Fano to `U` given `Y^N`.
    have hfanoU := condEntropyRVBits_le_one_add_mul_logb_card PF
      (fun z ↦ U z.2.2.1) (fun z ↦ z.2.2.2) gHat
    have hcardU : Real.logb 2 (Fintype.card (Fin (B - 1) → Fin k → Bool)) =
        ((B - 1 : ℕ) : ℝ) * (k : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    -- Exact entropy `H_2(U) = (B - 1) * k * H_b(q)` (coordinate projection of i.i.d.
    -- `Bernoulli(q)`).
    have hHU_eq : InformationTheory.entropyRVBits PF (fun z ↦ U z.2.2.1) =
        ((B - 1 : ℕ) : ℝ) * (k : ℝ) * InformationTheory.realBinaryEntropyBits q := by
      let flat : Fin ((B - 1) * k) ≃ Fin (B - 1) × Fin k := finProdFinEquiv.symm
      let eU : (Fin (B - 1) → Fin k → Bool) ≃ (Fin ((B - 1) * k) → Bool) :=
        { toFun := fun f idx ↦ f (flat idx).1 (flat idx).2
          invFun := fun g b i ↦ g (flat.symm (b, i))
          left_inv := fun f ↦ by funext b i; simp
          right_inv := fun g ↦ by funext idx; simp }
      let embU : Fin ((B - 1) * k) → Fin N := fun idx ↦
        ⟨(flat idx).1.1 * m + (flat idx).2.1, by
          have h1 : ((flat idx).1.1 + 1) * m ≤ B * m :=
            Nat.mul_le_mul_right m (by have := (flat idx).1.2; omega)
          have h2 : ((flat idx).1.1 + 1) * m = (flat idx).1.1 * m + m := by ring
          have := (flat idx).2.2; omega⟩
      have hembU : Function.Injective embU := fun idx₁ idx₂ h ↦ by
        have hval : (flat idx₁).1.1 * m + (flat idx₁).2.1 =
            (flat idx₂).1.1 * m + (flat idx₂).2.1 := congrArg Fin.val h
        have h1 : (flat idx₁).1.1 = (flat idx₂).1.1 := by
          have hd1 : ((flat idx₁).1.1 * m + (flat idx₁).2.1) / m = (flat idx₁).1.1 := by
            rw [Nat.mul_comm (flat idx₁).1.1 m, Nat.mul_add_div hm1,
              Nat.div_eq_of_lt ((flat idx₁).2.2.trans_le hkm),
              add_zero]
          have hd2 : ((flat idx₂).1.1 * m + (flat idx₂).2.1) / m = (flat idx₂).1.1 := by
            rw [Nat.mul_comm (flat idx₂).1.1 m, Nat.mul_add_div hm1,
              Nat.div_eq_of_lt ((flat idx₂).2.2.trans_le hkm),
              add_zero]
          rw [← hd1, ← hd2, hval]
        have h2 : (flat idx₁).2.1 = (flat idx₂).2.1 := by rw [h1] at hval; omega
        exact flat.injective (Prod.ext (Fin.ext h1) (Fin.ext h2))
      have hmapU : PF.map (eU ∘ fun z ↦ U z.2.2.1) =
          PMF.pi (fun _ : Fin ((B - 1) * k) ↦ InformationTheory.bernoulliPMF q) := by
        have hfn : (eU ∘ fun z : Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool) ↦ U z.2.2.1) =
            (fun (e : Fin N → Bool) idx ↦ e (embU idx)) ∘ (fun z ↦ z.2.2.1) := rfl
        rw [hfn, ← PMF.map_comp, InformationTheory.CausalStateBlockCode.map_state_blockFullPMF,
          PMF.map_pi_comp_injective _ hembU]
      rw [← InformationTheory.entropyRVBits_comp_equiv PF eU (fun z ↦ U z.2.2.1),
        InformationTheory.entropyRVBits_def, hmapU]
      have hpi_ent : InformationTheory.entropyRVBits
          (PMF.pi fun _ : Fin ((B - 1) * k) ↦ InformationTheory.bernoulliPMF q) id =
          (((B - 1) * k : ℕ) : ℝ) * InformationTheory.realBinaryEntropyBits q :=
        entropyRVBits_pi_bernoulli hq0.le hq1 ((B - 1) * k)
      rw [InformationTheory.entropyRVBits_def, PMF.map_id] at hpi_ent
      rw [hpi_ent, Nat.cast_mul]
    -- Data processing: `I(E^N; Y^N) ≥ I(U; Y^N) = H_2(U) - H_2(U | Y^N)`.
    have hESU_eq : C.blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel hM =
        InformationTheory.condMutualInfoRVBits PF (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
          (fun _ ↦ ()) / (N : ℝ) := by
      rw [InformationTheory.CausalStateBlockCode.blockESUReduction_def,
        InformationTheory.CausalStateBlockCode.blockStateOutputPMF_def]
      congr 1
      simp only [InformationTheory.condMutualInfoRVBits_def,
        InformationTheory.condEntropyRVBits_def, PMF.map_comp]
      rfl
    have hdp : InformationTheory.entropyRVBits PF (fun z ↦ U z.2.2.1) -
          InformationTheory.condEntropyRVBits PF (fun z ↦ U z.2.2.1) (fun z ↦ z.2.2.2) ≤
        InformationTheory.condMutualInfoRVBits PF (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
          (fun _ ↦ ()) := by
      have h1 : InformationTheory.condMutualInfoRVBits PF (fun z ↦ U z.2.2.1)
            (fun z ↦ z.2.2.2) (fun _ ↦ ()) =
          InformationTheory.entropyRVBits PF (fun z ↦ U z.2.2.1) -
            InformationTheory.condEntropyRVBits PF (fun z ↦ U z.2.2.1) (fun z ↦ z.2.2.2) := by
        rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
          InformationTheory.condEntropyRVBits_unit_right]
        congr 1
        exact InformationTheory.condEntropyRVBits_equiv_right PF
          ⟨Prod.fst, fun y ↦ (y, ()), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ _ (fun _ ↦ rfl)
      rw [← h1, InformationTheory.condMutualInfoRVBits_comm,
        InformationTheory.condMutualInfoRVBits_comm PF (fun z ↦ z.2.2.1),
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_unit_right]
      have hle : InformationTheory.condEntropyRVBits PF (fun z ↦ z.2.2.2)
            (fun z ↦ (z.2.2.1, ())) ≤
          InformationTheory.condEntropyRVBits PF (fun z ↦ z.2.2.2)
            (fun z ↦ (U z.2.2.1, ())) :=
        InformationTheory.condEntropyRVBits_le_comp_right PF (fun z ↦ z.2.2.2)
          (fun z ↦ (z.2.2.1, ())) (fun p ↦ (U p.1, p.2))
      linarith
    have hBk_le_N : ((B - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (N : ℝ) := by
      have h1 : (B - 1) * k ≤ B * m := Nat.mul_le_mul (Nat.sub_le B 1) hkm
      exact_mod_cast h1.trans hBm
    have hFano_div : InformationTheory.condEntropyRVBits PF (fun z ↦ U z.2.2.1)
          (fun z ↦ z.2.2.2) / (N : ℝ) ≤ ε / 4 := by
      rw [hcardU] at hfanoU
      have hεsub_nn : 0 ≤ ε_sub := (mul_nonneg hmp.le ENNReal.toReal_nonneg).trans hGm
      have h1 : InformationTheory.condEntropyRVBits PF (fun z ↦ U z.2.2.1) (fun z ↦ z.2.2.2) ≤
          1 + ((B : ℝ) * ε_sub +
            (B : ℝ) * (2 * Real.exp (-2 * γ ^ 2 * (k : ℝ)))) * (N : ℝ) := by
        have h2 := mul_le_mul herrU_le hBk_le_N (by positivity) (by positivity)
        linarith [hfanoU, h2]
      have hdiv := div_le_div_of_nonneg_right h1 hNp.le
      rw [add_div, mul_div_cancel_right₀ _ hNp.ne'] at hdiv
      linarith [hdiv, herr_sum]
    rw [hESU_eq]
    have hdiv_dp := div_le_div_of_nonneg_right hdp hNp.le
    rw [sub_div, hHU_eq, show ((B - 1 : ℕ) : ℝ) * (k : ℝ) *
        InformationTheory.realBinaryEntropyBits q / (N : ℝ) =
        ((B - 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ) * InformationTheory.realBinaryEntropyBits q by
        ring] at hdiv_dp
    linarith [hdiv_dp, hFano_div, hamp]
  -- 4. Peak & Average AoI bounds on `PF`.
  have hPF_Gall_sum : ∑ z, (PF z).toReal * (if z.2.2.1 ∈ Gallᶜ then (1 : ℝ) else 0) =
      ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
        Gallᶜ).toReal := by
    rw [← hprob_state Gallᶜ, PMF.toReal_toOuterMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun z _ ↦ by
      by_cases h : z.2.2.1 ∈ Gallᶜ <;>
        simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, mul_one, mul_zero]
  have hcode_peak : codePeakAoI q hM C ≤ c_p + ε := by
    rw [codePeakAoI_def]
    have hterm : ∀ z : Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool),
        (PF z).toReal * blockPeakAoI z.2.2.2 ≤
          (PF z).toReal * (V'.peakAoI + ε / 2) +
          (PF z).toReal * (if z.2.2.1 ∈ Gallᶜ then (N : ℝ) else 0) := fun ⟨msg, k0, e, y⟩ ↦ by
      by_cases hP0 : PF (msg, k0, e, y) = 0
      · simp [hP0]
      · have hy := eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hP0
        have hk0 : k0 = 0 := Subsingleton.elim k0 0; subst hk0
        by_cases he : e ∈ Gall
        · have hy_eq : y = concatBlocks (N := N) (subCode msg e) :=
          hy.trans (hC_good msg e he)
          have hnot : ¬(e ∈ Gallᶜ) := by simp [he]
          simp only [hnot, ↓reduceIte, mul_zero, add_zero, hy_eq]
          have hcb := (blockAoI_concatBlocks_le (sub := subCode msg e) hBpos hm1 hBm
            (fun b ↦ hlast _) (fun b ↦ hpeak_sub _) (fun b ↦ havg_sub _)).1
          exact mul_le_mul_of_nonneg_left (hcb.trans hpk) ENNReal.toReal_nonneg
        · have hmem : e ∈ Gallᶜ := he
          simp only [hmem, ↓reduceIte]
          have hleN : blockPeakAoI y ≤ (N : ℝ) := by
            rw [blockPeakAoI_def]
            exact div_le_self hNp.le (by exact_mod_cast one_le_blockUpdateCount y)
          have h1 := mul_le_mul_of_nonneg_left hleN (ENNReal.toReal_nonneg (a :=
            PF (msg, 0, e, y)))
          have h2 : 0 ≤ (PF (msg, 0, e, y)).toReal * (V'.peakAoI + ε / 2) := by
            have : 0 ≤ V'.peakAoI := by
              rw [InterUpdatePMF.peakAoI_def]; exact V'.firstMoment_pos.le
            positivity
          linarith
    calc ∑ z, (PF z).toReal * blockPeakAoI z.2.2.2
        ≤ ∑ z, ((PF z).toReal * (V'.peakAoI + ε / 2) +
            (PF z).toReal * (if z.2.2.1 ∈ Gallᶜ then (N : ℝ) else 0)) :=
          Finset.sum_le_sum fun z _ ↦ hterm z
      _ = (V'.peakAoI + ε / 2) + (N : ℝ) *
            ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
              Gallᶜ).toReal := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hPF_sum, one_mul]
          congr 1; rw [← hPF_Gall_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ by
            by_cases h : z.2.2.1 ∈ Gallᶜ <;> simp [h, mul_comm]
      _ ≤ c_p + ε := by linarith [hV'_peak', hNGall_le]
  have hcode_avg : codeAvgAoI q hM C ≤ c_a + ε := by
    rw [codeAvgAoI_def]
    have hterm : ∀ z : Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool),
        (PF z).toReal * blockAvgAoI z.2.2.2 ≤
          (PF z).toReal * (V'.avgAoI + ε / 2) +
          (PF z).toReal * (if z.2.2.1 ∈ Gallᶜ then (N : ℝ) else 0) := fun ⟨msg, k0, e, y⟩ ↦ by
      by_cases hP0 : PF (msg, k0, e, y) = 0
      · simp [hP0]
      · have hy := eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hP0
        have hk0 : k0 = 0 := Subsingleton.elim k0 0; subst hk0
        by_cases he : e ∈ Gall
        · have hy_eq : y = concatBlocks (N := N) (subCode msg e) :=
          hy.trans (hC_good msg e he)
          have hnot : ¬(e ∈ Gallᶜ) := by simp [he]
          simp only [hnot, ↓reduceIte, mul_zero, add_zero, hy_eq]
          have hcb := (blockAoI_concatBlocks_le (sub := subCode msg e) hBpos hm1 hBm
            (fun b ↦ hlast _) (fun b ↦ hpeak_sub _) (fun b ↦ havg_sub _)).2
          have hεsub_le : ε_sub ≤ ε / 16 := hεsub_le1
          exact mul_le_mul_of_nonneg_left (by linarith [hcb, hrm, hεsub_le])
            ENNReal.toReal_nonneg
        · have hmem : e ∈ Gallᶜ := he
          simp only [hmem, ↓reduceIte]
          have hleN : blockAvgAoI y ≤ (N : ℝ) := by
            rw [blockAvgAoI_def]
            have hsum : ∑ t : Fin N, (blockPrevAge y t : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) := by
              calc ∑ t : Fin N, (blockPrevAge y t : ℝ)
                  ≤ ∑ _t : Fin N, ((N : ℝ) - 1) := Finset.sum_le_sum fun t _ ↦ by
                    have hlt := blockPrevAge_lt y t
                    have hcast : (blockPrevAge y t : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
                    linarith
                _ = (N : ℝ) * ((N : ℝ) - 1) := by simp [Finset.sum_const]; ring
            have hdiv := div_le_div_of_nonneg_right hsum hNp.le
            rw [mul_div_cancel_left₀ _ hNp.ne'] at hdiv; linarith
          have h1 := mul_le_mul_of_nonneg_left hleN (ENNReal.toReal_nonneg (a :=
            PF (msg, 0, e, y)))
          have h2 : 0 ≤ (PF (msg, 0, e, y)).toReal * (V'.avgAoI + ε / 2) := by
            have h2m : 0 ≤ V'.secondMoment := by
              rw [InterUpdatePMF.secondMoment_def]
              exact tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
            have h1m : 0 < V'.firstMoment := V'.firstMoment_pos
            have : 0 ≤ V'.avgAoI := by rw [InterUpdatePMF.avgAoI_def]; positivity
            positivity
          linarith
    calc ∑ z, (PF z).toReal * blockAvgAoI z.2.2.2
        ≤ ∑ z, ((PF z).toReal * (V'.avgAoI + ε / 2) +
            (PF z).toReal * (if z.2.2.1 ∈ Gallᶜ then (N : ℝ) else 0)) :=
          Finset.sum_le_sum fun z _ ↦ hterm z
      _ = (V'.avgAoI + ε / 2) + (N : ℝ) *
            ((PMF.pi (fun _ : Fin N ↦ InformationTheory.bernoulliPMF q)).toOuterMeasure
              Gallᶜ).toReal := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hPF_sum, one_mul]
          congr 1; rw [← hPF_Gall_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ by
            by_cases h : z.2.2.1 ∈ Gallᶜ <;> simp [h, mul_comm]
      _ ≤ c_a + ε := by linarith [hV'_avg', hNGall_le]
  exact ⟨M, hM, C, hC_causal, herr_bd, hrate_bd, hamp_bd, hcode_peak, hcode_avg⟩

end AmpAtN

end Papers.arxiv_2202_11682

end

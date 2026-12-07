module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, "Doubly and triply
   extended MSRD codes", arXiv:2212.05528 (v1), https://arxiv.org/abs/2212.05528. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.InformationTheory.Coding.LinearizedGabidulin
public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Definitions and Sums of Metrics for Doubly and Triply Extended MSRD Codes

This module formalizes Section 2 ("The Singleton bound for sums of metrics", `main.tex:100-130`)
and the canonical carriers and definitions for Sections 3–7 of Umberto Martínez-Peñas,
*Doubly and triply extended MSRD codes* (`arXiv:2212.05528v1`):

1. **Weights, associated metrics, minimum distance, and the Singleton bound (§2)**:
   - `IsWeightFn`: a weight function $\mathrm{wt} : \mathbb{F}_q^n \to \mathbb{N}$ satisfying
     positivity/definiteness, $\mathbb{F}_q^*$-homothety invariance, and subadditivity.
   - `weightDist`, `codeMinDist`, `minWeight`, `subcodeDist`: the translation-invariant metric
     associated to a weight function and minimum distance of general and linear codes.
   - `SatisfiesSingletonBound`, `SatisfiesLinearSingletonBound`, `AttainsSingletonBound`,
     `AttainsSingletonBoundOrBot`: the general nonlinear Singleton bound
     $d(\mathcal{C}) \le n - \log_q |\mathcal{C}| + 1$ (`main.tex:118-123`), its linear-code
     specialization, and linear codes attaining equality.
   - `satisfiesSingletonBound_of_le_hammingNorm`: any metric given by a weight upper-bounded by the
     Hamming weight satisfies the Singleton bound (`main.tex:123`).
   - `sumWeight`, `sumTwoWeights`, `extWeight`, `isWeightFn_sumWeight`,
     `satisfiesSingletonBound_sumWeight`, `satisfiesSingletonBound_sumTwoWeights`,
     `isWeightFn_extWeight`, `satisfiesSingletonBound_extWeight`: sums of weights and Hamming
     extensions satisfy the weight axioms and the Singleton bound (`main.tex:125-128`, `155`).
2. **Sum-rank metric, extended Moore matrices, and one-weight codes (§4–§7)**:
   - `sumRankWeight`, `blockSumRankWeight`, `IsMSRD`, `IsBlockMSRD`, `IsExtendedMSRD`,
     `IsBlockExtendedMSRD`: sum-rank weight on $\mathbb{F}_{q^m}^{g r}$ over $\mathbb{F}_q$ for
     length partition $(g, r)$ and the MSRD property (`main.tex:234-236`).
   - `fieldNorm`, `qGeomSum`, `extendedMooreMatrix`, `extendedMooreCode`: Definition 4
     (`main.tex:240-252`).
   - `blockSubspace`, `MooreMSRDConditions`: the $\mathbb{F}_q$-subspaces $\mathcal{H}_i$ and
     Conditions 1 and 2 of Theorem 2 (`main.tex:256-269`).
   - `shiftedMooreMatrix`, `shiftedMooreCode`: shifted extended Moore matrices
     $M'_k(\mathbf{a}, \boldsymbol\beta)$ and codes $\mathcal{D}_k(\mathbf{a}, \boldsymbol\beta)$
     (`main.tex:273-282`).
   - `doublyExtendedMooreMatrix`, `doublyExtendedMooreCode`: Definition 6 (`main.tex:309-321`).
   - `triplyExtendedMooreMatrix`, `triplyExtendedMooreCode`: triply extended Moore matrices and
     codes (`main.tex:344-354`).
   - `rankExtWeight`, `IsRankExtendedMSRD`, `rankDoublyExtendedMatrix`, `rankDoublyExtendedCode`:
     rank-metric doubly extended codes (`main.tex:431-442`).
   - `IsOneWeightCode`: one-weight (constant-weight) linear codes (`main.tex:486`).
-/

public section

noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2212_05528

/-! ### Section 2: Weight Functions, Associated Metrics, and the Singleton Bound -/

section WeightsAndSingleton

variable {F : Type*} [Field F] {ι : Type*}

/-- A weight function $\mathrm{wt} : F^\iota \to \mathbb{N}$ (`main.tex:103-111`), satisfying:
(1) $\mathrm{wt}(c) = 0 \iff c = 0$,
(2) $\mathrm{wt}(\lambda c) = \mathrm{wt}(c)$ for all $\lambda \in F^*$, and
(3) $\mathrm{wt}(c + d) \le \mathrm{wt}(c) + \mathrm{wt}(d)$. -/
structure IsWeightFn (wt : (ι → F) → ℕ) : Prop where
  eq_zero_iff : ∀ c : ι → F, wt c = 0 ↔ c = 0
  smul_of_ne_zero : ∀ (a : F) (c : ι → F), a ≠ 0 → wt (a • c) = wt c
  add_le : ∀ c d : ι → F, wt (c + d) ≤ wt c + wt d

namespace IsWeightFn

variable {wt : (ι → F) → ℕ}

/-- A weight function maps the zero vector to $0$. -/
theorem map_zero (h : IsWeightFn wt) : wt 0 = 0 :=
  (h.eq_zero_iff 0).mpr rfl

/-- A weight function is positive on nonzero vectors. -/
theorem pos_of_ne_zero (h : IsWeightFn wt) {c : ι → F} (hc : c ≠ 0) : 0 < wt c :=
  Nat.pos_of_ne_zero fun h0 ↦ hc ((h.eq_zero_iff c).mp h0)

/-- A weight function is invariant under negation. -/
theorem map_neg (h : IsWeightFn wt) (c : ι → F) : wt (-c) = wt c := by
  have h1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  simpa using h.smul_of_ne_zero (-1) c h1

end IsWeightFn

/-- The metric $d(c, d) = \mathrm{wt}(c - d)$ associated to a weight function (`main.tex:112`). -/
def weightDist (wt : (ι → F) → ℕ) (c d : ι → F) : ℕ :=
  wt (c - d)

/-- Definition equation for `weightDist`. -/
@[simp]
theorem weightDist_apply (wt : (ι → F) → ℕ) (c d : ι → F) :
    weightDist wt c d = wt (c - d) := by rfl

/-- Reflexivity of `weightDist`. -/
theorem weightDist_self {wt : (ι → F) → ℕ} (h : IsWeightFn wt) (c : ι → F) :
    weightDist wt c c = 0 := by
  simp [h.map_zero]

/-- Definiteness of `weightDist`. -/
theorem weightDist_eq_zero_iff {wt : (ι → F) → ℕ} (h : IsWeightFn wt) (c d : ι → F) :
    weightDist wt c d = 0 ↔ c = d := by
  rw [weightDist_apply, h.eq_zero_iff, sub_eq_zero]

/-- Symmetry of `weightDist`. -/
theorem weightDist_comm {wt : (ι → F) → ℕ} (h : IsWeightFn wt) (c d : ι → F) :
    weightDist wt c d = weightDist wt d c := by
  rw [weightDist_apply, weightDist_apply, ← neg_sub, h.map_neg]

/-- Triangle inequality for `weightDist`. -/
theorem weightDist_triangle {wt : (ι → F) → ℕ} (h : IsWeightFn wt) (c d e : ι → F) :
    weightDist wt c e ≤ weightDist wt c d + weightDist wt d e := by
  simpa [weightDist_apply, sub_add_sub_cancel] using h.add_le (c - d) (d - e)

/-- The minimum distance $d(\mathcal{C}) = \min \{ d(c, d) \mid c, d \in \mathcal{C},\, c \neq d \}$
of an arbitrary code $\mathcal{C} \subseteq F^\iota$ (`main.tex:114-115`). -/
def codeMinDist (wt : (ι → F) → ℕ) (C : Set (ι → F)) : ℕ :=
  sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ weightDist wt x y = d}

/-- Definition equation for `codeMinDist`. -/
theorem codeMinDist_def (wt : (ι → F) → ℕ) (C : Set (ι → F)) :
    codeMinDist wt C = sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ weightDist wt x y = d} := by rfl

/-- The minimum nonzero weight $\min \{ \mathrm{wt}(c) \mid c \in \mathcal{C} \setminus \{0\} \}$
of a linear code $\mathcal{C} \le F^\iota$ (`main.tex:116`). -/
def minWeight (wt : (ι → F) → ℕ) (C : TauCeti.LinearCode F ι) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ wt c = d}

/-- Definition equation for `minWeight`. -/
theorem minWeight_def (wt : (ι → F) → ℕ) (C : TauCeti.LinearCode F ι) :
    minWeight wt C = sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ wt c = d} := by rfl

/-- For any linear code $\mathcal{C}$, its minimum distance equals its minimum nonzero weight
(`main.tex:116`). -/
theorem codeMinDist_eq_minWeight (wt : (ι → F) → ℕ) (C : TauCeti.LinearCode F ι) :
    codeMinDist wt (C : Set (ι → F)) = minWeight wt C := by
  rw [codeMinDist_def, minWeight_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy, rfl⟩
  · rintro ⟨c, hc, hc0, rfl⟩
    exact ⟨c, hc, 0, C.zero_mem, hc0, by simp [weightDist]⟩

/-- The minimum weight of a linear code is at most the weight of any nonzero codeword. -/
theorem minWeight_le {wt : (ι → F) → ℕ} {C : TauCeti.LinearCode F ι} {c : ι → F}
    (hc : c ∈ C) (hc0 : c ≠ 0) :
    minWeight wt C ≤ wt c :=
  Nat.sInf_le ⟨c, hc, hc0, rfl⟩

/-- Any nonzero linear code contains a nonzero codeword achieving `minWeight`. -/
theorem exists_mem_ne_zero_wt_eq_minWeight (wt : (ι → F) → ℕ)
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ wt c = minWeight wt C := by
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff C).mp hC
  have hne : ({d : ℕ | ∃ x ∈ C, x ≠ 0 ∧ wt x = d}).Nonempty := ⟨wt c, c, hc, hc0, rfl⟩
  exact Nat.sInf_mem hne

/-- Lower bound criterion for `minWeight` on a nonzero linear code. -/
theorem le_minWeight_iff {wt : (ι → F) → ℕ} {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minWeight wt C ↔ ∀ c ∈ C, c ≠ 0 → d ≤ wt c := by
  constructor
  · intro hd c hc hc0
    exact hd.trans (minWeight_le hc hc0)
  · intro h
    obtain ⟨c, hc, hc0, hwt⟩ := exists_mem_ne_zero_wt_eq_minWeight wt hC
    rw [← hwt]
    exact h c hc hc0

/-- The minimum weight of a nonzero linear code with respect to a weight function is positive. -/
theorem minWeight_pos {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt)
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    1 ≤ minWeight wt C := by
  obtain ⟨c, hc, hc0, hwt_c⟩ := exists_mem_ne_zero_wt_eq_minWeight wt hC
  rw [← hwt_c]
  exact hwt.pos_of_ne_zero hc0

/-- Monotonicity of `minWeight`: a larger nonzero subcode has smaller or equal minimum weight. -/
theorem minWeight_anti {wt : (ι → F) → ℕ} {C₁ C₂ : TauCeti.LinearCode F ι}
    (hC₁ : C₁ ≠ ⊥) (hle : C₁ ≤ C₂) :
    minWeight wt C₂ ≤ minWeight wt C₁ := by
  obtain ⟨c, hc, hc0, hwt_c⟩ := exists_mem_ne_zero_wt_eq_minWeight wt hC₁
  rw [← hwt_c]
  exact minWeight_le (hle hc) hc0

/-- For the Hamming weight `hammingNorm`, `minWeight` coincides with `Set.hammingMinDist`. -/
theorem minWeight_hammingNorm_eq_hammingMinDist [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) :
    minWeight hammingNorm C = (C : Set (ι → F)).hammingMinDist := by
  simpa [minWeight] using (Set.hammingMinDist_eq_sInf_hammingNorm (E := C.toAddSubgroup)).symm

/-- The Hamming weight `hammingNorm` on $F^\iota$ is a weight function (`main.tex:71, 103-111`). -/
theorem isWeightFn_hammingNorm [Fintype ι] [DecidableEq F] :
    IsWeightFn (hammingNorm : (ι → F) → ℕ) where
  eq_zero_iff _ := hammingNorm_eq_zero
  smul_of_ne_zero a c ha := by
    simp only [hammingNorm, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, ha, false_or]
  add_le c d := by
    classical
    simp only [hammingNorm]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Pi.add_apply] at hi ⊢
    by_contra hnot
    push Not at hnot
    exact hi (by simp [hnot.1, hnot.2])

/-- The Singleton-normalized minimum distance of a linear subcode $\mathcal{C} \le F^\iota$:
equals `minWeight wt C` when $\mathcal{C} \neq \{0\}$ and $|\iota| + 1$ (the infimum of the empty
subset of $[1, |\iota|]$) when $\mathcal{C} = \{0\}$. -/
def subcodeDist [Fintype ι] (wt : (ι → F) → ℕ) (C : TauCeti.LinearCode F ι) : ℕ :=
  if C = ⊥ then Fintype.card ι + 1 else minWeight wt C

/-- On a nonzero linear code, `subcodeDist` equals `minWeight`. -/
@[simp]
theorem subcodeDist_of_ne_bot [Fintype ι] (wt : (ι → F) → ℕ)
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    subcodeDist wt C = minWeight wt C := by
  simp [subcodeDist, hC]

/-- On the zero linear code $\bot$, `subcodeDist` equals $|\iota| + 1$. -/
@[simp]
theorem subcodeDist_bot [Fintype ι] (wt : (ι → F) → ℕ) :
    subcodeDist wt (⊥ : TauCeti.LinearCode F ι) = Fintype.card ι + 1 := by
  simp [subcodeDist]

/-- A weight function `wt` on $F^\iota$ satisfies the Singleton bound (`main.tex:118-123`) if
$d(\mathcal{C}) \le |\iota| - \log_q |\mathcal{C}| + 1$ for every nontrivial code
$\mathcal{C} \subseteq F^\iota$ ($|\mathcal{C}| \ge 2$). -/
def SatisfiesSingletonBound [Fintype F] [Fintype ι] (wt : (ι → F) → ℕ) : Prop :=
  ∀ C : Set (ι → F), C.Nontrivial →
    (codeMinDist wt C : ℝ) ≤
      (Fintype.card ι : ℝ) - Real.logb (Fintype.card F) (Nat.card C) + 1

/-- Definition equation for `SatisfiesSingletonBound`. -/
theorem satisfiesSingletonBound_iff [Fintype F] [Fintype ι] (wt : (ι → F) → ℕ) :
    SatisfiesSingletonBound wt ↔
      ∀ C : Set (ι → F), C.Nontrivial →
        (codeMinDist wt C : ℝ) ≤
          (Fintype.card ι : ℝ) - Real.logb (Fintype.card F) (Nat.card C) + 1 := by rfl

/-- Natural-number cardinality form of `SatisfiesSingletonBound`: for every nontrivial code
$\mathcal{C} \subseteq F^\iota$, $d(\mathcal{C}) \le |\iota| + 1$ and
$|\mathcal{C}| \le |F|^{|\iota| + 1 - d(\mathcal{C})}$. -/
theorem satisfiesSingletonBound_iff_natCard_le [Fintype F] [Fintype ι] (wt : (ι → F) → ℕ) :
    SatisfiesSingletonBound wt ↔
      ∀ C : Set (ι → F), C.Nontrivial →
        codeMinDist wt C ≤ Fintype.card ι + 1 ∧
          Nat.card C ≤ Fintype.card F ^ (Fintype.card ι + 1 - codeMinDist wt C) := by
  have hq_real : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  constructor
  · intro h C hC
    let instC : Fintype C := Set.Finite.fintype (Set.toFinite C)
    have : Nontrivial C := hC.coe_sort
    have hm1 : 1 < Nat.card C := by
      rw [@Nat.card_eq_fintype_card C instC]; exact @Fintype.one_lt_card C instC _
    have hm_pos : (0 : ℝ) < (Nat.card C : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card C)
    have hrpow : (Nat.card C : ℝ) ≤
        (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℝ) + 1 - (codeMinDist wt C : ℝ)) :=
      (Real.logb_le_iff_le_rpow hq_real hm_pos).mp (by linarith [h C hC])
    have hd_le : codeMinDist wt C ≤ Fintype.card ι + 1 := by
      by_contra hgt
      have hexp : (Fintype.card ι : ℝ) + 1 - (codeMinDist wt C : ℝ) ≤ 0 := by
        have hlt : (Fintype.card ι + 1 : ℝ) < (codeMinDist wt C : ℝ) := by
          exact_mod_cast Nat.lt_of_not_ge hgt
        linarith
      have hle1 := Real.rpow_le_one_of_one_le_of_nonpos hq_real.le hexp
      have hm_gt1 : (1 : ℝ) < (Nat.card C : ℝ) := by exact_mod_cast hm1
      linarith
    refine ⟨hd_le, ?_⟩
    have hsub : ((Fintype.card ι + 1 - codeMinDist wt C : ℕ) : ℝ) =
        (Fintype.card ι : ℝ) + 1 - (codeMinDist wt C : ℝ) := by
      rw [Nat.cast_sub hd_le, Nat.cast_add, Nat.cast_one]
    rw [← hsub, Real.rpow_natCast] at hrpow
    exact_mod_cast hrpow
  · intro h C hC
    obtain ⟨hd_le, hcard⟩ := h C hC
    let instC : Fintype C := Set.Finite.fintype (Set.toFinite C)
    have : Nonempty C := hC.nonempty.to_subtype
    have hm_pos : (0 : ℝ) < (Nat.card C : ℝ) := by
      rw [@Nat.card_eq_fintype_card C instC]; exact_mod_cast @Fintype.card_pos C instC _
    have hsub : ((Fintype.card ι + 1 - codeMinDist wt C : ℕ) : ℝ) =
        (Fintype.card ι : ℝ) + 1 - (codeMinDist wt C : ℝ) := by
      rw [Nat.cast_sub hd_le, Nat.cast_add, Nat.cast_one]
    have hrpow : (Nat.card C : ℝ) ≤
        (Fintype.card F : ℝ) ^ ((Fintype.card ι : ℝ) + 1 - (codeMinDist wt C : ℝ)) := by
      rw [← hsub, Real.rpow_natCast]; exact_mod_cast hcard
    linarith [(Real.logb_le_iff_le_rpow hq_real hm_pos).mpr hrpow]

/-- Under `SatisfiesSingletonBound`, any weight function is bounded above by the ambient length
`Fintype.card ι`. -/
theorem SatisfiesSingletonBound.wt_le_card [Fintype F] [Fintype ι] {wt : (ι → F) → ℕ}
    (hwt : IsWeightFn wt) (hs : SatisfiesSingletonBound wt) (c : ι → F) :
    wt c ≤ Fintype.card ι := by
  by_cases hc : c = 0
  · rw [hc, hwt.map_zero]; exact Nat.zero_le _
  · classical
    let C : Set (ι → F) := {0, c}
    have hC : C.Nontrivial := ⟨0, by simp [C], c, by simp [C], Ne.symm hc⟩
    have hcard : Nat.card C = 2 := by
      have hfin : (({0, c} : Finset (ι → F)) : Set (ι → F)) = C := by simp [C]
      rw [← hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair (Ne.symm hc)]
    have hdist : codeMinDist wt C = wt c := by
      rw [codeMinDist_def]
      have hset : {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ weightDist wt x y = d} = {wt c} := by
        ext d
        simp only [Set.mem_ofPred_eq, C, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl | rfl, y, rfl | rfl, hxy, rfl⟩
          · exact (hxy rfl).elim
          · rw [weightDist_apply, zero_sub, hwt.map_neg]
          · rw [weightDist_apply, sub_zero]
          · exact (hxy rfl).elim
        · rintro rfl; exact ⟨c, Or.inr rfl, 0, Or.inl rfl, hc, by simp [weightDist_apply]⟩
      rw [hset, csInf_singleton]
    obtain ⟨hd_le, hpow⟩ := (satisfiesSingletonBound_iff_natCard_le wt).mp hs C hC
    rw [hcard, hdist] at hpow
    rw [hdist] at hd_le
    by_contra hgt
    have heq : wt c = Fintype.card ι + 1 := by omega
    rw [heq, Nat.sub_self, pow_zero] at hpow
    omega

/-- Linear-code specialization of the Singleton bound over an arbitrary field `F`
(`main.tex:118-123`): $d(\mathcal{C}) \le |\iota| - \dim_F(\mathcal{C}) + 1$ (equivalently
$\dim_F(\mathcal{C}) + d(\mathcal{C}) \le |\iota| + 1$) for every nonzero linear code
$\mathcal{C} \le F^\iota$. -/
def SatisfiesLinearSingletonBound [Fintype ι] (wt : (ι → F) → ℕ) : Prop :=
  ∀ C : TauCeti.LinearCode F ι, C ≠ ⊥ →
    Module.finrank F C + minWeight wt C ≤ Fintype.card ι + 1

/-- Definition equation for `SatisfiesLinearSingletonBound`. -/
theorem satisfiesLinearSingletonBound_iff [Fintype ι] (wt : (ι → F) → ℕ) :
    SatisfiesLinearSingletonBound wt ↔
      ∀ C : TauCeti.LinearCode F ι, C ≠ ⊥ →
        Module.finrank F C + minWeight wt C ≤ Fintype.card ι + 1 := by rfl

/-- Any weight satisfying the general nonlinear Singleton bound over a finite field also satisfies
the linear Singleton bound. -/
theorem SatisfiesSingletonBound.toLinear [Fintype F] [Fintype ι] {wt : (ι → F) → ℕ}
    (h : SatisfiesSingletonBound wt) : SatisfiesLinearSingletonBound wt := by
  intro C hC
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff C).mp hC
  have hCn : (C : Set (ι → F)).Nontrivial := ⟨0, C.zero_mem, v, hv, hv0.symm⟩
  obtain ⟨hd_le, hpow⟩ := (satisfiesSingletonBound_iff_natCard_le wt).mp h (C : Set (ι → F)) hCn
  rw [codeMinDist_eq_minWeight] at hd_le hpow
  have hcard : Nat.card (C : Set (ι → F)) = Fintype.card F ^ Module.finrank F C := by
    change Nat.card C = _
    rw [Nat.card_congr (Module.finBasis F C).equivFun.toEquiv, Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard] at hpow
  have hdim_le : Module.finrank F C ≤ Fintype.card ι + 1 - minWeight wt C :=
    (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hpow
  omega

/-- Under `SatisfiesLinearSingletonBound`, `minWeight wt C ≤ card ι - finrank F C + 1`
(`main.tex:120`). -/
theorem SatisfiesLinearSingletonBound.minWeight_le [Fintype ι] {wt : (ι → F) → ℕ}
    (h : SatisfiesLinearSingletonBound wt) {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    minWeight wt C ≤ Fintype.card ι - Module.finrank F C + 1 := by
  have hle := h C hC
  have hdim : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using C.finrank_le
  omega

/-- Under `SatisfiesLinearSingletonBound`, `subcodeDist wt C ≤ card ι - finrank F C + 1` holds for
all linear codes $\mathcal{C} \le F^\iota$ (including $\mathcal{C} = \bot$). -/
theorem SatisfiesLinearSingletonBound.subcodeDist_le [Fintype ι] {wt : (ι → F) → ℕ}
    (h : SatisfiesLinearSingletonBound wt) (C : TauCeti.LinearCode F ι) :
    subcodeDist wt C ≤ Fintype.card ι - Module.finrank F C + 1 := by
  by_cases hC : C = ⊥
  · subst hC; simp
  · rw [subcodeDist_of_ne_bot wt hC]; exact h.minWeight_le hC

/-- Under `SatisfiesLinearSingletonBound`, any weight function is bounded above by
`Fintype.card ι`. -/
theorem SatisfiesLinearSingletonBound.wt_le_card [Fintype ι] {wt : (ι → F) → ℕ}
    (hwt : IsWeightFn wt) (hs : SatisfiesLinearSingletonBound wt) (c : ι → F) :
    wt c ≤ Fintype.card ι := by
  by_cases hc : c = 0
  · simp [hc, hwt.map_zero]
  · have hne : Submodule.span F ({c} : Set (ι → F)) ≠ ⊥ := by simp [hc]
    have hs1 := hs _ hne
    have hfin : Module.finrank F (Submodule.span F ({c} : Set (ι → F))) = 1 :=
      finrank_span_singleton hc
    have hle : minWeight wt (Submodule.span F ({c} : Set (ι → F))) = wt c := by
      refine le_antisymm
        (Papers.arxiv_2212_05528.minWeight_le (Submodule.mem_span_singleton_self _) hc)
        ((le_minWeight_iff hne).mpr fun y hy hy0 ↦ ?_)
      rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
      exact (hwt.smul_of_ne_zero a c fun ha0 ↦ hy0 (by simp [ha0])).ge
    omega

/-- Under `SatisfiesSingletonBound`, `minWeight wt C ≤ card ι - finrank F C + 1`
(`main.tex:120`). -/
theorem SatisfiesSingletonBound.minWeight_le [Fintype F] [Fintype ι] {wt : (ι → F) → ℕ}
    (h : SatisfiesSingletonBound wt) {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    minWeight wt C ≤ Fintype.card ι - Module.finrank F C + 1 :=
  h.toLinear.minWeight_le hC

/-- Under `SatisfiesSingletonBound`, `subcodeDist wt C ≤ card ι - finrank F C + 1` holds for all
linear codes $\mathcal{C} \le F^\iota$ (including $\mathcal{C} = \bot$). -/
theorem SatisfiesSingletonBound.subcodeDist_le [Fintype F] [Fintype ι] {wt : (ι → F) → ℕ}
    (h : SatisfiesSingletonBound wt) (C : TauCeti.LinearCode F ι) :
    subcodeDist wt C ≤ Fintype.card ι - Module.finrank F C + 1 :=
  h.toLinear.subcodeDist_le C

/-- A nonzero linear code $\mathcal{C} \le F^\iota$ attains the Singleton bound for `wt`
(`main.tex:120, 181`) if $\dim_F(\mathcal{C}) + d(\mathcal{C}) = |\iota| + 1$. -/
def AttainsSingletonBound [Fintype ι] (wt : (ι → F) → ℕ) (C : TauCeti.LinearCode F ι) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C + minWeight wt C = Fintype.card ι + 1

/-- Definition equation for `AttainsSingletonBound`. -/
@[simp]
theorem attainsSingletonBound_iff [Fintype ι] (wt : (ι → F) → ℕ)
    (C : TauCeti.LinearCode F ι) :
    AttainsSingletonBound wt C ↔
      C ≠ ⊥ ∧ Module.finrank F C + minWeight wt C = Fintype.card ι + 1 := by rfl

/-- Equivalent subtracted form $d(\mathcal{C}) = n - k + 1$ of `AttainsSingletonBound` when `wt`
has positive weights on nonzero vectors (`main.tex:120, 185`). -/
theorem attainsSingletonBound_iff_minWeight_eq [Fintype ι] {wt : (ι → F) → ℕ}
    (hwt : IsWeightFn wt) {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    AttainsSingletonBound wt C ↔
      minWeight wt C = Fintype.card ι - Module.finrank F C + 1 := by
  rw [attainsSingletonBound_iff, and_iff_right hC]
  have hdim : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using C.finrank_le
  have hpos : 1 ≤ minWeight wt C := minWeight_pos hwt hC
  omega

/-- Subcode-normalized Singleton attainment predicate $d(\mathcal{C}) = n - \dim(\mathcal{C}) + 1$,
which agrees with `AttainsSingletonBound` on nonzero codes and holds on $\bot$ (`main.tex:185`). -/
def AttainsSingletonBoundOrBot [Fintype ι] (wt : (ι → F) → ℕ)
    (C : TauCeti.LinearCode F ι) : Prop :=
  subcodeDist wt C = Fintype.card ι - Module.finrank F C + 1

/-- Definition equation for `AttainsSingletonBoundOrBot`. -/
theorem attainsSingletonBoundOrBot_iff [Fintype ι] (wt : (ι → F) → ℕ)
    (C : TauCeti.LinearCode F ι) :
    AttainsSingletonBoundOrBot wt C ↔
      subcodeDist wt C = Fintype.card ι - Module.finrank F C + 1 := by rfl

/-- `AttainsSingletonBoundOrBot` holds on $\bot$. -/
@[simp]
theorem attainsSingletonBoundOrBot_bot [Fintype ι] (wt : (ι → F) → ℕ) :
    AttainsSingletonBoundOrBot wt (⊥ : TauCeti.LinearCode F ι) := by
  simp [AttainsSingletonBoundOrBot]

/-- On a nonzero code, `AttainsSingletonBoundOrBot` is equivalent to `AttainsSingletonBound`. -/
theorem attainsSingletonBoundOrBot_iff_of_ne_bot [Fintype ι] {wt : (ι → F) → ℕ}
    (hwt : IsWeightFn wt) {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    AttainsSingletonBoundOrBot wt C ↔ AttainsSingletonBound wt C := by
  rw [AttainsSingletonBoundOrBot, subcodeDist_of_ne_bot wt hC,
    attainsSingletonBound_iff_minWeight_eq hwt hC]

/-- For the Hamming weight `hammingNorm`, `AttainsSingletonBound` is equivalent to
`TauCeti.IsMDS`. -/
theorem attainsSingletonBound_hammingNorm_iff_isMDS [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) :
    AttainsSingletonBound hammingNorm C ↔ TauCeti.IsMDS C := by
  rw [attainsSingletonBound_iff, TauCeti.isMDS_def, minWeight_hammingNorm_eq_hammingMinDist]

/-- Any metric given by a weight upper-bounded by the Hamming weight satisfies the general nonlinear
Singleton bound (`main.tex:123`). -/
theorem satisfiesSingletonBound_of_le_hammingNorm [Fintype F] [Fintype ι] [DecidableEq F]
    {wt : (ι → F) → ℕ} (hle : ∀ c : ι → F, wt c ≤ hammingNorm c) :
    SatisfiesSingletonBound wt := by
  rw [satisfiesSingletonBound_iff_natCard_le]
  intro C hC
  obtain ⟨a, ha, b, hb, hab, hmin⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
  have hmin_wt : codeMinDist wt C ≤ C.hammingMinDist := by
    rw [codeMinDist_def, ← hmin]
    refine (Nat.sInf_le (s := {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ weightDist wt x y = d})
      ⟨a, ha, b, hb, hab, rfl⟩).trans ?_
    rw [weightDist_apply, hammingDist_eq_hammingNorm, show -a + b = -(a - b) by abel,
      isWeightFn_hammingNorm.map_neg]
    exact hle (a - b)
  have hd_le : codeMinDist wt C ≤ Fintype.card ι := hmin_wt.trans Set.hammingMinDist_le_card
  refine ⟨hd_le.trans (Nat.le_succ _), ?_⟩
  have hnat := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC
  exact hnat.trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))

/-- Any metric given by a weight upper-bounded by the Hamming weight satisfies the linear Singleton
bound over an arbitrary field (`main.tex:123`). -/
theorem satisfiesLinearSingletonBound_of_le_hammingNorm [Fintype ι] [DecidableEq F]
    {wt : (ι → F) → ℕ} (hle : ∀ c : ι → F, wt c ≤ hammingNorm c) :
    SatisfiesLinearSingletonBound wt := by
  intro C hC
  obtain ⟨c, hc, hc0, hwt_c⟩ := exists_mem_ne_zero_wt_eq_minWeight hammingNorm hC
  have hmin : minWeight wt C ≤ minWeight hammingNorm C := by
    rw [← hwt_c]; exact (minWeight_le hc hc0).trans (hle c)
  rw [minWeight_hammingNorm_eq_hammingMinDist] at hmin
  exact (Nat.add_le_add_left hmin _).trans (TauCeti.finrank_add_hammingMinDist_le_card_add_one hC)

/-- The Hamming weight satisfies the Singleton bound (`main.tex:123`). -/
theorem satisfiesSingletonBound_hammingNorm [Fintype F] [Fintype ι] [DecidableEq F] :
    SatisfiesSingletonBound (hammingNorm : (ι → F) → ℕ) :=
  satisfiesSingletonBound_of_le_hammingNorm fun _ ↦ le_rfl

/-- The Hamming weight satisfies the linear Singleton bound over an arbitrary field
(`main.tex:123`). -/
theorem satisfiesLinearSingletonBound_hammingNorm [Fintype ι] [DecidableEq F] :
    SatisfiesLinearSingletonBound (hammingNorm : (ι → F) → ℕ) :=
  satisfiesLinearSingletonBound_of_le_hammingNorm fun _ ↦ le_rfl

/-! ### Sums of Weights and Extended Metrics (`main.tex:125-129, 155`) -/

/-- Reindexing invariance of `SatisfiesSingletonBound`. -/
private lemma satisfiesSingletonBound_comp_equiv [Fintype F] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) {wt : (ι₂ → F) → ℕ}
    (hs : SatisfiesSingletonBound wt) :
    SatisfiesSingletonBound (fun c : ι₁ → F ↦ wt (c ∘ e.symm)) := by
  rw [satisfiesSingletonBound_iff_natCard_le] at hs ⊢
  intro C hC
  let f : (ι₁ → F) ≃ (ι₂ → F) := Equiv.arrowCongr e (Equiv.refl F)
  have hC' : (f '' C).Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hC
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, fun heq ↦ hxy (f.injective heq)⟩
  have hcard : Nat.card (f '' C) = Nat.card C := Nat.card_image_of_injective f.injective C
  have hdist : codeMinDist (fun c : ι₁ → F ↦ wt (c ∘ e.symm)) C = codeMinDist wt (f '' C) := by
    rw [codeMinDist_def, codeMinDist_def]; congr 1; ext d
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, fun heq ↦ hxy (f.injective heq), rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, rfl⟩
      exact ⟨x, hx, y, hy, fun heq ↦ hxy (by rw [heq]), rfl⟩
  obtain ⟨hd_le, hpow⟩ := hs (f '' C) hC'
  rw [Fintype.card_congr e, hdist, ← hcard]; exact ⟨hd_le, hpow⟩

/-- Reindexing invariance of `SatisfiesLinearSingletonBound`. -/
private lemma satisfiesLinearSingletonBound_comp_equiv {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) {wt : (ι₂ → F) → ℕ}
    (hs : SatisfiesLinearSingletonBound wt) :
    SatisfiesLinearSingletonBound (fun c : ι₁ → F ↦ wt (c ∘ e.symm)) := by
  intro C hC
  let f : (ι₁ → F) ≃ₗ[F] (ι₂ → F) := LinearEquiv.funCongrLeft F F e.symm
  let C' : TauCeti.LinearCode F ι₂ := Submodule.map f.toLinearMap C
  have hC' : C' ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff C).mp hC
    exact (Submodule.ne_bot_iff C').mpr
      ⟨f v, ⟨v, hv, rfl⟩, fun h ↦ hv0 (f.injective (by simpa using h))⟩
  have hmin : minWeight (fun c : ι₁ → F ↦ wt (c ∘ e.symm)) C = minWeight wt C' := by
    rw [minWeight_def, minWeight_def]; congr 1; ext d
    simp only [Set.mem_ofPred_eq, Submodule.mem_map, LinearEquiv.coe_coe, C']
    constructor
    · rintro ⟨c, hc, hc0, rfl⟩
      exact ⟨f c, ⟨c, hc, rfl⟩, fun h ↦ hc0 (f.injective (by simpa using h)), rfl⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, hc0, rfl⟩; exact ⟨c, hc, fun h ↦ hc0 (by simp [h]), rfl⟩
  rw [Fintype.card_congr e, ← f.finrank_map_eq C, hmin]; exact hs C' hC'

/-- The sum of two weight functions on $F^{\iota_1 \oplus \iota_2}$ (`main.tex:125-127`). -/
def sumTwoWeights {ι₁ ι₂ : Type*} (wt₁ : (ι₁ → F) → ℕ) (wt₂ : (ι₂ → F) → ℕ)
    (c : ι₁ ⊕ ι₂ → F) : ℕ :=
  wt₁ (c ∘ Sum.inl) + wt₂ (c ∘ Sum.inr)

omit [Field F] in
/-- Definition equation for `sumTwoWeights`. -/
@[simp]
theorem sumTwoWeights_apply {ι₁ ι₂ : Type*} (wt₁ : (ι₁ → F) → ℕ) (wt₂ : (ι₂ → F) → ℕ)
    (c : ι₁ ⊕ ι₂ → F) :
    sumTwoWeights wt₁ wt₂ c = wt₁ (c ∘ Sum.inl) + wt₂ (c ∘ Sum.inr) := by rfl

/-- The sum of two weight functions is a weight function (`main.tex:127`). -/
theorem isWeightFn_sumTwoWeights {ι₁ ι₂ : Type*} {wt₁ : (ι₁ → F) → ℕ} {wt₂ : (ι₂ → F) → ℕ}
    (h₁ : IsWeightFn wt₁) (h₂ : IsWeightFn wt₂) :
    IsWeightFn (sumTwoWeights wt₁ wt₂) where
  eq_zero_iff c := by
    simp only [sumTwoWeights_apply, Nat.add_eq_zero_iff, h₁.eq_zero_iff, h₂.eq_zero_iff]
    exact ⟨fun ⟨hL, hR⟩ ↦ by ext (i | j); exacts [congrFun hL i, congrFun hR j],
      fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
  smul_of_ne_zero a c ha := by
    change wt₁ (a • (c ∘ Sum.inl)) + wt₂ (a • (c ∘ Sum.inr)) =
      wt₁ (c ∘ Sum.inl) + wt₂ (c ∘ Sum.inr)
    rw [h₁.smul_of_ne_zero a _ ha, h₂.smul_of_ne_zero a _ ha]
  add_le c d := by
    change wt₁ ((c ∘ Sum.inl) + (d ∘ Sum.inl)) + wt₂ ((c ∘ Sum.inr) + (d ∘ Sum.inr)) ≤
      (wt₁ (c ∘ Sum.inl) + wt₂ (c ∘ Sum.inr)) + (wt₁ (d ∘ Sum.inl) + wt₂ (d ∘ Sum.inr))
    have hL := h₁.add_le (c ∘ Sum.inl) (d ∘ Sum.inl)
    have hR := h₂.add_le (c ∘ Sum.inr) (d ∘ Sum.inr); omega

/-- Fiber minimum-distance lower bound for `sumTwoWeights`. -/
private lemma codeMinDist_fiber_ge {ι₁ ι₂ : Type*} {wt₁ : (ι₁ → F) → ℕ} {wt₂ : (ι₂ → F) → ℕ}
    (hw₁ : IsWeightFn wt₁) (C : Set (ι₁ ⊕ ι₂ → F)) (a : ι₁ → F)
    (hS : ((fun c : ι₁ ⊕ ι₂ → F ↦ c ∘ Sum.inr) ''
      {c ∈ C | c ∘ Sum.inl = a}).Nontrivial) :
    codeMinDist (sumTwoWeights wt₁ wt₂) C ≤
      codeMinDist wt₂ ((fun c : ι₁ ⊕ ι₂ → F ↦ c ∘ Sum.inr) '' {c ∈ C | c ∘ Sum.inl = a}) := by
  rw [codeMinDist_def]
  refine le_csInf ?_ ?_
  · obtain ⟨u, hu, v, hv, huv⟩ := hS
    exact ⟨weightDist wt₂ u v, u, hu, v, hv, huv, rfl⟩
  · rintro e ⟨_, ⟨x, ⟨hx, hπx⟩, rfl⟩, _, ⟨y, ⟨hy, hπy⟩, rfl⟩, hxy₂, rfl⟩
    have hxy : x ≠ y := fun heq ↦ hxy₂ (by rw [heq])
    have hle : codeMinDist (sumTwoWeights wt₁ wt₂) C ≤
        weightDist (sumTwoWeights wt₁ wt₂) x y := Nat.sInf_le ⟨x, hx, y, hy, hxy, rfl⟩
    have hsub0 : (x - y) ∘ Sum.inl = 0 := by
      ext i; exact sub_eq_zero.mpr (congrFun (hπx.trans hπy.symm) i)
    rw [weightDist_apply, sumTwoWeights_apply, hsub0, hw₁.map_zero, zero_add] at hle
    exact hle

/-- The sum of two weights satisfying `SatisfiesSingletonBound` also satisfies
`SatisfiesSingletonBound` for arbitrary (possibly nonlinear) codes (`main.tex:127-128`). -/
theorem satisfiesSingletonBound_sumTwoWeights [Fintype F] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {wt₁ : (ι₁ → F) → ℕ} {wt₂ : (ι₂ → F) → ℕ}
    (hw₁ : IsWeightFn wt₁) (hw₂ : IsWeightFn wt₂)
    (hs₁ : SatisfiesSingletonBound wt₁) (hs₂ : SatisfiesSingletonBound wt₂) :
    SatisfiesSingletonBound (sumTwoWeights wt₁ wt₂) := by
  classical
  rw [satisfiesSingletonBound_iff_natCard_le]
  intro C hC
  let d := codeMinDist (sumTwoWeights wt₁ wt₂) C
  let π₁ : (ι₁ ⊕ ι₂ → F) → (ι₁ → F) := fun c ↦ c ∘ Sum.inl
  let π₂ : (ι₁ ⊕ ι₂ → F) → (ι₂ → F) := fun c ↦ c ∘ Sum.inr
  have hwt₁_le : ∀ v : ι₁ → F, wt₁ v ≤ Fintype.card ι₁ := hs₁.wt_le_card hw₁
  have hwt₂_le : ∀ v : ι₂ → F, wt₂ v ≤ Fintype.card ι₂ := hs₂.wt_le_card hw₂
  have hd_le_card : d ≤ Fintype.card ι₁ + Fintype.card ι₂ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hC
    have hle : d ≤ weightDist (sumTwoWeights wt₁ wt₂) x y := Nat.sInf_le ⟨x, hx, y, hy, hxy, rfl⟩
    rw [weightDist_apply, sumTwoWeights_apply] at hle
    exact hle.trans (Nat.add_le_add (hwt₁_le _) (hwt₂_le _))
  rw [Fintype.card_sum]
  refine ⟨hd_le_card.trans (Nat.le_succ _), ?_⟩
  by_cases hinj : Set.InjOn π₁ C
  · have hC₁ : (π₁ '' C).Nontrivial := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hC
      exact ⟨π₁ x, ⟨x, hx, rfl⟩, π₁ y, ⟨y, hy, rfl⟩, fun heq ↦ hxy (hinj hx hy heq)⟩
    have hcard : Nat.card C = Nat.card (π₁ '' C) := (Nat.card_image_of_injOn hinj).symm
    have hcard_le1 : Nat.card (π₁ '' C) ≤ Fintype.card F ^ Fintype.card ι₁ := by
      let inst1 : Fintype (π₁ '' C) := Set.Finite.fintype (Set.toFinite _)
      rw [@Nat.card_eq_fintype_card (π₁ '' C) inst1, ← Fintype.card_fun]
      exact @Fintype.card_le_of_injective (π₁ '' C) (ι₁ → F) inst1 _ (fun x ↦ x.1)
        Subtype.val_injective
    by_cases hdn₂ : d ≤ Fintype.card ι₂
    · exact (hcard.symm ▸ hcard_le1).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
    · have hd₁_ge : d - Fintype.card ι₂ ≤ codeMinDist wt₁ (π₁ '' C) := by
        rw [codeMinDist_def]
        refine le_csInf ?_ ?_
        · obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := hC₁
          exact ⟨weightDist wt₁ x₁ y₁, x₁, hx₁, y₁, hy₁, hxy₁, rfl⟩
        · rintro e ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy₁, rfl⟩
          have hxy : x ≠ y := fun heq ↦ hxy₁ (by rw [heq])
          have hle : d ≤ weightDist (sumTwoWeights wt₁ wt₂) x y :=
            Nat.sInf_le ⟨x, hx, y, hy, hxy, rfl⟩
          rw [weightDist_apply, sumTwoWeights_apply,
            show (x - y) ∘ Sum.inl = π₁ x - π₁ y from rfl,
            show (x - y) ∘ Sum.inr = π₂ x - π₂ y from rfl] at hle
          have h2 : wt₂ (π₂ x - π₂ y) ≤ Fintype.card ι₂ := hwt₂_le _
          rw [weightDist_apply]; omega
      obtain ⟨_, hpow₁⟩ := (satisfiesSingletonBound_iff_natCard_le wt₁).mp hs₁ (π₁ '' C) hC₁
      have hexp : Fintype.card ι₁ + 1 - codeMinDist wt₁ (π₁ '' C) ≤
          Fintype.card ι₁ + Fintype.card ι₂ + 1 - d := by omega
      exact (hcard.symm ▸ hpow₁).trans (Nat.pow_le_pow_right Fintype.card_pos hexp)
  · rw [Set.InjOn] at hinj; push Not at hinj
    obtain ⟨x₀, hx₀, y₀, hy₀, hπx₀, hxy₀⟩ := hinj
    have hd_le₂ : d ≤ Fintype.card ι₂ := by
      let Fa₀ : Set (ι₂ → F) := π₂ '' {c ∈ C | π₁ c = π₁ x₀}
      have hFa₀ : Fa₀.Nontrivial := by
        refine ⟨π₂ x₀, ⟨x₀, ⟨hx₀, rfl⟩, rfl⟩, π₂ y₀, ⟨y₀, ⟨hy₀, hπx₀.symm⟩, rfl⟩, fun heq ↦ ?_⟩
        apply hxy₀; ext (i | j); exacts [congrFun hπx₀ i, congrFun heq j]
      have hd_le_Fa₀ : d ≤ codeMinDist wt₂ Fa₀ := codeMinDist_fiber_ge hw₁ C (π₁ x₀) hFa₀
      obtain ⟨_, hpow₂⟩ := (satisfiesSingletonBound_iff_natCard_le wt₂).mp hs₂ Fa₀ hFa₀
      let instFa : Fintype Fa₀ := Set.Finite.fintype (Set.toFinite _)
      have : Nontrivial Fa₀ := hFa₀.coe_sort
      have hm1 : 1 < Nat.card Fa₀ := by
        rw [@Nat.card_eq_fintype_card Fa₀ instFa]; exact @Fintype.one_lt_card Fa₀ instFa _
      by_contra hgt
      have hexp : Fintype.card ι₂ + 1 - codeMinDist wt₂ Fa₀ = 0 := by omega
      rw [hexp, pow_zero] at hpow₂; omega
    let Cfin : Finset (ι₁ ⊕ ι₂ → F) := C.toFinset
    have hC_card : Nat.card C = Cfin.card := by
      rw [← Set.coe_toFinset C, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hfiber : ∀ a : ι₁ → F,
        (Cfin.filter fun c ↦ π₁ c = a).card ≤ Fintype.card F ^ (Fintype.card ι₂ + 1 - d) := by
      intro a
      let S : Set (ι₂ → F) := π₂ '' {c ∈ C | π₁ c = a}
      have hinj_S : Set.InjOn π₂ {c ∈ C | π₁ c = a} := by
        intro u hu v hv huv; ext (i | j); exacts [congrFun (hu.2.trans hv.2.symm) i, congrFun huv j]
      have hcard_eq : (Cfin.filter fun c ↦ π₁ c = a).card = Nat.card S := by
        have hcoe : ((Cfin.filter fun c ↦ π₁ c = a : Finset (ι₁ ⊕ ι₂ → F)) :
            Set (ι₁ ⊕ ι₂ → F)) = {c ∈ C | π₁ c = a} := by ext c; simp [Cfin]
        have hS_eq : Nat.card S = Nat.card {c ∈ C | π₁ c = a} := Nat.card_image_of_injOn hinj_S
        rw [hS_eq, ← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rw [hcard_eq]
      by_cases hS : S.Nontrivial
      · have hd_le_S : d ≤ codeMinDist wt₂ S := codeMinDist_fiber_ge hw₁ C a hS
        obtain ⟨_, hpow₂⟩ := (satisfiesSingletonBound_iff_natCard_le wt₂).mp hs₂ S hS
        exact hpow₂.trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
      · rw [Set.not_nontrivial_iff] at hS
        let instS : Fintype S := Set.Finite.fintype (Set.toFinite _)
        have hle1 : Nat.card S ≤ 1 := by
          rw [@Nat.card_eq_fintype_card S instS]
          exact (@Fintype.card_le_one_iff_subsingleton S instS).mpr hS.coe_sort
        exact hle1.trans (Nat.one_le_pow _ _ Fintype.card_pos)
    have hsum : Cfin.card = ∑ a : ι₁ → F, (Cfin.filter fun c ↦ π₁ c = a).card :=
      Finset.card_eq_sum_card_fiberwise fun c _ ↦ Finset.mem_univ _
    have hle_sum : Cfin.card ≤
        Fintype.card (ι₁ → F) * Fintype.card F ^ (Fintype.card ι₂ + 1 - d) := by
      rw [hsum]
      calc ∑ a : ι₁ → F, (Cfin.filter fun c ↦ π₁ c = a).card
          ≤ ∑ _a : ι₁ → F, Fintype.card F ^ (Fintype.card ι₂ + 1 - d) :=
            Finset.sum_le_sum fun a _ ↦ hfiber a
        _ = Fintype.card (ι₁ → F) * Fintype.card F ^ (Fintype.card ι₂ + 1 - d) := by
            simp [Finset.sum_const, smul_eq_mul]
    rw [Fintype.card_fun, ← pow_add] at hle_sum
    have hexp_eq : Fintype.card ι₁ + (Fintype.card ι₂ + 1 - d) =
        Fintype.card ι₁ + Fintype.card ι₂ + 1 - d := by omega
    rw [hexp_eq] at hle_sum; rwa [hC_card]

/-- The sum of two weights that satisfy the linear Singleton bound also satisfies the linear
Singleton bound over an arbitrary field (`main.tex:127-128`). -/
theorem satisfiesLinearSingletonBound_sumTwoWeights {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {wt₁ : (ι₁ → F) → ℕ} {wt₂ : (ι₂ → F) → ℕ}
    (hw₁ : IsWeightFn wt₁) (hw₂ : IsWeightFn wt₂)
    (hs₁ : SatisfiesLinearSingletonBound wt₁) (hs₂ : SatisfiesLinearSingletonBound wt₂) :
    SatisfiesLinearSingletonBound (sumTwoWeights wt₁ wt₂) := by
  intro C hC
  let proj₁ : (ι₁ ⊕ ι₂ → F) →ₗ[F] (ι₁ → F) :=
    { toFun := fun c ↦ c ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let proj₂ : (ι₁ ⊕ ι₂ → F) →ₗ[F] (ι₂ → F) :=
    { toFun := fun c ↦ c ∘ Sum.inr, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let res₁ : C →ₗ[F] (ι₁ → F) := proj₁.comp C.subtype
  let K₁ : Submodule F C := LinearMap.ker res₁
  have hrn : Module.finrank F (LinearMap.range res₁) + Module.finrank F K₁ =
      Module.finrank F C := LinearMap.finrank_range_add_finrank_ker res₁
  by_cases hK₁ : K₁ = ⊥
  · have hC₁_ne : LinearMap.range res₁ ≠ ⊥ := by
      intro hbot
      have hker_top : K₁ = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.range_eq_bot.mp hbot)
      obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff C).mp hC
      have hcK : (⟨c, hc⟩ : C) ∈ K₁ := hker_top.symm ▸ Submodule.mem_top
      rw [hK₁, Submodule.mem_bot] at hcK; exact hc0 (congrArg Subtype.val hcK)
    obtain ⟨x₁, hx₁_mem, hx₁_ne, hwt_x₁⟩ := exists_mem_ne_zero_wt_eq_minWeight wt₁ hC₁_ne
    rcases hx₁_mem with ⟨⟨c, hc⟩, rfl⟩
    have hc0 : c ≠ 0 := fun h0 ↦ hx₁_ne (by simp [res₁, proj₁, h0])
    have hmin_le : minWeight (sumTwoWeights wt₁ wt₂) C ≤ wt₁ (c ∘ Sum.inl) + wt₂ (c ∘ Sum.inr) :=
      minWeight_le hc hc0
    have h₂_le : wt₂ (c ∘ Sum.inr) ≤ Fintype.card ι₂ := hs₂.wt_le_card hw₂ (c ∘ Sum.inr)
    have hs₁_range := hs₁ (LinearMap.range res₁) hC₁_ne
    rw [hK₁, finrank_bot, add_zero] at hrn
    rw [Fintype.card_sum]
    change wt₁ (c ∘ Sum.inl) = minWeight wt₁ (LinearMap.range res₁) at hwt_x₁
    omega
  · let res₂ : K₁ →ₗ[F] (ι₂ → F) := (proj₂.comp C.subtype).domRestrict K₁
    let C₂ : TauCeti.LinearCode F ι₂ := LinearMap.range res₂
    have hinj : Function.Injective res₂ := by
      intro u v huv
      have hx₁ : u.1.1 ∘ Sum.inl = 0 := LinearMap.mem_ker.mp u.2
      have hy₁ : v.1.1 ∘ Sum.inl = 0 := LinearMap.mem_ker.mp v.2
      apply Subtype.ext; apply Subtype.ext; funext k
      rcases k with i | j
      · exact (congrFun hx₁ i).trans (congrFun hy₁ i).symm
      · exact congrFun huv j
    have hC₂_finrank : Module.finrank F C₂ = Module.finrank F K₁ :=
      LinearMap.finrank_range_of_inj hinj
    have hC₂_ne : C₂ ≠ ⊥ := by
      obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff K₁).mp hK₁
      intro hbot
      have hv0 : (⟨v, hv_mem⟩ : K₁) = 0 := by
        apply hinj; rw [map_zero]
        have hmem : res₂ ⟨v, hv_mem⟩ ∈ C₂ := LinearMap.mem_range_self res₂ ⟨v, hv_mem⟩
        rw [hbot, Submodule.mem_bot] at hmem; exact hmem
      exact hv_ne (congrArg Subtype.val hv0)
    obtain ⟨x₂, hx₂_mem, hx₂_ne, hwt_x₂⟩ := exists_mem_ne_zero_wt_eq_minWeight wt₂ hC₂_ne
    rcases hx₂_mem with ⟨⟨⟨c, hc⟩, hcK⟩, rfl⟩
    have hc₁ : c ∘ Sum.inl = 0 := LinearMap.mem_ker.mp hcK
    have hc0 : c ≠ 0 := fun h0 ↦ hx₂_ne (by simp [res₂, proj₂, h0])
    have hmin_le : minWeight (sumTwoWeights wt₁ wt₂) C ≤ minWeight wt₂ C₂ := by
      refine (minWeight_le hc hc0).trans ?_
      rw [sumTwoWeights_apply, hc₁, hw₁.map_zero, zero_add]; exact hwt_x₂.le
    have hs₂_C₂ := hs₂ C₂ hC₂_ne
    have hrange_le : Module.finrank F (LinearMap.range res₁) ≤ Fintype.card ι₁ := by
      simpa [Module.finrank_fintype_fun_eq_card] using (LinearMap.range res₁).finrank_le
    rw [Fintype.card_sum]; omega

/-- The sum of a family of weights
$\mathrm{wt}_{\mathrm{sum}}(c) = \sum_{i=1}^\ell \mathrm{wt}_i(c_i)$ on $F^{\Sigma_i \iota_i}$
(`main.tex:125-127`). -/
def sumWeight {α : Type*} [Fintype α] {ι : α → Type*}
    (wt : ∀ i : α, (ι i → F) → ℕ) (c : (Σ i : α, ι i) → F) : ℕ :=
  ∑ i : α, wt i (fun j : ι i ↦ c ⟨i, j⟩)

omit [Field F] in
/-- Definition equation for `sumWeight`. -/
@[simp]
theorem sumWeight_apply {α : Type*} [Fintype α] {ι : α → Type*}
    (wt : ∀ i : α, (ι i → F) → ℕ) (c : (Σ i : α, ι i) → F) :
    sumWeight wt c = ∑ i : α, wt i (fun j : ι i ↦ c ⟨i, j⟩) := by rfl

/-- The sum of a family of weight functions is a weight function (`main.tex:127`). -/
theorem isWeightFn_sumWeight {α : Type*} [Fintype α] {ι : α → Type*}
    {wt : ∀ i : α, (ι i → F) → ℕ} (hwt : ∀ i : α, IsWeightFn (wt i)) :
    IsWeightFn (sumWeight wt) where
  eq_zero_iff c := by
    simp only [sumWeight_apply, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    constructor
    · intro h; ext ⟨i, j⟩; exact congrFun (((hwt i).eq_zero_iff _).mp (h i)) j
    · rintro rfl i; exact (hwt i).map_zero
  smul_of_ne_zero a c ha := by
    simp only [sumWeight_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hwt i).smul_of_ne_zero a (fun j ↦ c ⟨i, j⟩) ha
  add_le c d := by
    simp only [sumWeight_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hwt i).add_le (fun j ↦ c ⟨i, j⟩) (fun j ↦ d ⟨i, j⟩)

/-- Equivalence splitting `Σ i : Fin (n + 1), ι i` into head `ι 0` and tail
`Σ j : Fin n, ι j.succ`. -/
private def sigmaFinSuccEquiv {n : ℕ} (ι : Fin (n + 1) → Type*) :
    (Σ i : Fin (n + 1), ι i) ≃ ι 0 ⊕ (Σ j : Fin n, ι j.succ) where
  toFun p := Fin.cases (fun v ↦ Sum.inl v) (fun j v ↦ Sum.inr ⟨j, v⟩) p.1 p.2
  invFun
    | Sum.inl v => ⟨0, v⟩
    | Sum.inr ⟨j, v⟩ => ⟨j.succ, v⟩
  left_inv p := by rcases p with ⟨i, v⟩; refine Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i v
  right_inv q := by rcases q with v | ⟨j, v⟩ <;> rfl

/-- Finite-index `Fin n` version of `satisfiesSingletonBound_sumWeight`. -/
private lemma satisfiesSingletonBound_sumWeight_fin [Fintype F] :
    ∀ {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
      {wt : ∀ i : Fin n, (ι i → F) → ℕ},
      (∀ i, IsWeightFn (wt i)) → (∀ i, SatisfiesSingletonBound (wt i)) →
      SatisfiesSingletonBound (sumWeight wt)
  | 0, ι, _, wt, _, _ => fun C hC ↦
    let ⟨_, _, _, _, hxy⟩ := hC; (hxy (funext fun p ↦ Fin.elim0 p.1)).elim
  | n + 1, ι, _, wt, hwt, hs => by
    have hsum_eq : sumWeight wt = fun c : (Σ i : Fin (n + 1), ι i) → F ↦
        sumTwoWeights (wt 0) (sumWeight (fun j : Fin n ↦ wt j.succ))
          (c ∘ (sigmaFinSuccEquiv ι).symm) := by
      ext c; rw [sumWeight_apply, Fin.sum_univ_succ, sumTwoWeights_apply, sumWeight_apply]; rfl
    rw [hsum_eq]
    exact satisfiesSingletonBound_comp_equiv (sigmaFinSuccEquiv ι)
      (satisfiesSingletonBound_sumTwoWeights (hwt 0) (isWeightFn_sumWeight fun j ↦ hwt j.succ)
        (hs 0) (satisfiesSingletonBound_sumWeight_fin (fun j ↦ hwt j.succ) (fun j ↦ hs j.succ)))

/-- The sum of any finite family of weights satisfying `SatisfiesSingletonBound` also satisfies
`SatisfiesSingletonBound` (`main.tex:125-128`). -/
theorem satisfiesSingletonBound_sumWeight [Fintype F] {α : Type*} [Fintype α]
    {ι : α → Type*} [∀ i, Fintype (ι i)] {wt : ∀ i : α, (ι i → F) → ℕ}
    (hwt : ∀ i, IsWeightFn (wt i)) (hs : ∀ i, SatisfiesSingletonBound (wt i)) :
    SatisfiesSingletonBound (sumWeight wt) := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let e : (Σ i : α, ι i) ≃ (Σ j : Fin (Fintype.card α), ι (eα.symm j)) :=
    (Equiv.sigmaCongrLeft eα.symm).symm
  have hsum_eq : sumWeight wt = fun c : (Σ i : α, ι i) → F ↦
      sumWeight (fun j : Fin (Fintype.card α) ↦ wt (eα.symm j)) (c ∘ e.symm) := by
    ext c; simp only [sumWeight_apply]; rw [← Equiv.sum_comp eα.symm]; rfl
  rw [hsum_eq]
  exact satisfiesSingletonBound_comp_equiv e
    (satisfiesSingletonBound_sumWeight_fin (fun j ↦ hwt (eα.symm j)) (fun j ↦ hs (eα.symm j)))

/-- Finite-index `Fin n` version of `satisfiesLinearSingletonBound_sumWeight`. -/
private lemma satisfiesLinearSingletonBound_sumWeight_fin :
    ∀ {n : ℕ} {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
      {wt : ∀ i : Fin n, (ι i → F) → ℕ},
      (∀ i, IsWeightFn (wt i)) → (∀ i, SatisfiesLinearSingletonBound (wt i)) →
      SatisfiesLinearSingletonBound (sumWeight wt)
  | 0, ι, _, wt, _, _ => fun C hC ↦
    let ⟨_, _, hv0⟩ := (Submodule.ne_bot_iff C).mp hC; (hv0 (funext fun p ↦ Fin.elim0 p.1)).elim
  | n + 1, ι, _, wt, hwt, hs => by
    have hsum_eq : sumWeight wt = fun c : (Σ i : Fin (n + 1), ι i) → F ↦
        sumTwoWeights (wt 0) (sumWeight (fun j : Fin n ↦ wt j.succ))
          (c ∘ (sigmaFinSuccEquiv ι).symm) := by
      ext c; rw [sumWeight_apply, Fin.sum_univ_succ, sumTwoWeights_apply, sumWeight_apply]; rfl
    rw [hsum_eq]
    exact satisfiesLinearSingletonBound_comp_equiv (sigmaFinSuccEquiv ι)
      (satisfiesLinearSingletonBound_sumTwoWeights (hwt 0)
        (isWeightFn_sumWeight fun j ↦ hwt j.succ) (hs 0)
        (satisfiesLinearSingletonBound_sumWeight_fin (fun j ↦ hwt j.succ) (fun j ↦ hs j.succ)))

/-- The sum of any finite family of weights satisfying `SatisfiesLinearSingletonBound` also
satisfies `SatisfiesLinearSingletonBound` over an arbitrary field (`main.tex:125-128`). -/
theorem satisfiesLinearSingletonBound_sumWeight {α : Type*} [Fintype α]
    {ι : α → Type*} [∀ i, Fintype (ι i)] {wt : ∀ i : α, (ι i → F) → ℕ}
    (hwt : ∀ i, IsWeightFn (wt i)) (hs : ∀ i, SatisfiesLinearSingletonBound (wt i)) :
    SatisfiesLinearSingletonBound (sumWeight wt) := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let e : (Σ i : α, ι i) ≃ (Σ j : Fin (Fintype.card α), ι (eα.symm j)) :=
    (Equiv.sigmaCongrLeft eα.symm).symm
  have hsum_eq : sumWeight wt = fun c : (Σ i : α, ι i) → F ↦
      sumWeight (fun j : Fin (Fintype.card α) ↦ wt (eα.symm j)) (c ∘ e.symm) := by
    ext c; simp only [sumWeight_apply]; rw [← Equiv.sum_comp eα.symm]; rfl
  rw [hsum_eq]
  exact satisfiesLinearSingletonBound_comp_equiv e
    (satisfiesLinearSingletonBound_sumWeight_fin (fun j ↦ hwt (eα.symm j))
      (fun j ↦ hs (eα.symm j)))

/-- The extended weight $\mathrm{wt}_e(c_1, c_2) = \mathrm{wt}(c_1) + \mathrm{wt}_H(c_2)$ on
$F^{\iota \oplus \mathrm{Fin}\,t}$ (`main.tex:155, 164`). -/
def extWeight [DecidableEq F] {t : ℕ} (wt : (ι → F) → ℕ) (c : ι ⊕ Fin t → F) : ℕ :=
  sumTwoWeights wt hammingNorm c

/-- Definition equation for `extWeight`. -/
@[simp]
theorem extWeight_apply [DecidableEq F] {t : ℕ} (wt : (ι → F) → ℕ) (c : ι ⊕ Fin t → F) :
    extWeight wt c = wt (c ∘ Sum.inl) + hammingNorm (c ∘ Sum.inr) := by rfl

/-- `extWeight wt` is a weight function whenever `wt` is (`main.tex:127, 155`). -/
theorem isWeightFn_extWeight [DecidableEq F] {t : ℕ} {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt) :
    IsWeightFn (extWeight (t := t) wt) :=
  isWeightFn_sumTwoWeights hwt isWeightFn_hammingNorm

/-- `extWeight wt` satisfies the Singleton bound whenever `wt` does (`main.tex:127-128, 181`). -/
theorem satisfiesSingletonBound_extWeight [Fintype F] [Fintype ι] [DecidableEq F] {t : ℕ}
    {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt) (hs : SatisfiesSingletonBound wt) :
    SatisfiesSingletonBound (extWeight (t := t) wt) :=
  satisfiesSingletonBound_sumTwoWeights hwt isWeightFn_hammingNorm hs
    satisfiesSingletonBound_hammingNorm

/-- `extWeight wt` satisfies the linear Singleton bound whenever `wt` does over an arbitrary field
(`main.tex:127-128, 181`). -/
theorem satisfiesLinearSingletonBound_extWeight [Fintype ι] [DecidableEq F] {t : ℕ}
    {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt) (hs : SatisfiesLinearSingletonBound wt) :
    SatisfiesLinearSingletonBound (extWeight (t := t) wt) :=
  satisfiesLinearSingletonBound_sumTwoWeights hwt isWeightFn_hammingNorm hs
    satisfiesLinearSingletonBound_hammingNorm

end WeightsAndSingleton

/-! ### Section 4–7 Carriers: Sum-Rank Metric, Extended Moore Matrices, and One-Weight Codes -/

section SumRankAndMoore

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The sum-rank weight $\mathrm{wt}_{SR}(c) = \sum_{i=1}^g \mathrm{wt}_R(c^{(i)})$ on
$L^{\mathrm{Fin}\,g \times \mathrm{Fin}\,r}$ over $K$ for the length partition $(g, r)$
(`main.tex:234-236`). -/
def sumRankWeight (g r : ℕ) (c : Fin g × Fin r → L) : ℕ :=
  ∑ i : Fin g, RankMetric.rankWeight K L (fun j : Fin r ↦ c (i, j))

/-- Definition equation for `sumRankWeight`. -/
@[simp]
theorem sumRankWeight_apply (g r : ℕ) (c : Fin g × Fin r → L) :
    sumRankWeight K L g r c =
      ∑ i : Fin g, RankMetric.rankWeight K L (fun j : Fin r ↦ c (i, j)) := by rfl

/-- Each block's rank weight is bounded above by its Hamming weight. -/
theorem rankWeight_le_hammingNorm {ι : Type*} [Fintype ι] [DecidableEq L] (d : ι → L) :
    RankMetric.rankWeight K L d ≤ hammingNorm d := by
  classical
  rw [RankMetric.rankWeight_def, RankMetric.colSupport_def]
  let S : Finset L := (Finset.univ.filter fun j : ι ↦ d j ≠ 0).image d
  have hle : Submodule.span K (Set.range d) ≤ Submodule.span K (S : Set L) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨j, rfl⟩
    by_cases hj : d j = 0
    · rw [hj]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩))
  refine (Submodule.finrank_mono hle).trans ((finrank_span_le_card (R := K) (S : Set L)).trans ?_)
  rw [Finset.toFinset_coe]; exact Finset.card_image_le

/-- The sum-rank weight is bounded above by the Hamming weight (`main.tex:123`). -/
theorem sumRankWeight_le_hammingNorm [DecidableEq L] (g r : ℕ) (c : Fin g × Fin r → L) :
    sumRankWeight K L g r c ≤ hammingNorm c := by
  calc sumRankWeight K L g r c
      ≤ ∑ i : Fin g, hammingNorm (fun j : Fin r ↦ c (i, j)) :=
        Finset.sum_le_sum fun i _ ↦ rankWeight_le_hammingNorm K L (fun j ↦ c (i, j))
    _ = hammingNorm c := by
        simp only [hammingNorm, Finset.card_filter]
        exact (Fintype.sum_prod_type (fun p : Fin g × Fin r ↦ if c p ≠ 0 then 1 else 0)).symm

/-- The sum-rank weight is a weight function on $L^{\mathrm{Fin}\,g \times \mathrm{Fin}\,r}$
(`main.tex:123, 234-236`). -/
theorem isWeightFn_sumRankWeight (g r : ℕ) :
    IsWeightFn (sumRankWeight K L g r) where
  eq_zero_iff c := by
    simp only [sumRankWeight_apply, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
      RankMetric.rankWeight_eq_zero_iff]
    exact ⟨fun h ↦ by ext ⟨i, j⟩; exact congrFun (h i) j, fun h _ ↦ by subst h; rfl⟩
  smul_of_ne_zero a c ha := by
    simp only [sumRankWeight_apply]
    exact Finset.sum_congr rfl fun i _ ↦ RankMetric.rankWeight_smul_of_ne_zero K L ha _
  add_le c d := by
    simp only [sumRankWeight_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      RankMetric.rankWeight_add_le K L (fun j ↦ c (i, j)) (fun j ↦ d (i, j))

/-- The sum-rank metric satisfies the Singleton bound (`main.tex:123`). -/
theorem satisfiesSingletonBound_sumRankWeight [Fintype L] (g r : ℕ) :
    SatisfiesSingletonBound (sumRankWeight K L g r) := by
  classical
  exact satisfiesSingletonBound_of_le_hammingNorm (sumRankWeight_le_hammingNorm K L g r)

/-- The sum-rank metric satisfies the linear Singleton bound (`main.tex:123`). -/
theorem satisfiesLinearSingletonBound_sumRankWeight (g r : ℕ) :
    SatisfiesLinearSingletonBound (sumRankWeight K L g r) := by
  classical
  exact satisfiesLinearSingletonBound_of_le_hammingNorm (sumRankWeight_le_hammingNorm K L g r)

/-- A linear code $\mathcal{C} \le L^{\mathrm{Fin}\,g \times \mathrm{Fin}\,r}$ is maximum sum-rank
distance (MSRD) over $K$ for the length partition $(g, r)$ if it attains the Singleton bound for
`sumRankWeight K L g r` (`main.tex:92, 262`). -/
def IsMSRD (g r : ℕ) (C : TauCeti.LinearCode L (Fin g × Fin r)) : Prop :=
  AttainsSingletonBound (sumRankWeight K L g r) C

/-- Definition equation for `IsMSRD`. -/
@[simp]
theorem isMSRD_iff (g r : ℕ) (C : TauCeti.LinearCode L (Fin g × Fin r)) :
    IsMSRD K L g r C ↔ AttainsSingletonBound (sumRankWeight K L g r) C := by rfl

/-- A linear code $\mathcal{C}_e \le L^{(\mathrm{Fin}\,g \times \mathrm{Fin}\,r) \oplus
\mathrm{Fin}\,t}$ is MSRD for the extended sum-rank metric $d_e = d_{SR} + d_H$ if it attains the
Singleton bound for `extWeight (sumRankWeight K L g r)` (`main.tex:326-328, 351-353`). -/
def IsExtendedMSRD [DecidableEq L] (g r t : ℕ)
    (C : TauCeti.LinearCode L ((Fin g × Fin r) ⊕ Fin t)) : Prop :=
  AttainsSingletonBound (extWeight (sumRankWeight K L g r)) C

/-- Definition equation for `IsExtendedMSRD`. -/
@[simp]
theorem isExtendedMSRD_iff [DecidableEq L] (g r t : ℕ)
    (C : TauCeti.LinearCode L ((Fin g × Fin r) ⊕ Fin t)) :
    IsExtendedMSRD K L g r t C ↔
      AttainsSingletonBound (extWeight (sumRankWeight K L g r)) C := by rfl

/-- The geometric series exponent $\sum_{u=0}^{s-1} q^u = (q^s - 1)/(q - 1)$ appearing in
Definition 4 (`main.tex:241-250`). -/
def qGeomSum (q s : ℕ) : ℕ :=
  ∑ u ∈ Finset.range s, q ^ u

/-- Base case `qGeomSum q 0 = 0`. -/
@[simp]
theorem qGeomSum_zero (q : ℕ) : qGeomSum q 0 = 0 := by rfl

/-- Base case `qGeomSum q 1 = 1`. -/
@[simp]
theorem qGeomSum_one (q : ℕ) : qGeomSum q 1 = 1 := by
  simp [qGeomSum]

/-- Case `qGeomSum q 2 = q + 1`. -/
theorem qGeomSum_two (q : ℕ) : qGeomSum q 2 = q + 1 := by
  simp [qGeomSum, Finset.sum_range_succ, add_comm]

/-- Step formula `qGeomSum q (s + 1) = qGeomSum q s + q ^ s`. -/
theorem qGeomSum_add_one (q s : ℕ) : qGeomSum q (s + 1) = qGeomSum q s + q ^ s :=
  Finset.sum_range_succ (fun u ↦ q ^ u) s

/-- Recurrence `qGeomSum q (s + 1) = q * qGeomSum q s + 1` (`main.tex:297`). -/
theorem qGeomSum_succ (q s : ℕ) : qGeomSum q (s + 1) = q * qGeomSum q s + 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc
      qGeomSum q (s + 1 + 1) = qGeomSum q (s + 1) + q ^ (s + 1) := qGeomSum_add_one q (s + 1)
      _ = (q * qGeomSum q s + 1) + q ^ (s + 1) := by rw [ih]
      _ = q * (qGeomSum q s + q ^ s) + 1 := by ring
      _ = q * qGeomSum q (s + 1) + 1 := by rw [← qGeomSum_add_one]

/-- Closed form `(q - 1) * qGeomSum q s = q ^ s - 1` for $q \ge 1$. -/
theorem mul_qGeomSum_eq_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    (q - 1) * qGeomSum q s = q ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [qGeomSum_add_one, mul_add, ih]
    have hqs : 1 ≤ q ^ s := Nat.one_le_pow s q hq
    zify [hq, hqs, Nat.one_le_pow (s + 1) q hq]
    ring

/-- Division form `(q ^ s - 1) / (q - 1) = qGeomSum q s` for $q > 1$. -/
theorem pow_sub_one_div_eq_qGeomSum {q : ℕ} (hq : 1 < q) (s : ℕ) :
    (q ^ s - 1) / (q - 1) = qGeomSum q s := by
  rw [← mul_qGeomSum_eq_pow_sub_one hq.le s, Nat.mul_div_right _ (by omega)]

/-- The finite-field relative norm $N_{L/K}(a) = a \cdot a^q \cdots a^{q^{m-1}} =
a^{(q^m - 1)/(q - 1)}$ (`main.tex:241`). -/
def fieldNorm [Fintype K] (a : L) : L :=
  ∏ s ∈ Finset.range (Module.finrank K L), a ^ (Fintype.card K ^ s)

/-- Definition equation for `fieldNorm`, expressed via `qGeomSum`. -/
theorem fieldNorm_eq_pow_qGeomSum [Fintype K] (a : L) :
    fieldNorm K L a = a ^ qGeomSum (Fintype.card K) (Module.finrank K L) := by
  rw [fieldNorm, qGeomSum, Finset.prod_pow_eq_pow_sum]

/-- `fieldNorm` is multiplicative. -/
@[simp]
theorem fieldNorm_mul [Fintype K] (a b : L) :
    fieldNorm K L (a * b) = fieldNorm K L a * fieldNorm K L b := by
  simp only [fieldNorm_eq_pow_qGeomSum, mul_pow]

/-- `fieldNorm` of $1$ is $1$. -/
@[simp]
theorem fieldNorm_one [Fintype K] : fieldNorm K L 1 = 1 := by
  simp [fieldNorm_eq_pow_qGeomSum]

/-- The extended Moore matrix $M_k(\mathbf{a}, \boldsymbol\beta) \in L^{k \times ((\ell \mu) \times
r)}$ of Definition 4 (`main.tex:240-252`), with block rows indexed by $s \in \mathrm{Fin}\,k$ and
columns indexed by $((i, u), v) \in (\mathrm{Fin}\,\ell \times \mathrm{Fin}\,\mu) \times
\mathrm{Fin}\,r$. -/
def extendedMooreMatrix [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    Matrix (Fin k) ((Fin ℓ × Fin μ) × Fin r) L :=
  Matrix.of fun s ⟨⟨i, u⟩, v⟩ ↦
    β (u, v) ^ (Fintype.card K ^ (s : ℕ)) * a i ^ qGeomSum (Fintype.card K) (s : ℕ)

omit [Field K] [Algebra K L] in
/-- Entry formula for `extendedMooreMatrix`. -/
@[simp]
theorem extendedMooreMatrix_apply [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (s : Fin k) (p : (Fin ℓ × Fin μ) × Fin r) :
    extendedMooreMatrix K L k a β s p =
      β (p.1.2, p.2) ^ (Fintype.card K ^ (s : ℕ)) *
        a p.1.1 ^ qGeomSum (Fintype.card K) (s : ℕ) := by rfl

/-- The linear code $\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ generated by the rows of the
extended Moore matrix $M_k(\mathbf{a}, \boldsymbol\beta)$ (`main.tex:251`). -/
def extendedMooreCode [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    TauCeti.LinearCode L ((Fin ℓ × Fin μ) × Fin r) :=
  (extendedMooreMatrix K L k a β).generatedBy

omit [Field K] [Algebra K L] in
/-- Definition equation for `extendedMooreCode`. -/
theorem extendedMooreCode_def [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    extendedMooreCode K L k a β = (extendedMooreMatrix K L k a β).generatedBy := by rfl

/-- The $K$-linear subspace $\mathcal{H}_u = \langle \beta_{(u, 1)}, \ldots, \beta_{(u, r)}
\rangle_K \le L$ from Equation (2) (`main.tex:259-260`). -/
def blockSubspace {μ r : ℕ} (β : Fin μ × Fin r → L) (u : Fin μ) : Submodule K L :=
  Submodule.span K (Set.range fun v : Fin r ↦ β (u, v))

/-- Definition equation for `blockSubspace`. -/
theorem blockSubspace_def {μ r : ℕ} (β : Fin μ × Fin r → L) (u : Fin μ) :
    blockSubspace K L β u = Submodule.span K (Set.range fun v : Fin r ↦ β (u, v)) := by rfl

/-- Conditions 1 and 2 of Theorem 2 (`main.tex:263-268`):
(1) $\dim_K(\mathcal{H}_u) = r$ for all $u \in [\mu]$, and
(2) $\mathcal{H}_u \cap (\sum_{j \in \Gamma} \mathcal{H}_j) = \{0\}$ for all $u \in [\mu]$ and
$\Gamma \subseteq [\mu]$ with $u \notin \Gamma$ and $|\Gamma| \le \min(k, \mu) - 1$. -/
structure MooreMSRDConditions {μ r : ℕ} (k : ℕ) (β : Fin μ × Fin r → L) : Prop where
  finrank_eq : ∀ u : Fin μ, Module.finrank K (blockSubspace K L β u) = r
  disjoint_sup : ∀ (u : Fin μ) (Γ : Finset (Fin μ)),
    u ∉ Γ → Γ.card ≤ min k μ - 1 →
      blockSubspace K L β u ⊓ (Γ.sup fun j ↦ blockSubspace K L β j) = ⊥

/-- The shifted extended Moore matrix $M'_k(\mathbf{a}, \boldsymbol\beta)$ (`main.tex:273-281`),
whose $s$-th row ($s \in \mathrm{Fin}\,k$) is row $s + 1$ of the extended Moore sequence. -/
def shiftedMooreMatrix [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    Matrix (Fin k) ((Fin ℓ × Fin μ) × Fin r) L :=
  Matrix.of fun s ⟨⟨i, u⟩, v⟩ ↦
    β (u, v) ^ (Fintype.card K ^ ((s : ℕ) + 1)) *
      a i ^ qGeomSum (Fintype.card K) ((s : ℕ) + 1)

omit [Field K] [Algebra K L] in
/-- Entry formula for `shiftedMooreMatrix`. -/
@[simp]
theorem shiftedMooreMatrix_apply [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (s : Fin k) (p : (Fin ℓ × Fin μ) × Fin r) :
    shiftedMooreMatrix K L k a β s p =
      β (p.1.2, p.2) ^ (Fintype.card K ^ ((s : ℕ) + 1)) *
        a p.1.1 ^ qGeomSum (Fintype.card K) ((s : ℕ) + 1) := by rfl

/-- The linear code $\mathcal{D}_k(\mathbf{a}, \boldsymbol\beta)$ generated by the rows of
$M'_k(\mathbf{a}, \boldsymbol\beta)$ (`main.tex:273`). -/
def shiftedMooreCode [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    TauCeti.LinearCode L ((Fin ℓ × Fin μ) × Fin r) :=
  (shiftedMooreMatrix K L k a β).generatedBy

omit [Field K] [Algebra K L] in
/-- Definition equation for `shiftedMooreCode`. -/
theorem shiftedMooreCode_def [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    shiftedMooreCode K L k a β = (shiftedMooreMatrix K L k a β).generatedBy := by rfl

/-- The doubly extended Moore matrix $M^e_k(\mathbf{a}, \boldsymbol\beta)$ of Definition 6
(`main.tex:309-321`), appending $(1, 0)$ to row $0$, $(0, 1)$ to row $k - 1$, and $(0, 0)$ to
all intermediate rows. -/
def doublyExtendedMooreMatrix [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    Matrix (Fin k) (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2) L :=
  Matrix.of fun s col ↦
    match col with
    | Sum.inl p => extendedMooreMatrix K L k a β s p
    | Sum.inr 0 => if (s : ℕ) = 0 then 1 else 0
    | Sum.inr 1 => if (s : ℕ) + 1 = k then 1 else 0

omit [Field K] [Algebra K L] in
/-- Left-block entry of `doublyExtendedMooreMatrix`. -/
@[simp]
theorem doublyExtendedMooreMatrix_inl [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (s : Fin k) (p : (Fin ℓ × Fin μ) × Fin r) :
    doublyExtendedMooreMatrix K L k a β s (Sum.inl p) =
      extendedMooreMatrix K L k a β s p := by rfl

omit [Field K] [Algebra K L] in
/-- First extension column of `doublyExtendedMooreMatrix`. -/
@[simp]
theorem doublyExtendedMooreMatrix_inr_zero [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (s : Fin k) :
    doublyExtendedMooreMatrix K L k a β s (Sum.inr 0) = if (s : ℕ) = 0 then 1 else 0 := by rfl

omit [Field K] [Algebra K L] in
/-- Second extension column of `doublyExtendedMooreMatrix`. -/
@[simp]
theorem doublyExtendedMooreMatrix_inr_one [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (s : Fin k) :
    doublyExtendedMooreMatrix K L k a β s (Sum.inr 1) =
      if (s : ℕ) + 1 = k then 1 else 0 := by rfl

/-- The doubly extended code $\mathcal{C}^e_k(\mathbf{a}, \boldsymbol\beta)$ generated by
$M^e_k(\mathbf{a}, \boldsymbol\beta)$ (`main.tex:320`). -/
def doublyExtendedMooreCode [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    TauCeti.LinearCode L (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2) :=
  (doublyExtendedMooreMatrix K L k a β).generatedBy

omit [Field K] [Algebra K L] in
/-- Definition equation for `doublyExtendedMooreCode`. -/
theorem doublyExtendedMooreCode_def [Fintype K] {ℓ μ r : ℕ} (k : ℕ)
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    doublyExtendedMooreCode K L k a β =
      (doublyExtendedMooreMatrix K L k a β).generatedBy := by rfl

/-- The triply extended $3 \times (n + 3)$ Moore matrix $G_e = (M_3(\mathbf{a}, \boldsymbol\beta)
\mid I_3)$ of Section 5 (`main.tex:346-350, 373-377`). -/
def triplyExtendedMooreMatrix [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    Matrix (Fin 3) (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 3) L :=
  Matrix.of fun s col ↦
    match col with
    | Sum.inl p => extendedMooreMatrix K L 3 a β s p
    | Sum.inr j => if s = j then 1 else 0

omit [Field K] [Algebra K L] in
/-- Left-block entry of `triplyExtendedMooreMatrix`. -/
@[simp]
theorem triplyExtendedMooreMatrix_inl [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (s : Fin 3) (p : (Fin ℓ × Fin μ) × Fin r) :
    triplyExtendedMooreMatrix K L a β s (Sum.inl p) =
      extendedMooreMatrix K L 3 a β s p := by rfl

omit [Field K] [Algebra K L] in
/-- Right-block entry of `triplyExtendedMooreMatrix`. -/
@[simp]
theorem triplyExtendedMooreMatrix_inr [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (s j : Fin 3) :
    triplyExtendedMooreMatrix K L a β s (Sum.inr j) = if s = j then 1 else 0 := by rfl

/-- The triply extended $3$-dimensional code $\mathcal{C}_e$ generated by
`triplyExtendedMooreMatrix` (`main.tex:345, 372`). -/
def triplyExtendedMooreCode [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    TauCeti.LinearCode L (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 3) :=
  (triplyExtendedMooreMatrix K L a β).generatedBy

omit [Field K] [Algebra K L] in
/-- Definition equation for `triplyExtendedMooreCode`. -/
theorem triplyExtendedMooreCode_def [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) :
    triplyExtendedMooreCode K L a β =
      (triplyExtendedMooreMatrix K L a β).generatedBy := by rfl

/-- The sum-rank weight on
$L^{(\mathrm{Fin}\,\ell \times \mathrm{Fin}\,\mu) \times \mathrm{Fin}\,r}$ over $K$ for the length
partition $(g, r)$ with $g = \ell \mu$ (`main.tex:235, 257`). -/
def blockSumRankWeight (ℓ μ r : ℕ) (c : (Fin ℓ × Fin μ) × Fin r → L) : ℕ :=
  ∑ p : Fin ℓ × Fin μ, RankMetric.rankWeight K L (fun v : Fin r ↦ c (p, v))

/-- Definition equation for `blockSumRankWeight`. -/
@[simp]
theorem blockSumRankWeight_apply (ℓ μ r : ℕ) (c : (Fin ℓ × Fin μ) × Fin r → L) :
    blockSumRankWeight K L ℓ μ r c =
      ∑ p : Fin ℓ × Fin μ, RankMetric.rankWeight K L (fun v : Fin r ↦ c (p, v)) := by rfl

/-- `blockSumRankWeight` is bounded above by the Hamming weight. -/
theorem blockSumRankWeight_le_hammingNorm [DecidableEq L] (ℓ μ r : ℕ)
    (c : (Fin ℓ × Fin μ) × Fin r → L) :
    blockSumRankWeight K L ℓ μ r c ≤ hammingNorm c := by
  calc blockSumRankWeight K L ℓ μ r c
      ≤ ∑ p : Fin ℓ × Fin μ, hammingNorm (fun v : Fin r ↦ c (p, v)) :=
        Finset.sum_le_sum fun p _ ↦ rankWeight_le_hammingNorm K L (fun v ↦ c (p, v))
    _ = hammingNorm c := by
        simp only [hammingNorm, Finset.card_filter]
        exact (Fintype.sum_prod_type
          (fun p : (Fin ℓ × Fin μ) × Fin r ↦ if c p ≠ 0 then 1 else 0)).symm

/-- `blockSumRankWeight` is a weight function. -/
theorem isWeightFn_blockSumRankWeight (ℓ μ r : ℕ) :
    IsWeightFn (blockSumRankWeight K L ℓ μ r) where
  eq_zero_iff c := by
    simp only [blockSumRankWeight_apply, Finset.sum_eq_zero_iff, Finset.mem_univ,
      forall_true_left, RankMetric.rankWeight_eq_zero_iff]
    exact ⟨fun h ↦ by ext ⟨p, v⟩; exact congrFun (h p) v, fun h _ ↦ by subst h; rfl⟩
  smul_of_ne_zero a c ha := by
    simp only [blockSumRankWeight_apply]
    exact Finset.sum_congr rfl fun p _ ↦ RankMetric.rankWeight_smul_of_ne_zero K L ha _
  add_le c d := by
    simp only [blockSumRankWeight_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦
      RankMetric.rankWeight_add_le K L (fun v ↦ c (p, v)) (fun v ↦ d (p, v))

/-- `blockSumRankWeight` satisfies the Singleton bound. -/
theorem satisfiesSingletonBound_blockSumRankWeight [Fintype L] (ℓ μ r : ℕ) :
    SatisfiesSingletonBound (blockSumRankWeight K L ℓ μ r) := by
  classical
  exact satisfiesSingletonBound_of_le_hammingNorm (blockSumRankWeight_le_hammingNorm K L ℓ μ r)

/-- `blockSumRankWeight` satisfies the linear Singleton bound (`main.tex:123`). -/
theorem satisfiesLinearSingletonBound_blockSumRankWeight (ℓ μ r : ℕ) :
    SatisfiesLinearSingletonBound (blockSumRankWeight K L ℓ μ r) := by
  classical
  exact satisfiesLinearSingletonBound_of_le_hammingNorm
    (blockSumRankWeight_le_hammingNorm K L ℓ μ r)

/-- A code in $L^{(\mathrm{Fin}\,\ell \times \mathrm{Fin}\,\mu) \times \mathrm{Fin}\,r}$ is MSRD
over $K$ for the length partition $(\ell \mu, r)$ if it attains the Singleton bound for
`blockSumRankWeight K L ℓ μ r` (`main.tex:262`). -/
def IsBlockMSRD (ℓ μ r : ℕ)
    (C : TauCeti.LinearCode L ((Fin ℓ × Fin μ) × Fin r)) : Prop :=
  AttainsSingletonBound (blockSumRankWeight K L ℓ μ r) C

/-- Definition equation for `IsBlockMSRD`. -/
@[simp]
theorem isBlockMSRD_iff (ℓ μ r : ℕ)
    (C : TauCeti.LinearCode L ((Fin ℓ × Fin μ) × Fin r)) :
    IsBlockMSRD K L ℓ μ r C ↔
      AttainsSingletonBound (blockSumRankWeight K L ℓ μ r) C := by rfl

/-- A code in $L^{((\mathrm{Fin}\,\ell \times \mathrm{Fin}\,\mu) \times \mathrm{Fin}\,r) \oplus
\mathrm{Fin}\,t}$ is MSRD for the extended sum-rank metric $d_e = d_{SR} + d_H$ (`main.tex:327`). -/
def IsBlockExtendedMSRD [DecidableEq L] (ℓ μ r t : ℕ)
    (C : TauCeti.LinearCode L (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin t)) : Prop :=
  AttainsSingletonBound (extWeight (blockSumRankWeight K L ℓ μ r)) C

/-- Definition equation for `IsBlockExtendedMSRD`. -/
@[simp]
theorem isBlockExtendedMSRD_iff [DecidableEq L] (ℓ μ r t : ℕ)
    (C : TauCeti.LinearCode L (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin t)) :
    IsBlockExtendedMSRD K L ℓ μ r t C ↔
      AttainsSingletonBound (extWeight (blockSumRankWeight K L ℓ μ r)) C := by rfl

/-- The rank-extended sum-rank weight $\mathrm{wt}_e(c, c_{n+1}, c_{n+2}) = \mathrm{wt}_{SR}(c) +
\mathrm{wt}_R(c_{n+1}, c_{n+2})$ of Section 6 (`main.tex:433`). -/
def rankExtWeight (ℓ μ r : ℕ) (c : ((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2 → L) : ℕ :=
  sumTwoWeights (blockSumRankWeight K L ℓ μ r) (RankMetric.rankWeight K L) c

/-- Definition equation for `rankExtWeight`. -/
@[simp]
theorem rankExtWeight_apply (ℓ μ r : ℕ) (c : ((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2 → L) :
    rankExtWeight K L ℓ μ r c =
      blockSumRankWeight K L ℓ μ r (c ∘ Sum.inl) + RankMetric.rankWeight K L (c ∘ Sum.inr) := by
  rfl

/-- `RankMetric.rankWeight K L` is a weight function. -/
private theorem isWeightFn_rankWeight :
    IsWeightFn (RankMetric.rankWeight K L : (Fin 2 → L) → ℕ) :=
  ⟨RankMetric.rankWeight_eq_zero_iff K L,
    fun _ _ ha ↦ RankMetric.rankWeight_smul_of_ne_zero K L ha _,
    RankMetric.rankWeight_add_le K L⟩

/-- `rankExtWeight` is a weight function (`main.tex:433`). -/
theorem isWeightFn_rankExtWeight (ℓ μ r : ℕ) :
    IsWeightFn (rankExtWeight K L ℓ μ r) :=
  isWeightFn_sumTwoWeights (isWeightFn_blockSumRankWeight K L ℓ μ r) (isWeightFn_rankWeight K L)

/-- `rankExtWeight` satisfies the Singleton bound (`main.tex:127-128, 433`). -/
theorem satisfiesSingletonBound_rankExtWeight [Fintype L] (ℓ μ r : ℕ) :
    SatisfiesSingletonBound (rankExtWeight K L ℓ μ r) := by
  classical
  exact satisfiesSingletonBound_sumTwoWeights (isWeightFn_blockSumRankWeight K L ℓ μ r)
    (isWeightFn_rankWeight K L) (satisfiesSingletonBound_blockSumRankWeight K L ℓ μ r)
    (satisfiesSingletonBound_of_le_hammingNorm (rankWeight_le_hammingNorm K L))

/-- `rankExtWeight` satisfies the linear Singleton bound over an arbitrary extension `L / K`
(`main.tex:127-128, 433`). -/
theorem satisfiesLinearSingletonBound_rankExtWeight (ℓ μ r : ℕ) :
    SatisfiesLinearSingletonBound (rankExtWeight K L ℓ μ r) := by
  classical
  exact satisfiesLinearSingletonBound_sumTwoWeights (isWeightFn_blockSumRankWeight K L ℓ μ r)
    (isWeightFn_rankWeight K L) (satisfiesLinearSingletonBound_blockSumRankWeight K L ℓ μ r)
    (satisfiesLinearSingletonBound_of_le_hammingNorm (rankWeight_le_hammingNorm K L))

/-- A code in $L^{((\mathrm{Fin}\,\ell \times \mathrm{Fin}\,\mu) \times \mathrm{Fin}\,r) \oplus
\mathrm{Fin}\,2}$ is MSRD for the rank-extended sum-rank metric `rankExtWeight`
(`main.tex:433-439`). -/
def IsRankExtendedMSRD (ℓ μ r : ℕ)
    (C : TauCeti.LinearCode L (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2)) : Prop :=
  AttainsSingletonBound (rankExtWeight K L ℓ μ r) C

/-- Definition equation for `IsRankExtendedMSRD`. -/
@[simp]
theorem isRankExtendedMSRD_iff (ℓ μ r : ℕ)
    (C : TauCeti.LinearCode L (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2)) :
    IsRankExtendedMSRD K L ℓ μ r C ↔
      AttainsSingletonBound (rankExtWeight K L ℓ μ r) C := by rfl

/-- The $2 \times (n + 2)$ generator matrix $G_e$ of Proposition 10 (`main.tex:435-438`), extending
$M_2(\mathbf{a}, \boldsymbol\beta)$ with the $2 \times 2$ block
$\begin{pmatrix} a_0 & c_0 \\ b_0 & d_0 \end{pmatrix}$. -/
def rankDoublyExtendedMatrix [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L) :
    Matrix (Fin 2) (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2) L :=
  Matrix.of fun s col ↦
    match col with
    | Sum.inl p => extendedMooreMatrix K L 2 a β s p
    | Sum.inr 0 => if (s : ℕ) = 0 then a₀ else b₀
    | Sum.inr 1 => if (s : ℕ) = 0 then c₀ else d₀

omit [Field K] [Algebra K L] in
/-- Left-block entry of `rankDoublyExtendedMatrix`. -/
@[simp]
theorem rankDoublyExtendedMatrix_inl [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L)
    (s : Fin 2) (p : (Fin ℓ × Fin μ) × Fin r) :
    rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀ s (Sum.inl p) =
      extendedMooreMatrix K L 2 a β s p := by rfl

omit [Field K] [Algebra K L] in
/-- First extension column of `rankDoublyExtendedMatrix`. -/
@[simp]
theorem rankDoublyExtendedMatrix_inr_zero [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L) (s : Fin 2) :
    rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀ s (Sum.inr 0) =
      if (s : ℕ) = 0 then a₀ else b₀ := by rfl

omit [Field K] [Algebra K L] in
/-- Second extension column of `rankDoublyExtendedMatrix`. -/
@[simp]
theorem rankDoublyExtendedMatrix_inr_one [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L) (s : Fin 2) :
    rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀ s (Sum.inr 1) =
      if (s : ℕ) = 0 then c₀ else d₀ := by rfl

/-- The $2$-dimensional code $\mathcal{C}_e$ generated by `rankDoublyExtendedMatrix`
(`main.tex:434-438`). -/
def rankDoublyExtendedCode [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L) :
    TauCeti.LinearCode L (((Fin ℓ × Fin μ) × Fin r) ⊕ Fin 2) :=
  (rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀).generatedBy

omit [Field K] [Algebra K L] in
/-- Definition equation for `rankDoublyExtendedCode`. -/
theorem rankDoublyExtendedCode_def [Fintype K] {ℓ μ r : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (a₀ b₀ c₀ d₀ : L) :
    rankDoublyExtendedCode K L a β a₀ b₀ c₀ d₀ =
      (rankDoublyExtendedMatrix K L a β a₀ b₀ c₀ d₀).generatedBy := by rfl

/-- A linear code $\mathcal{C} \le F^\iota$ is a one-weight code (constant-weight code) for `wt`
if $\mathcal{C} \neq \{0\}$ and every nonzero codeword $c \in \mathcal{C} \setminus \{0\}$ has the
same weight $\mathrm{wt}(c) = d(\mathcal{C})$ (`main.tex:486`). -/
def IsOneWeightCode {F ι : Type*} [Field F] (wt : (ι → F) → ℕ)
    (C : TauCeti.LinearCode F ι) : Prop :=
  C ≠ ⊥ ∧ ∀ c ∈ C, c ≠ 0 → wt c = minWeight wt C

/-- Definition equation for `IsOneWeightCode`. -/
@[simp]
theorem isOneWeightCode_iff {F ι : Type*} [Field F] (wt : (ι → F) → ℕ)
    (C : TauCeti.LinearCode F ι) :
    IsOneWeightCode wt C ↔ C ≠ ⊥ ∧ ∀ c ∈ C, c ≠ 0 → wt c = minWeight wt C := by rfl

/-- Equivalent characterization: a nonzero linear code is a one-weight code if and only if all of
its nonzero codewords have equal weight (`main.tex:486`). -/
theorem isOneWeightCode_iff_forall_eq {F ι : Type*} [Field F] (wt : (ι → F) → ℕ)
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    IsOneWeightCode wt C ↔ ∀ c₁ ∈ C, c₁ ≠ 0 → ∀ c₂ ∈ C, c₂ ≠ 0 → wt c₁ = wt c₂ := by
  constructor
  · rintro ⟨_, h⟩ c₁ hc₁ hc₁0 c₂ hc₂ hc₂0; rw [h c₁ hc₁ hc₁0, h c₂ hc₂ hc₂0]
  · intro h; refine ⟨hC, fun c hc hc0 ↦ ?_⟩
    obtain ⟨c₀, hc₀, hc₀0, hwt₀⟩ := exists_mem_ne_zero_wt_eq_minWeight wt hC
    rw [← hwt₀]; exact h c hc hc0 c₀ hc₀ hc₀0

end SumRankAndMoore

end Papers.arxiv_2212_05528

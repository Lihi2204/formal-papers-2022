module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, "Doubly and triply
   extended MSRD codes", arXiv:2212.05528 (v1), https://arxiv.org/abs/2212.05528. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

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
   - `SatisfiesSingletonBound`, `AttainsSingletonBound`, `AttainsSingletonBoundOrBot`: the
     Singleton bound $d(\mathcal{C}) \le n - k + 1$ and codes attaining equality.
   - `satisfiesSingletonBound_of_le_hammingNorm`: any metric given by a weight upper-bounded by the
     Hamming weight satisfies the Singleton bound (`main.tex:123`).
   - `sumWeight`, `extWeight`, `isWeightFn_sumWeight`, `satisfiesSingletonBound_sumTwoWeights`,
     `isWeightFn_extWeight`, `satisfiesSingletonBound_extWeight`: sums of weights and Hamming
     extensions satisfy the weight axioms and the Singleton bound (`main.tex:125-128`, `155`).
2. **Sum-rank metric, extended Moore matrices, and one-weight codes (§4–§7)**:
   - `sumRankWeight`, `blockSumRankWeight`, `IsMSRD`, `IsBlockMSRD`, `IsExtendedMSRD`,
     `IsBlockExtendedMSRD`: sum-rank weight on $\mathbb{F}_{q^m}^{g r}$ over $\mathbb{F}_q$ for
     length partition $(g, r)$ and the MSRD property (`main.tex:234-236`).
   - `fieldNorm`, `qGeomSum`, `extendedMooreMatrix`, `extendedMooreCode`: Definition 1
     (`\label{def moore matrix extended}`, `main.tex:240-252`).
   - `blockSubspace`, `MooreMSRDConditions`: the $\mathbb{F}_q$-subspaces $\mathcal{H}_i$ and
     Conditions 1 and 2 of Theorem 2 (`\label{th extended moore matrix is msrd sufficient}`,
     `main.tex:256-269`).
   - `shiftedMooreMatrix`, `shiftedMooreCode`: shifted extended Moore matrices
     $M'_k(\mathbf{a}, \boldsymbol\beta)$ and codes $\mathcal{D}_k(\mathbf{a}, \boldsymbol\beta)$
     (`main.tex:273-282`).
   - `doublyExtendedMooreMatrix`, `doublyExtendedMooreCode`: Definition 2 (`main.tex:309-321`).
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

/-- A weight function `wt` on $F^\iota$ satisfies the Singleton bound for linear codes
(`main.tex:118-123`) if $d(\mathcal{C}) \le |\iota| - \dim_F(\mathcal{C}) + 1$ (equivalently
$\dim_F(\mathcal{C}) + d(\mathcal{C}) \le |\iota| + 1$) for every nonzero linear code
$\mathcal{C} \le F^\iota$. -/
def SatisfiesSingletonBound [Fintype ι] (wt : (ι → F) → ℕ) : Prop :=
  ∀ C : TauCeti.LinearCode F ι, C ≠ ⊥ →
    Module.finrank F C + minWeight wt C ≤ Fintype.card ι + 1

/-- Definition equation for `SatisfiesSingletonBound`. -/
theorem satisfiesSingletonBound_iff [Fintype ι] (wt : (ι → F) → ℕ) :
    SatisfiesSingletonBound wt ↔
      ∀ C : TauCeti.LinearCode F ι, C ≠ ⊥ →
        Module.finrank F C + minWeight wt C ≤ Fintype.card ι + 1 := by rfl

/-- Under `SatisfiesSingletonBound`, `minWeight wt C ≤ card ι - finrank F C + 1`
(`main.tex:120`). -/
theorem SatisfiesSingletonBound.minWeight_le [Fintype ι] {wt : (ι → F) → ℕ}
    (h : SatisfiesSingletonBound wt) {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    minWeight wt C ≤ Fintype.card ι - Module.finrank F C + 1 := by
  have hle := h C hC
  have hdim : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using C.finrank_le
  omega

/-- Under `SatisfiesSingletonBound`, `subcodeDist wt C ≤ card ι - finrank F C + 1` holds for all
linear codes $\mathcal{C} \le F^\iota$ (including $\mathcal{C} = \bot$). -/
theorem SatisfiesSingletonBound.subcodeDist_le [Fintype ι] {wt : (ι → F) → ℕ}
    (h : SatisfiesSingletonBound wt) (C : TauCeti.LinearCode F ι) :
    subcodeDist wt C ≤ Fintype.card ι - Module.finrank F C + 1 := by
  by_cases hC : C = ⊥
  · subst hC
    simp
  · rw [subcodeDist_of_ne_bot wt hC]
    exact h.minWeight_le hC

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

/-- Any metric given by a weight upper-bounded by the Hamming weight satisfies the Singleton bound
(`main.tex:123`). -/
theorem satisfiesSingletonBound_of_le_hammingNorm [Fintype ι] [DecidableEq F]
    {wt : (ι → F) → ℕ} (hle : ∀ c : ι → F, wt c ≤ hammingNorm c) :
    SatisfiesSingletonBound wt := by
  intro C hC
  obtain ⟨c, hc, hc0, hwt_c⟩ := exists_mem_ne_zero_wt_eq_minWeight hammingNorm hC
  have hmin : minWeight wt C ≤ minWeight hammingNorm C := by
    rw [← hwt_c]
    exact (minWeight_le hc hc0).trans (hle c)
  rw [minWeight_hammingNorm_eq_hammingMinDist] at hmin
  exact (Nat.add_le_add_left hmin _).trans (TauCeti.finrank_add_hammingMinDist_le_card_add_one hC)

/-- The Hamming weight satisfies the Singleton bound (`main.tex:123`). -/
theorem satisfiesSingletonBound_hammingNorm [Fintype ι] [DecidableEq F] :
    SatisfiesSingletonBound (hammingNorm : (ι → F) → ℕ) :=
  satisfiesSingletonBound_of_le_hammingNorm fun _ ↦ le_rfl

/-! ### Sums of Weights and Extended Metrics (`main.tex:125-129, 155`) -/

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
    constructor
    · rintro ⟨hL, hR⟩
      ext (i | j)
      · exact congrFun hL i
      · exact congrFun hR j
    · rintro rfl
      exact ⟨rfl, rfl⟩
  smul_of_ne_zero a c ha := by
    change wt₁ (a • (c ∘ Sum.inl)) + wt₂ (a • (c ∘ Sum.inr)) =
      wt₁ (c ∘ Sum.inl) + wt₂ (c ∘ Sum.inr)
    rw [h₁.smul_of_ne_zero a _ ha, h₂.smul_of_ne_zero a _ ha]
  add_le c d := by
    change wt₁ ((c ∘ Sum.inl) + (d ∘ Sum.inl)) + wt₂ ((c ∘ Sum.inr) + (d ∘ Sum.inr)) ≤
      (wt₁ (c ∘ Sum.inl) + wt₂ (c ∘ Sum.inr)) + (wt₁ (d ∘ Sum.inl) + wt₂ (d ∘ Sum.inr))
    have hL := h₁.add_le (c ∘ Sum.inl) (d ∘ Sum.inl)
    have hR := h₂.add_le (c ∘ Sum.inr) (d ∘ Sum.inr)
    omega

/-- The sum of two weights that satisfy the Singleton bound also satisfies the Singleton bound
(`main.tex:127-128`). -/
theorem satisfiesSingletonBound_sumTwoWeights {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {wt₁ : (ι₁ → F) → ℕ} {wt₂ : (ι₂ → F) → ℕ}
    (hw₁ : IsWeightFn wt₁) (hw₂ : IsWeightFn wt₂)
    (hs₁ : SatisfiesSingletonBound wt₁) (hs₂ : SatisfiesSingletonBound wt₂) :
    SatisfiesSingletonBound (sumTwoWeights wt₁ wt₂) := by
  intro C hC
  let proj₁ : (ι₁ ⊕ ι₂ → F) →ₗ[F] (ι₁ → F) :=
    { toFun := fun c ↦ c ∘ Sum.inl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let proj₂ : (ι₁ ⊕ ι₂ → F) →ₗ[F] (ι₂ → F) :=
    { toFun := fun c ↦ c ∘ Sum.inr
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let res₁ : C →ₗ[F] (ι₁ → F) := proj₁.comp C.subtype
  let K₁ : Submodule F C := LinearMap.ker res₁
  have hrn : Module.finrank F (LinearMap.range res₁) + Module.finrank F K₁ =
      Module.finrank F C :=
    LinearMap.finrank_range_add_finrank_ker res₁
  by_cases hK₁ : K₁ = ⊥
  · have hC₁_ne : LinearMap.range res₁ ≠ ⊥ := by
      intro hbot
      have hker_top : K₁ = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.range_eq_bot.mp hbot)
      obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff C).mp hC
      have hcK : (⟨c, hc⟩ : C) ∈ K₁ := hker_top.symm ▸ Submodule.mem_top
      rw [hK₁, Submodule.mem_bot] at hcK
      exact hc0 (congrArg Subtype.val hcK)
    obtain ⟨x₁, hx₁_mem, hx₁_ne, hwt_x₁⟩ :=
      exists_mem_ne_zero_wt_eq_minWeight wt₁ hC₁_ne
    rcases hx₁_mem with ⟨⟨c, hc⟩, rfl⟩
    have hc0 : c ≠ 0 := fun h0 ↦ hx₁_ne (by simp [res₁, proj₁, h0])
    have hmin_le : minWeight (sumTwoWeights wt₁ wt₂) C ≤ wt₁ (c ∘ Sum.inl) + wt₂ (c ∘ Sum.inr) :=
      minWeight_le hc hc0
    have h₂_le : wt₂ (c ∘ Sum.inr) ≤ Fintype.card ι₂ := by
      by_cases hc₂ : c ∘ Sum.inr = 0
      · simp [hc₂, hw₂.map_zero]
      · have hspan_ne : Submodule.span F ({c ∘ Sum.inr} : Set (ι₂ → F)) ≠ ⊥ := by
          simp [hc₂]
        have hs₂_span := hs₂ (Submodule.span F ({c ∘ Sum.inr} : Set (ι₂ → F))) hspan_ne
        have hfin_span : Module.finrank F (Submodule.span F ({c ∘ Sum.inr} : Set (ι₂ → F))) = 1 :=
          finrank_span_singleton hc₂
        have hmin_span : minWeight wt₂ (Submodule.span F ({c ∘ Sum.inr} : Set (ι₂ → F))) ≤
            wt₂ (c ∘ Sum.inr) :=
          minWeight_le (Submodule.mem_span_singleton_self _) hc₂
        have hle_wt₂ : minWeight wt₂ (Submodule.span F ({c ∘ Sum.inr} : Set (ι₂ → F))) =
            wt₂ (c ∘ Sum.inr) := by
          refine le_antisymm hmin_span ((le_minWeight_iff hspan_ne).mpr fun y hy hy0 ↦ ?_)
          rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
          have ha : a ≠ 0 := fun ha0 ↦ hy0 (by simp [ha0])
          rw [hw₂.smul_of_ne_zero a _ ha]
        omega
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
      apply Subtype.ext
      apply Subtype.ext
      funext k
      rcases k with i | j
      · exact (congrFun hx₁ i).trans (congrFun hy₁ i).symm
      · exact congrFun huv j
    have hC₂_finrank : Module.finrank F C₂ = Module.finrank F K₁ :=
      LinearMap.finrank_range_of_inj hinj
    have hC₂_ne : C₂ ≠ ⊥ := by
      obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff K₁).mp hK₁
      intro hbot
      have hv0 : (⟨v, hv_mem⟩ : K₁) = 0 := by
        apply hinj
        rw [map_zero]
        have hmem : res₂ ⟨v, hv_mem⟩ ∈ C₂ := LinearMap.mem_range_self res₂ ⟨v, hv_mem⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      exact hv_ne (congrArg Subtype.val hv0)
    obtain ⟨x₂, hx₂_mem, hx₂_ne, hwt_x₂⟩ := exists_mem_ne_zero_wt_eq_minWeight wt₂ hC₂_ne
    rcases hx₂_mem with ⟨⟨⟨c, hc⟩, hcK⟩, rfl⟩
    have hc₁ : c ∘ Sum.inl = 0 := LinearMap.mem_ker.mp hcK
    have hc0 : c ≠ 0 := fun h0 ↦ hx₂_ne (by simp [res₂, proj₂, h0])
    have hmin_le : minWeight (sumTwoWeights wt₁ wt₂) C ≤ minWeight wt₂ C₂ := by
      refine (minWeight_le hc hc0).trans ?_
      rw [sumTwoWeights_apply, hc₁, hw₁.map_zero, zero_add]
      exact hwt_x₂.le
    have hs₂_C₂ := hs₂ C₂ hC₂_ne
    have hrange_le : Module.finrank F (LinearMap.range res₁) ≤ Fintype.card ι₁ := by
      simpa [Module.finrank_fintype_fun_eq_card] using (LinearMap.range res₁).finrank_le
    rw [Fintype.card_sum]
    omega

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
    · intro h
      ext ⟨i, j⟩
      exact congrFun (((hwt i).eq_zero_iff _).mp (h i)) j
    · rintro rfl i
      exact (hwt i).map_zero
  smul_of_ne_zero a c ha := by
    simp only [sumWeight_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hwt i).smul_of_ne_zero a (fun j ↦ c ⟨i, j⟩) ha
  add_le c d := by
    simp only [sumWeight_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hwt i).add_le (fun j ↦ c ⟨i, j⟩) (fun j ↦ d ⟨i, j⟩)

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
theorem satisfiesSingletonBound_extWeight [Fintype ι] [DecidableEq F] {t : ℕ}
    {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt) (hs : SatisfiesSingletonBound wt) :
    SatisfiesSingletonBound (extWeight (t := t) wt) :=
  satisfiesSingletonBound_sumTwoWeights hwt isWeightFn_hammingNorm hs
    satisfiesSingletonBound_hammingNorm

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
    · rw [hj]
      exact Submodule.zero_mem (Submodule.span K (S : Set L))
    · refine Submodule.subset_span ?_
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
  refine (Submodule.finrank_mono hle).trans ?_
  refine (finrank_span_le_card (R := K) (S : Set L)).trans ?_
  rw [Finset.toFinset_coe]
  exact Finset.card_image_le

/-- The sum-rank weight is bounded above by the Hamming weight (`main.tex:123`). -/
theorem sumRankWeight_le_hammingNorm [DecidableEq L] (g r : ℕ) (c : Fin g × Fin r → L) :
    sumRankWeight K L g r c ≤ hammingNorm c := by
  calc
    sumRankWeight K L g r c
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
    constructor
    · intro h
      ext ⟨i, j⟩
      exact congrFun (h i) j
    · rintro rfl _
      rfl
  smul_of_ne_zero a c ha := by
    simp only [sumRankWeight_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact RankMetric.rankWeight_smul_of_ne_zero K L ha (fun j ↦ c (i, j))
  add_le c d := by
    simp only [sumRankWeight_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      RankMetric.rankWeight_add_le K L (fun j ↦ c (i, j)) (fun j ↦ d (i, j))

/-- The sum-rank metric satisfies the Singleton bound (`main.tex:123`). -/
theorem satisfiesSingletonBound_sumRankWeight (g r : ℕ) :
    SatisfiesSingletonBound (sumRankWeight K L g r) := by
  classical
  exact satisfiesSingletonBound_of_le_hammingNorm (sumRankWeight_le_hammingNorm K L g r)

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
Definition 1 (`\label{def moore matrix extended}`, `main.tex:241-250`). -/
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
r)}$ of Definition 1 (`\label{def moore matrix extended}`, `main.tex:240-252`), with block rows
indexed by $s \in \mathrm{Fin}\,k$ and columns indexed by $((i, u), v) \in (\mathrm{Fin}\,\ell
\times \mathrm{Fin}\,\mu) \times \mathrm{Fin}\,r$. -/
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
\rangle_K \le L$ from Equation (2) (`\label{eq subspace from h-lin indep}`, `main.tex:259-260`). -/
def blockSubspace {μ r : ℕ} (β : Fin μ × Fin r → L) (u : Fin μ) : Submodule K L :=
  Submodule.span K (Set.range fun v : Fin r ↦ β (u, v))

/-- Definition equation for `blockSubspace`. -/
theorem blockSubspace_def {μ r : ℕ} (β : Fin μ × Fin r → L) (u : Fin μ) :
    blockSubspace K L β u = Submodule.span K (Set.range fun v : Fin r ↦ β (u, v)) := by rfl

/-- Conditions 1 and 2 of Theorem 2 (`\label{th extended moore matrix is msrd sufficient}`,
`main.tex:263-268`):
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

/-- The doubly extended Moore matrix $M^e_k(\mathbf{a}, \boldsymbol\beta)$ of Definition 2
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
  calc
    blockSumRankWeight K L ℓ μ r c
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
    constructor
    · intro h
      ext ⟨p, v⟩
      exact congrFun (h p) v
    · rintro rfl _
      rfl
  smul_of_ne_zero a c ha := by
    simp only [blockSumRankWeight_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact RankMetric.rankWeight_smul_of_ne_zero K L ha (fun v ↦ c (p, v))
  add_le c d := by
    simp only [blockSumRankWeight_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦
      RankMetric.rankWeight_add_le K L (fun v ↦ c (p, v)) (fun v ↦ d (p, v))

/-- `blockSumRankWeight` satisfies the Singleton bound. -/
theorem satisfiesSingletonBound_blockSumRankWeight (ℓ μ r : ℕ) :
    SatisfiesSingletonBound (blockSumRankWeight K L ℓ μ r) := by
  classical
  exact satisfiesSingletonBound_of_le_hammingNorm (blockSumRankWeight_le_hammingNorm K L ℓ μ r)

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

/-- `rankExtWeight` is a weight function (`main.tex:433`). -/
theorem isWeightFn_rankExtWeight (ℓ μ r : ℕ) :
    IsWeightFn (rankExtWeight K L ℓ μ r) :=
  isWeightFn_sumTwoWeights (isWeightFn_blockSumRankWeight K L ℓ μ r)
    { eq_zero_iff := RankMetric.rankWeight_eq_zero_iff K L
      smul_of_ne_zero := fun _ _ ha ↦ RankMetric.rankWeight_smul_of_ne_zero K L ha _
      add_le := RankMetric.rankWeight_add_le K L }

/-- `rankExtWeight` satisfies the Singleton bound (`main.tex:127-128, 433`). -/
theorem satisfiesSingletonBound_rankExtWeight (ℓ μ r : ℕ) :
    SatisfiesSingletonBound (rankExtWeight K L ℓ μ r) := by
  classical
  exact satisfiesSingletonBound_sumTwoWeights (isWeightFn_blockSumRankWeight K L ℓ μ r)
    { eq_zero_iff := RankMetric.rankWeight_eq_zero_iff K L
      smul_of_ne_zero := fun _ _ ha ↦ RankMetric.rankWeight_smul_of_ne_zero K L ha _
      add_le := RankMetric.rankWeight_add_le K L }
    (satisfiesSingletonBound_blockSumRankWeight K L ℓ μ r)
    (satisfiesSingletonBound_of_le_hammingNorm (rankWeight_le_hammingNorm K L))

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

/-- The $2 \times (n + 2)$ generator matrix $G_e$ of Proposition 3
(`\label{prop doubly ext MSRD not MSRD}`, `main.tex:435-438`), extending $M_2(\mathbf{a},
\boldsymbol\beta)$ with the $2 \times 2$ block $\begin{pmatrix} a_0 & c_0 \\ b_0 & d_0
\end{pmatrix}$. -/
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
  · rintro ⟨_, h⟩ c₁ hc₁ hc₁0 c₂ hc₂ hc₂0
    rw [h c₁ hc₁ hc₁0, h c₂ hc₂ hc₂0]
  · intro h
    refine ⟨hC, fun c hc hc0 ↦ ?_⟩
    obtain ⟨c₀, hc₀, hc₀0, hwt₀⟩ := exists_mem_ne_zero_wt_eq_minWeight wt hC
    rw [← hwt₀]
    exact h c hc hc0 c₀ hc₀ hc₀0

end SumRankAndMoore

end Papers.arxiv_2212_05528

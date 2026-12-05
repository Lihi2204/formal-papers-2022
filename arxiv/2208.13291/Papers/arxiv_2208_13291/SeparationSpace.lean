module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "Larger Greedy Sums for
   Reverse Partially Greedy Bases", arXiv:2208.13291, https://arxiv.org/abs/2208.13291. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13291.LorentzNorm

/-!
# Separation Banach Space `SeparationSpace 𝕜` and its Normalized Unconditional Basis

Constructs the separation Banach sequence space `SeparationSpace 𝕜` (`𝕜 ∈ {ℝ, ℂ}`) from Section 4
of Hung Viet Chu, *Larger greedy sums for reverse partially greedy bases* (`arXiv:2208.13291`),
equipped with its completeness instance (`CompleteSpace (SeparationSpace 𝕜)`), its canonical
unit-vector basis `sepBasisVec`, coordinate functionals `sepCoordCLM`, bundled
`BiorthogonalBasis` (`sepBiorthogonalBasis`), `1`-unconditionality, and exact indicator norm
formula.

## Main declarations

- `Papers.arxiv_2208_13291.SeparationSpace`,
  `Papers.arxiv_2208_13291.SeparationSpace.instCompleteSpace`
- `Papers.arxiv_2208_13291.sepBasisVec`, `Papers.arxiv_2208_13291.sepCoordCLM`,
  `Papers.arxiv_2208_13291.sepBiorthogonalBasis`
- `Papers.arxiv_2208_13291.sepBiorthogonalBasis_isUnconditionalWith_one`
- `Papers.arxiv_2208_13291.norm_unsignedIndicatorSum_sepBiorthogonalBasis`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.13291`), Section 4:
completeness of `𝕏`, its `1`-unconditional normalized canonical basis `B`, and the exact
indicator norm formula `‖1_A‖`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set GreedyBasis
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2208_13291

/-! ### The separation Banach space `SeparationSpace 𝕜` -/

section BanachSpace

/-- The separation Banach sequence space `𝕏` over `𝕜 ∈ {ℝ, ℂ}` from Section 4 of
`arXiv:2208.13291`: sequences `x : ℕ → 𝕜` with finite norm `sepENorm x < ⊤`. -/
@[ext]
structure SeparationSpace (𝕜 : Type*) [NormedField 𝕜] where
  /-- The underlying scalar sequence. -/
  toFun : ℕ → 𝕜
  /-- Finiteness of the dyadic/non-dyadic Lorentz norm. -/
  mem_sep : sepENorm toFun < ⊤

instance instCoeFunSeparationSpace {𝕜 : Type*} [NormedField 𝕜] :
    CoeFun (SeparationSpace 𝕜) (fun _ ↦ ℕ → 𝕜) where
  coe := SeparationSpace.toFun

attribute [coe] SeparationSpace.toFun

namespace SeparationSpace

variable {𝕜 : Type*} [RCLike 𝕜]

theorem coe_mk (f : ℕ → 𝕜) (hf : sepENorm f < ⊤) :
    ((⟨f, hf⟩ : SeparationSpace 𝕜) : ℕ → 𝕜) = f := rfl

theorem sepENorm_zero : sepENorm (0 : ℕ → 𝕜) = 0 := by
  simp [sepENorm_def]

theorem sepENorm_neg (x : ℕ → 𝕜) : sepENorm (-x) = sepENorm x := by
  simp [sepENorm_def, lorentzENorm_neg]

theorem sepENorm_smul (c : 𝕜) (x : ℕ → 𝕜) : sepENorm (c • x) = ‖c‖ₑ * sepENorm x := by
  simp [sepENorm_def, lorentzENorm_smul, mul_add]

theorem sepENorm_add_le (x y : ℕ → 𝕜) : sepENorm (x + y) ≤ sepENorm x + sepENorm y := by
  simp only [sepENorm_def]
  calc lorentzENorm uWeight (· ∈ dyadicSet) (x + y) +
        lorentzENorm vWeight (· ∉ dyadicSet) (x + y)
      ≤ (lorentzENorm uWeight (· ∈ dyadicSet) x + lorentzENorm uWeight (· ∈ dyadicSet) y) +
          (lorentzENorm vWeight (· ∉ dyadicSet) x + lorentzENorm vWeight (· ∉ dyadicSet) y) :=
        add_le_add (lorentzENorm_add_le x y) (lorentzENorm_add_le x y)
    _ = _ := by abel

theorem enorm_coord_le_sepENorm (x : ℕ → 𝕜) (n : ℕ) : ‖x n‖ₑ ≤ sepENorm x := by
  rw [sepENorm_def]
  by_cases hn : n ∈ dyadicSet
  · exact (enorm_coord_le_lorentzENorm (𝕜 := 𝕜) uWeight_zero hn).trans le_self_add
  · exact (enorm_coord_le_lorentzENorm (𝕜 := 𝕜) vWeight_zero hn).trans le_add_self

instance instZero : Zero (SeparationSpace 𝕜) :=
  ⟨⟨0, by rw [sepENorm_zero]; exact ENNReal.zero_lt_top⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : SeparationSpace 𝕜) n = 0 := rfl

instance instNeg : Neg (SeparationSpace 𝕜) :=
  ⟨fun x ↦ ⟨-x.toFun, by rw [sepENorm_neg]; exact x.mem_sep⟩⟩

@[simp] theorem neg_apply (x : SeparationSpace 𝕜) (n : ℕ) : (-x) n = -x n := rfl

instance instAdd : Add (SeparationSpace 𝕜) :=
  ⟨fun x y ↦ ⟨x.toFun + y.toFun, lt_of_le_of_lt (sepENorm_add_le x.toFun y.toFun)
    (ENNReal.add_lt_top.mpr ⟨x.mem_sep, y.mem_sep⟩)⟩⟩

@[simp] theorem add_apply (x y : SeparationSpace 𝕜) (n : ℕ) : (x + y) n = x n + y n := rfl

instance instSub : Sub (SeparationSpace 𝕜) := ⟨fun x y ↦ x + -y⟩

@[simp] theorem sub_apply (x y : SeparationSpace 𝕜) (n : ℕ) : (x - y) n = x n - y n :=
  (sub_eq_add_neg (x n) (y n)).symm

instance instSMul : SMul 𝕜 (SeparationSpace 𝕜) :=
  ⟨fun c x ↦ ⟨c • x.toFun, by
    rw [sepENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top x.mem_sep⟩⟩

@[simp] theorem smul_apply (c : 𝕜) (x : SeparationSpace 𝕜) (n : ℕ) : (c • x) n = c * x n := rfl

instance instAddCommGroup : AddCommGroup (SeparationSpace 𝕜) where
  add_assoc x y z := by ext n; exact add_assoc (x n) (y n) (z n)
  zero_add x := by ext n; exact zero_add (x n)
  add_zero x := by ext n; exact add_zero (x n)
  add_comm x y := by ext n; exact add_comm (x n) (y n)
  neg_add_cancel x := by ext n; exact neg_add_cancel (x n)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module 𝕜 (SeparationSpace 𝕜) where
  one_smul x := by ext n; exact one_mul (x n)
  mul_smul a b x := by ext n; exact mul_assoc a b (x n)
  smul_zero a := by ext n; exact mul_zero a
  smul_add a x y := by ext n; exact mul_add a (x n) (y n)
  add_smul a b x := by ext n; exact add_mul a b (x n)
  zero_smul x := by ext n; exact zero_mul (x n)

@[simp] theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SeparationSpace 𝕜)
    (n : ℕ) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

noncomputable instance instNorm : Norm (SeparationSpace 𝕜) :=
  ⟨fun x ↦ (sepENorm x.toFun).toReal⟩

theorem norm_def (x : SeparationSpace 𝕜) : ‖x‖ = (sepENorm x.toFun).toReal := rfl

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SeparationSpace 𝕜) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by rw [norm_def]; change (sepENorm (0 : ℕ → 𝕜)).toReal = 0; simp [sepENorm_zero]
      add_le' := fun x y ↦ by
        rw [norm_def, norm_def, norm_def]
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨x.mem_sep.ne, y.mem_sep.ne⟩)
          (sepENorm_add_le x.toFun y.toFun)).trans_eq
          (ENNReal.toReal_add x.mem_sep.ne y.mem_sep.ne)
      neg' := fun x ↦ by
        rw [norm_def, norm_def]; change (sepENorm (-x.toFun)).toReal = _; rw [sepENorm_neg]
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h0 : sepENorm x.toFun = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right x.mem_sep.ne
        ext n
        have hle : ‖x n‖ₑ ≤ 0 := h0 ▸ enorm_coord_le_sepENorm x.toFun n
        simpa [zero_apply] using le_antisymm hle bot_le }

theorem enorm_eq_sepENorm (x : SeparationSpace 𝕜) : ‖x‖ₑ = sepENorm x.toFun := by
  rw [← ofReal_norm, norm_def]; exact ENNReal.ofReal_toReal x.mem_sep.ne

noncomputable instance instNormedSpace : NormedSpace 𝕜 (SeparationSpace 𝕜) where
  norm_smul_le c x := by
    change (sepENorm (c • x.toFun)).toReal ≤ ‖c‖ * (sepENorm x.toFun).toReal
    rw [sepENorm_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Coordinatewise norm domination implies norm domination in `SeparationSpace 𝕜`. -/
theorem norm_le_of_norm_coord_le {x y : SeparationSpace 𝕜} (h : ∀ n, ‖x n‖ ≤ ‖y n‖) :
    ‖x‖ ≤ ‖y‖ := by
  rw [norm_def, norm_def, sepENorm_def, sepENorm_def]
  refine ENNReal.toReal_mono (sepENorm_def y.toFun ▸ y.mem_sep.ne) (add_le_add ?_ ?_)
  · exact lorentzENorm_mono fun n ↦ by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h n)
  · exact lorentzENorm_mono fun n ↦ by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h n)

/-- Every coordinate is bounded in norm by the space norm: `‖x n‖ ≤ ‖x‖`. -/
theorem coord_norm_le_norm (x : SeparationSpace 𝕜) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := by
  rw [← toReal_eNorm, norm_def]
  exact ENNReal.toReal_mono x.mem_sep.ne (enorm_coord_le_sepENorm x.toFun n)

/-- Completeness of `SeparationSpace 𝕜`: it is a Banach space. -/
instance instCompleteSpace : CompleteSpace (SeparationSpace 𝕜) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord (n : ℕ) : ∃ l : 𝕜, Tendsto (fun a ↦ u a n) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <|
      (show LipschitzWith 1 (fun z : SeparationSpace 𝕜 ↦ z n) from fun x y ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (by simpa using coord_norm_le_norm (x - y) n))
      |>.uniformContinuous.comp_cauchySeq hu
  choose x hx using hcoord
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ A : ℕ, ∀ a ≥ A,
      sepENorm (x - (u a).toFun) ≤ ENNReal.ofReal ε := by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨A, fun a ha ↦ ?_⟩
    refine sepENorm_le_of_tendsto (z := x - (u a).toFun) (y := fun b ↦ (u b).toFun - (u a).toFun)
      (fun n ↦ by simpa only [Pi.sub_apply] using (hx n).sub_const (u a n)) ⟨A, fun b hb ↦ ?_⟩
    calc sepENorm ((u b).toFun - (u a).toFun)
        = sepENorm (u b - u a).toFun := congrArg sepENorm (by ext n; simp [sub_apply])
      _ = ‖u b - u a‖ₑ := (enorm_eq_sepENorm (u b - u a)).symm
      _ = ENNReal.ofReal (dist (u b) (u a)) := by rw [← ofReal_norm, dist_eq_norm]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (hA b hb a ha).le
  have hsep_x : sepENorm x < ⊤ := by
    obtain ⟨A, hA⟩ := htail 1 one_pos
    have hx_eq : x = (x - (u A).toFun) + (u A).toFun := by ext n; simp
    rw [hx_eq]
    exact lt_of_le_of_lt (sepENorm_add_le _ _)
      (ENNReal.add_lt_top.mpr
        ⟨lt_of_le_of_lt (hA A le_rfl) (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top), (u A).mem_sep⟩)
  let z : SeparationSpace 𝕜 := ⟨x, hsep_x⟩
  refine ⟨z, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨A, hA⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨A, fun a ha ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have hneg : sepENorm (u a - z).toFun = sepENorm (x - (u a).toFun) := by
    rw [show (u a - z).toFun = -(x - (u a).toFun) by ext n; simp [z]]
    exact sepENorm_neg _
  rw [hneg]
  exact lt_of_le_of_lt
    (by simpa [ENNReal.toReal_ofReal (half_pos hε).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA a ha))
    (half_lt_self hε)

end SeparationSpace

end BanachSpace

/-! ### Normalized `1`-unconditional basis and indicator norm formula -/

section CanonicalBasis

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `n`-th canonical standard basis vector in `SeparationSpace 𝕜`. -/
noncomputable def sepBasisVec (n : ℕ) : SeparationSpace 𝕜 :=
  ⟨Pi.single n (1 : 𝕜), by
    rw [sepENorm_def, lorentzENorm_single uWeight_le_one uWeight_zero,
      lorentzENorm_single vWeight_le_one vWeight_zero]
    by_cases hn : n ∈ dyadicSet <;> simp [hn]⟩

@[simp] theorem sepBasisVec_apply (n m : ℕ) :
    (sepBasisVec n : SeparationSpace 𝕜) m = if m = n then 1 else 0 := by
  change (Pi.single n (1 : 𝕜) : ℕ → 𝕜) m = if m = n then 1 else 0
  rw [Pi.single_apply]

/-- Every canonical basis vector is normalized: `‖sepBasisVec n‖ = 1`. -/
theorem norm_sepBasisVec (n : ℕ) : ‖(sepBasisVec n : SeparationSpace 𝕜)‖ = 1 := by
  rw [SeparationSpace.norm_def]
  change (sepENorm (Pi.single n (1 : 𝕜))).toReal = 1
  rw [sepENorm_def, lorentzENorm_single uWeight_le_one uWeight_zero,
    lorentzENorm_single vWeight_le_one vWeight_zero]
  by_cases hn : n ∈ dyadicSet <;> simp [hn]

/-- The `n`-th continuous coordinate functional on `SeparationSpace 𝕜`. -/
noncomputable def sepCoordCLM (n : ℕ) : SeparationSpace 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change ‖x n‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact SeparationSpace.coord_norm_le_norm x n

@[simp] theorem sepCoordCLM_apply (n : ℕ) (x : SeparationSpace 𝕜) : sepCoordCLM n x = x n := by
  dsimp only [sepCoordCLM]
  exact LinearMap.mkContinuous_apply _ _ _ x

/-- Every coordinate functional is normalized: `‖sepCoordCLM n‖ = 1`. -/
theorem norm_sepCoordCLM (n : ℕ) : ‖(sepCoordCLM n : SeparationSpace 𝕜 →L[𝕜] 𝕜)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [sepCoordCLM_apply, one_mul]
      exact SeparationSpace.coord_norm_le_norm x n
  · have hle := (sepCoordCLM n : SeparationSpace 𝕜 →L[𝕜] 𝕜).le_opNorm (sepBasisVec n)
    have hval : sepCoordCLM n (sepBasisVec n : SeparationSpace 𝕜) = 1 := by simp
    rw [hval, norm_one, norm_sepBasisVec, mul_one] at hle
    exact hle

/-- The linear span of `sepBasisVec` is dense in `SeparationSpace 𝕜`. -/
theorem dense_span_sepBasisVec :
    Dense (Submodule.span 𝕜 (Set.range (sepBasisVec : ℕ → SeparationSpace 𝕜)) :
      Set (SeparationSpace 𝕜)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hx₁ : lorentzENorm uWeight (· ∈ dyadicSet) x.toFun < ⊤ :=
    lt_of_le_of_lt le_self_add (sepENorm_def x.toFun ▸ x.mem_sep)
  have hx₂ : lorentzENorm vWeight (· ∉ dyadicSet) x.toFun < ⊤ :=
    lt_of_le_of_lt le_add_self (sepENorm_def x.toFun ▸ x.mem_sep)
  obtain ⟨N₁, hN₁⟩ := tendsto_lorentzENorm_tail_zero uWeight_nonneg uWeight_antitone
    not_summable_uWeight hx₁ (div_pos hε (by norm_num : (0 : ℝ) < 3))
  obtain ⟨N₂, hN₂⟩ := tendsto_lorentzENorm_tail_zero vWeight_nonneg vWeight_antitone
    not_summable_vWeight hx₂ (div_pos hε (by norm_num : (0 : ℝ) < 3))
  let N : ℕ := max N₁ N₂
  let y : SeparationSpace 𝕜 := ∑ n ∈ Finset.range N, x n • (sepBasisVec n : SeparationSpace 𝕜)
  have hy_span : y ∈ Submodule.span 𝕜 (Set.range (sepBasisVec : ℕ → SeparationSpace 𝕜)) :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hy_apply : ∀ n : ℕ, y n = if n < N then x n else 0 := fun n ↦ by
    dsimp only [y]
    rw [SeparationSpace.finset_sum_apply]
    simp only [SeparationSpace.smul_apply, sepBasisVec_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
  have hbound : sepENorm (y - x).toFun ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
    rw [sepENorm_def]
    refine add_le_add ?_ ?_
    · refine (lorentzENorm_mono fun n ↦ ?_).trans hN₁
      rw [SeparationSpace.sub_apply, hy_apply n]
      by_cases hlt : n < N <;> by_cases hN1 : N₁ ≤ n
      · simp [hlt, hN1]
      · simp [hlt, hN1]
      · simp [hlt, hN1]
      · have hle : N ≤ n := not_lt.mp hlt
        exact False.elim (hN1 ((le_max_left N₁ N₂).trans hle))
    · refine (lorentzENorm_mono fun n ↦ ?_).trans hN₂
      rw [SeparationSpace.sub_apply, hy_apply n]
      by_cases hlt : n < N <;> by_cases hN2 : N₂ ≤ n
      · simp [hlt, hN2]
      · simp [hlt, hN2]
      · simp [hlt, hN2]
      · have hle : N ≤ n := not_lt.mp hlt
        exact False.elim (hN2 ((le_max_right N₁ N₂).trans hle))
  have hdist : dist y x < ε := by
    rw [dist_eq_norm, SeparationSpace.norm_def]
    have hle : sepENorm (y - x).toFun ≤ ENNReal.ofReal (2 * ε / 3) := by
      refine hbound.trans_eq ?_
      rw [← ENNReal.ofReal_add (div_pos hε (by norm_num)).le (div_pos hε (by norm_num)).le]
      congr 1; ring
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    linarith
  exact ⟨y, hdist, hy_span⟩

/-- The canonical normalized biorthogonal basis of `SeparationSpace 𝕜`. -/
noncomputable def sepBiorthogonalBasis : BiorthogonalBasis 𝕜 (SeparationSpace 𝕜) where
  basis := sepBasisVec
  coord := sepCoordCLM
  biorthogonal := fun i j ↦ by simp [sepBasisVec_apply]
  dense_span := dense_span_sepBasisVec
  seminormalized := ⟨1, 1, zero_lt_one,
    fun n ↦ ⟨(norm_sepBasisVec (𝕜 := 𝕜) n).ge, (norm_sepBasisVec (𝕜 := 𝕜) n).le⟩,
    fun n ↦ ⟨(norm_sepCoordCLM (𝕜 := 𝕜) n).ge, (norm_sepCoordCLM (𝕜 := 𝕜) n).le⟩⟩

@[simp] theorem proj_sepBiorthogonalBasis_apply (A : Finset ℕ) (x : SeparationSpace 𝕜)
    (n : ℕ) : ((sepBiorthogonalBasis (𝕜 := 𝕜)).proj A x) n = if n ∈ A then x n else 0 := by
  classical
  rw [BiorthogonalBasis.proj_def, SeparationSpace.finset_sum_apply]
  simp only [sepBiorthogonalBasis, SeparationSpace.smul_apply, sepCoordCLM_apply,
    sepBasisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

@[simp] theorem unsignedIndicatorSum_sepBiorthogonalBasis_apply (A : Finset ℕ) (n : ℕ) :
    ((sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum A) n = if n ∈ A then (1 : 𝕜) else 0 := by
  classical
  rw [BiorthogonalBasis.unsignedIndicatorSum_def, SeparationSpace.finset_sum_apply]
  simp [sepBiorthogonalBasis, sepBasisVec_apply]

/-- The canonical basis of `SeparationSpace 𝕜` is `1`-unconditional (suppression constant `1`). -/
theorem sepBiorthogonalBasis_isUnconditionalWith_one :
    (sepBiorthogonalBasis (𝕜 := 𝕜)).IsUnconditionalWith 1 := by
  refine ((sepBiorthogonalBasis (𝕜 := 𝕜)).isUnconditionalWith_iff 1).mpr ⟨one_pos, fun A x ↦ ?_⟩
  rw [one_mul]
  refine SeparationSpace.norm_le_of_norm_coord_le fun n ↦ ?_
  rw [proj_sepBiorthogonalBasis_apply]
  split_ifs <;> simp [norm_nonneg]

/-- Exact formula for indicator norms `‖1_A‖` in `SeparationSpace 𝕜`. -/
theorem norm_unsignedIndicatorSum_sepBiorthogonalBasis (A : Finset ℕ) :
    ‖(sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum A‖ =
      (∑ k ∈ Finset.range (A.filter (· ∈ dyadicSet)).card, uWeight k) +
      (∑ k ∈ Finset.range (A.filter (· ∉ dyadicSet)).card, vWeight k) := by
  classical
  rw [SeparationSpace.norm_def, sepENorm_def]
  have hfun : ((sepBiorthogonalBasis (𝕜 := 𝕜)).unsignedIndicatorSum A).toFun =
      fun n : ℕ ↦ if n ∈ A then (1 : 𝕜) else 0 := by
    ext n; exact unsignedIndicatorSum_sepBiorthogonalBasis_apply A n
  rw [hfun, lorentzENorm_indicator uWeight_nonneg uWeight_antitone A,
    lorentzENorm_indicator vWeight_nonneg vWeight_antitone A,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ uWeight_nonneg _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ vWeight_nonneg _)]

end CanonicalBasis

end Papers.arxiv_2208_13291

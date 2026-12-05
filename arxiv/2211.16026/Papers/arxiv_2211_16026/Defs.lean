module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibel Ersan,
"A variation of continuity in $n$-normed spaces", arXiv:2211.16026 (v1),
https://arxiv.org/abs/2211.16026. Original paper copyright (c) 2022 Sibel Ersan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Normed.NNormedSpace.Defs

/-!
# Forward Differences, `s`-Quasi-Cauchy Sequences, and `s`-Ward Continuity

Core definitions and calculus for Sibel Ersan, *A variation of continuity in $n$-normed spaces*,
`arXiv:2211.16026v1` (`main.tex`, §§1–2; see
`Papers/arxiv_2211_16026/README.md`): `Papers.arxiv_2211_16026.fwdDiff`,
`Papers.arxiv_2211_16026.IsNNormConvergentTo`, `Papers.arxiv_2211_16026.IsNNormCauchySeq`,
`Papers.arxiv_2211_16026.IsNBanachSpace`, `Papers.arxiv_2211_16026.IsSQuasiCauchy`,
`Papers.arxiv_2211_16026.IsQuasiCauchy`, `Papers.arxiv_2211_16026.IsSWardCompact`,
`Papers.arxiv_2211_16026.IsWardCompact`, `Papers.arxiv_2211_16026.IsSWardContinuousOn`,
`Papers.arxiv_2211_16026.IsWardContinuousOn`,
`Papers.arxiv_2211_16026.IsSWardContinuousSub`, and
`Papers.arxiv_2211_16026.IsImageAuxSWardContinuousOn`.
-/

public section

namespace Papers.arxiv_2211_16026

open scoped Topology
open PaperLib
open NNorm NNormedSpace

/-! ### Step-`s` forward difference -/
/-- Step-`s` forward difference of `x : ℕ → X` at index `k`, given by `x (k + s) - x k`. -/
@[expose]
def fwdDiff {X : Type*} [Sub X] (s : ℕ) (x : ℕ → X) (k : ℕ) : X := x (k + s) - x k
/-- Definitional unfolding of `fwdDiff`. -/
theorem fwdDiff_def {X : Type*} [Sub X] (s : ℕ) (x : ℕ → X) (k : ℕ) :
    fwdDiff s x k = x (k + s) - x k := rfl
/-- Evaluating `fwdDiff s x` at index `k` yields `x (k + s) - x k`. -/
@[simp, grind =]
theorem fwdDiff_apply {X : Type*} [Sub X] (s : ℕ) (x : ℕ → X) (k : ℕ) :
    fwdDiff s x k = x (k + s) - x k := rfl
/-- Step-`1` forward difference of `x` at index `k` is `x (k + 1) - x k`. -/
theorem fwdDiff_one {X : Type*} [Sub X] (x : ℕ → X) (k : ℕ) :
    fwdDiff 1 x k = x (k + 1) - x k := rfl
/-- Step-`0` forward difference of any sequence in an additive group is zero. -/
@[simp]
theorem fwdDiff_zero {X : Type*} [AddGroup X] (x : ℕ → X) : fwdDiff 0 x = 0 := by ext k; simp
/-- Step-`s` forward difference of a constant sequence in an additive group is zero. -/
@[simp]
theorem fwdDiff_const {X : Type*} [AddGroup X] (s : ℕ) (c : X) :
    fwdDiff s (fun _ ↦ c) = 0 := by ext k; simp
/-- Additivity of the step-`s` forward difference in an `AddCommGroup`. -/
theorem fwdDiff_add {X : Type*} [AddCommGroup X] (s : ℕ) (x y : ℕ → X) (k : ℕ) :
    fwdDiff s (x + y) k = fwdDiff s x k + fwdDiff s y k := by simp [add_sub_add_comm]
/-- Subtraction compatibility of the step-`s` forward difference in an `AddCommGroup`. -/
theorem fwdDiff_sub {X : Type*} [AddCommGroup X] (s : ℕ) (x y : ℕ → X) (k : ℕ) :
    fwdDiff s (x - y) k = fwdDiff s x k - fwdDiff s y k := by simp [sub_sub_sub_comm]
/-- Negation compatibility of the step-`s` forward difference in an `AddCommGroup`. -/
theorem fwdDiff_neg {X : Type*} [AddCommGroup X] (s : ℕ) (x : ℕ → X) (k : ℕ) :
    fwdDiff s (-x) k = -fwdDiff s x k := by simp [neg_add_eq_sub]
/-- Telescoping decomposition `fwdDiff s x k = ∑ j ∈ Finset.range s, fwdDiff 1 x (k + j)`. -/
theorem fwdDiff_eq_sum {X : Type*} [AddCommGroup X] (s : ℕ) (x : ℕ → X) (k : ℕ) :
    fwdDiff s x k = ∑ j ∈ Finset.range s, fwdDiff 1 x (k + j) := by
  induction s with | zero => simp | succ s ih =>
    rw [Finset.sum_range_succ, ← ih]; simp [Nat.add_assoc, sub_add_sub_cancel']
/-- Real-scalar homogeneity of the step-`s` forward difference. -/
theorem fwdDiff_smul {X : Type*} [AddCommGroup X] [Module ℝ X] (s : ℕ) (c : ℝ) (x : ℕ → X)
    (k : ℕ) : fwdDiff s (c • x) k = c • fwdDiff s x k := by simp [smul_sub]

/-! ### Sequential convergence, Cauchy sequences, and `n`-Banach spaces -/
private lemma tendsto_atTop_nhds_zero_iff_of_nonneg {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    Filter.Tendsto g Filter.atTop (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, g k < ε := by
  simp [Metric.tendsto_atTop, Real.norm_eq_abs, abs_of_nonneg (hg _)]
/-- Sequential convergence of `x : ℕ → X` to `ζ : X` in an `n`-normed space. -/
def IsNNormConvergentTo (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (x : ℕ → X) (ζ : X) : Prop :=
  ∀ μ : Fin (n - 1) → X, ∀ ε : ℝ, 0 < ε →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, nnorm (n := n) (nnormCons (x k - ζ) μ) < ε
/-- Cauchy property of `x : ℕ → X` in an `n`-normed space. -/
def IsNNormCauchySeq (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (x : ℕ → X) : Prop :=
  ∀ μ : Fin (n - 1) → X, ∀ ε : ℝ, 0 < ε →
    ∃ t₀ : ℕ, ∀ k ≥ t₀, ∀ m ≥ t₀, nnorm (n := n) (nnormCons (x k - x m) μ) < ε
/-- Sequential `n`-Banach completeness: every `n`-norm Cauchy sequence in `X` converges in `X`. -/
def IsNBanachSpace (n : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] : Prop :=
  ∀ x : ℕ → X, IsNNormCauchySeq n x → ∃ ζ : X, IsNNormConvergentTo n x ζ
section SeqConvergence
variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]
/-- Definitional unfolding of `IsNNormConvergentTo`. -/
theorem isNNormConvergentTo_def (x : ℕ → X) (ζ : X) :
    IsNNormConvergentTo n x ζ ↔ ∀ μ : Fin (n - 1) → X, ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, nnorm (n := n) (nnormCons (x k - ζ) μ) < ε := Iff.rfl
/-- Filter-limit characterization of `IsNNormConvergentTo` in every auxiliary seminorm. -/
theorem isNNormConvergentTo_iff_tendsto_nnorm {x : ℕ → X} {ζ : X} :
    IsNNormConvergentTo n x ζ ↔ ∀ μ : Fin (n - 1) → X,
      Filter.Tendsto (fun k ↦ nnorm (n := n) (nnormCons (x k - ζ) μ)) Filter.atTop (𝓝 0) :=
  forall_congr' fun _ ↦ (tendsto_atTop_nhds_zero_iff_of_nonneg fun _ ↦ nnorm_nonneg _).symm
/-- Definitional unfolding of `IsNNormCauchySeq`. -/
theorem isNNormCauchySeq_def (x : ℕ → X) :
    IsNNormCauchySeq n x ↔ ∀ μ : Fin (n - 1) → X, ∀ ε : ℝ, 0 < ε →
      ∃ t₀ : ℕ, ∀ k ≥ t₀, ∀ m ≥ t₀, nnorm (n := n) (nnormCons (x k - x m) μ) < ε := Iff.rfl
/-- Definitional unfolding of `IsNBanachSpace`. -/
theorem isNBanachSpace_def : IsNBanachSpace n X ↔
    ∀ x : ℕ → X, IsNNormCauchySeq n x → ∃ ζ : X, IsNNormConvergentTo n x ζ := Iff.rfl
end SeqConvergence

/-! ### `s`-Quasi-Cauchy and quasi-Cauchy sequences -/
/-- A sequence `x : ℕ → X` is `s`-quasi-Cauchy if `‖Δ_s x_k, μ‖ → 0` for all `μ`. -/
def IsSQuasiCauchy (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) (x : ℕ → X) : Prop :=
  ∀ μ : Fin (n - 1) → X,
    Filter.Tendsto (fun k ↦ nnorm (n := n) (nnormCons (fwdDiff s x k) μ)) Filter.atTop (𝓝 0)
/-- A sequence `x : ℕ → X` is quasi-Cauchy if it is `1`-quasi-Cauchy. -/
abbrev IsQuasiCauchy (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (x : ℕ → X) : Prop :=
  IsSQuasiCauchy n 1 x
section QuasiCauchy
variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]
/-- Definitional unfolding of `IsSQuasiCauchy`. -/
theorem isSQuasiCauchy_def (s : ℕ) (x : ℕ → X) :
    IsSQuasiCauchy n s x ↔ ∀ μ : Fin (n - 1) → X, Filter.Tendsto
      (fun k ↦ nnorm (n := n) (nnormCons (fwdDiff s x k) μ)) Filter.atTop (𝓝 0) := Iff.rfl
/-- `ε`-`k₀` characterization of `IsSQuasiCauchy`. -/
theorem isSQuasiCauchy_iff_eps {s : ℕ} {x : ℕ → X} :
    IsSQuasiCauchy n s x ↔ ∀ μ : Fin (n - 1) → X, ∀ ε : ℝ, 0 < ε →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, nnorm (n := n) (nnormCons (fwdDiff s x k) μ) < ε :=
  forall_congr' fun _ ↦ tendsto_atTop_nhds_zero_iff_of_nonneg fun _ ↦ nnorm_nonneg _
/-- Every sequence in an `n`-normed space is `0`-quasi-Cauchy. -/
@[simp]
theorem isSQuasiCauchy_zero_step (x : ℕ → X) : IsSQuasiCauchy n 0 x := fun _ ↦ by simp
/-- Every constant sequence in an `n`-normed space is `s`-quasi-Cauchy. -/
theorem isSQuasiCauchy_const (s : ℕ) (c : X) : IsSQuasiCauchy n s (fun _ ↦ c) := fun _ ↦ by simp
end QuasiCauchy

/-! ### `s`-Ward compact and ward compact subsets -/
/-- `s`-Ward compactness of `A ⊆ X` via `s`-quasi-Cauchy subsequences. -/
def IsSWardCompact (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) (A : Set X) : Prop :=
  ∀ x : ℕ → X, (∀ k, x k ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsSQuasiCauchy n s (x ∘ φ)
/-- A subset `A ⊆ X` is ward compact if it is `1`-ward compact. -/
abbrev IsWardCompact (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (A : Set X) : Prop :=
  IsSWardCompact n 1 A
section WardCompact
variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]
/-- Definitional unfolding of `IsSWardCompact`. -/
theorem isSWardCompact_def (s : ℕ) (A : Set X) :
    IsSWardCompact n s A ↔ ∀ x : ℕ → X, (∀ k, x k ∈ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsSQuasiCauchy n s (x ∘ φ) := Iff.rfl
/-- The empty subset of an `n`-normed space is `s`-ward compact. -/
@[simp]
theorem isSWardCompact_empty (s : ℕ) : IsSWardCompact n s (∅ : Set X) :=
  fun _ hx ↦ False.elim (hx 0)
/-- Every singleton `{a}` in an `n`-normed space is `s`-ward compact. -/
theorem isSWardCompact_singleton (s : ℕ) (a : X) : IsSWardCompact n s ({a} : Set X) := by
  refine fun x hx ↦ ⟨id, strictMono_id, ?_⟩
  rw [show x ∘ id = fun _ ↦ a from funext fun k ↦ Set.mem_singleton_iff.mp (hx k)]
  exact isSQuasiCauchy_const s a
end WardCompact

/-! ### `s`-Ward continuous and ward continuous functions -/
/-- `s`-Ward continuity of `f : X → X` on `A ⊆ X` via `s`-quasi-Cauchy sequences. -/
def IsSWardContinuousOn (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) (f : X → X) (A : Set X) : Prop :=
  ∀ x : ℕ → X, (∀ k, x k ∈ A) → IsSQuasiCauchy n s x → IsSQuasiCauchy n s (f ∘ x)
/-- A map `f : X → X` is ward continuous on `A` if it is `1`-ward continuous on `A`. -/
abbrev IsWardContinuousOn (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (f : X → X) (A : Set X) : Prop :=
  IsSWardContinuousOn n 1 f A
/-- Domain-intrinsic `s`-ward continuity for a map `g : ↥A → X` defined directly on `↥A`. -/
def IsSWardContinuousSub (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) {A : Set X} (g : ↥A → X) : Prop :=
  ∀ x : ℕ → ↥A, IsSQuasiCauchy n s (fun k ↦ (x k : X)) → IsSQuasiCauchy n s (fun k ↦ g (x k))
/-- Domain-intrinsic ward continuity (`1`-ward continuity) for a map `g : ↥A → X`. -/
abbrev IsWardContinuousSub (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X]
    [IsUniformAddGroup X] [NNormedSpace n X] {A : Set X} (g : ↥A → X) : Prop :=
  IsSWardContinuousSub n 1 g
/-- Auxiliary-image variant of `s`-ward continuity on `A` with `f (μ i)` in the auxiliary slots. -/
def IsImageAuxSWardContinuousOn (n : ℕ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) (f : X → X) (A : Set X) :
    Prop :=
  ∀ x : ℕ → X, (∀ k, x k ∈ A) → IsSQuasiCauchy n s x → ∀ μ : Fin (n - 1) → X,
    Filter.Tendsto (fun k ↦ nnorm (n := n) (nnormCons (fwdDiff s (f ∘ x) k) (fun i ↦ f (μ i))))
      Filter.atTop (𝓝 0)
section WardContinuous
variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]
/-- Definitional unfolding of `IsSWardContinuousOn`. -/
theorem isSWardContinuousOn_def (s : ℕ) (f : X → X) (A : Set X) :
    IsSWardContinuousOn n s f A ↔
      ∀ x : ℕ → X, (∀ k, x k ∈ A) → IsSQuasiCauchy n s x → IsSQuasiCauchy n s (f ∘ x) := Iff.rfl
/-- Explicit `nnorm`-limit characterization of `IsSWardContinuousOn`. -/
theorem isSWardContinuousOn_iff_nnorm {s : ℕ} {f : X → X} {A : Set X} :
    IsSWardContinuousOn n s f A ↔ ∀ x : ℕ → X, (∀ k, x k ∈ A) → IsSQuasiCauchy n s x →
      ∀ ν : Fin (n - 1) → X, Filter.Tendsto
        (fun k ↦ nnorm (n := n) (nnormCons (fwdDiff s (f ∘ x) k) ν)) Filter.atTop (𝓝 0) := Iff.rfl
/-- Every self-map `f : X → X` is `0`-ward continuous on any subset `A : Set X`. -/
theorem isSWardContinuousOn_zero_step (f : X → X) (A : Set X) : IsSWardContinuousOn n 0 f A :=
  fun _ _ _ ↦ isSQuasiCauchy_zero_step _
/-- The identity map on `X` is `s`-ward continuous on any `A : Set X`. -/
theorem isSWardContinuousOn_id (s : ℕ) (A : Set X) : IsSWardContinuousOn n s (id : X → X) A :=
  fun _ _ hx ↦ hx
/-- Every constant self-map on `X` is `s`-ward continuous on any `A : Set X`. -/
theorem isSWardContinuousOn_const (s : ℕ) (c : X) (A : Set X) :
    IsSWardContinuousOn n s (fun _ ↦ c) A := fun _ _ _ ↦ isSQuasiCauchy_const s c
/-- Monotonicity of `IsSWardContinuousOn` under shrinking `B ⊆ A`. -/
theorem IsSWardContinuousOn.mono {s : ℕ} {f : X → X} {A B : Set X}
    (hf : IsSWardContinuousOn n s f A) (hBA : B ⊆ A) : IsSWardContinuousOn n s f B :=
  fun x hxB hqc ↦ hf x (fun k ↦ hBA (hxB k)) hqc
/-- Definitional unfolding of `IsSWardContinuousSub`. -/
theorem isSWardContinuousSub_def (s : ℕ) {A : Set X} (g : ↥A → X) :
    IsSWardContinuousSub n s g ↔ ∀ x : ℕ → ↥A,
      IsSQuasiCauchy n s (fun k ↦ (x k : X)) → IsSQuasiCauchy n s (fun k ↦ g (x k)) := Iff.rfl
/-- Restricting `f : X → X` to `↥A` is `s`-ward continuous iff `f` is `s`-ward continuous on `A`. -/
@[simp, grind =]
theorem isSWardContinuousSub_restrict {s : ℕ} {f : X → X} {A : Set X} :
    IsSWardContinuousSub n s (A.domRestrict f) ↔ IsSWardContinuousOn n s f A := by
  rw [isSWardContinuousSub_def, isSWardContinuousOn_def]
  exact ⟨fun hg x hxA hqc ↦ hg (fun k ↦ ⟨x k, hxA k⟩) hqc,
    fun hf x hqc ↦ hf (fun k ↦ (x k : X)) (fun k ↦ (x k).2) hqc⟩
/-- Definitional unfolding of `IsImageAuxSWardContinuousOn`. -/
theorem isImageAuxSWardContinuousOn_def (s : ℕ) (f : X → X) (A : Set X) :
    IsImageAuxSWardContinuousOn n s f A ↔ ∀ x : ℕ → X, (∀ k, x k ∈ A) → IsSQuasiCauchy n s x →
      ∀ μ : Fin (n - 1) → X, Filter.Tendsto
        (fun k ↦ nnorm (n := n) (nnormCons (fwdDiff s (f ∘ x) k) (fun i ↦ f (μ i))))
        Filter.atTop (𝓝 0) := Iff.rfl
/-- Every `s`-ward continuous map on `A` satisfies `IsImageAuxSWardContinuousOn`. -/
theorem IsSWardContinuousOn.isImageAuxSWardContinuousOn {s : ℕ} {f : X → X} {A : Set X}
    (hf : IsSWardContinuousOn n s f A) : IsImageAuxSWardContinuousOn n s f A :=
  fun x hxA hqc μ ↦ hf x hxA hqc fun i ↦ f (μ i)
end WardContinuous

end Papers.arxiv_2211_16026

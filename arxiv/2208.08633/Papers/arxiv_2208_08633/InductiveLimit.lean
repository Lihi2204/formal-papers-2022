module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Stoneham, "Constructing Well-bounded
   Operators not of type (B) on a Class of Inductive Limits", arXiv:2208.08633 (v1),
   https://arxiv.org/abs/2208.08633. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Banach Inductive Limits, Kisljakov Pushouts, and $\ell^1$-Quotient Isometries

This module formalizes the functional-analytic building blocks for Pisier-type Banach inductive
limits over `[RCLike 𝕜]` under standard Lean axioms:

1. **Banach inductive limits** (`BanachInductiveLimit j`): Given a sequence of normed spaces
   `E : ℕ → Type*` and transition linear isometries `j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)`, we construct
   the submodule `indSeqSubmodule j` and seminormed space `IndSeqSpace j` of eventually coherent
   sequences with seminorm `‖x‖ = lim_{n → ∞} ‖x_n‖`, quotient by its closed null space `indKer j`,
   and pass to the Hausdorff completion `BanachInductiveLimit j`. We construct the canonical stage
   isometries `indMap j n`, establish density of `⋃ n, range (indMap j n)`, lift uniformly bounded
   compatible operator families (`indLiftOp`), and construct the shift linear isometric equivalence
   `indShiftEquiv`.
2. **Kisljakov's pushout construction** (`KisljakovSpace S u`): Given normed spaces `B, E`, a
   closed subspace `S ≤ B`, and a contractive operator `u : S →L[𝕜] E`, we form the quotient of
   `WithLp 1 (B × E)` by `{(s, -u s) : s ∈ S}`, construct the contractive extension
   `kisljakovExt S u`, the isometric embedding `kisljakovEmbed S u hu`, the induced quotient
   isometry `(B ⧸ S) ≃ₗᵢ[𝕜] (KisljakovSpace S u ⧸ range j)` (`kisljakovQuotientEquiv`), and
   operator descent (`kisljakovMap`).
3. **$\ell^1$-direct sum quotient isometry** (`lpOneQuotientEquiv`): For any index type `ι`,
   family of normed spaces `B : ι → Type*`, and closed subspaces `S i ≤ B i`, we construct the
   canonical linear isometric equivalence `(lp B 1 ⧸ lpSubmodule S) ≃ₗᵢ[𝕜] lp (fun i ↦ B i ⧸ S i) 1`
   together with single-coordinate isometric embeddings `lp.singleLI`.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_08633

/-! ### Part 1: Banach Inductive Limits -/

section InductiveLimit

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace 𝕜 (E n)]

/-- A sequence `x : ∀ n, E n` is eventually coherent along transition linear isometries `j` if
`j n (x n) = x (n + 1)` for all sufficiently large `n`. -/
def IsEventuallyCoherent (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (x : ∀ n, E n) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, j n (x n) = x (n + 1)

theorem isEventuallyCoherent_def (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (x : ∀ n, E n) :
    IsEventuallyCoherent j x = (∃ N : ℕ, ∀ n ≥ N, j n (x n) = x (n + 1)) := by rfl

@[simp, grind =]
theorem isEventuallyCoherent_iff {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {x : ∀ n, E n} :
    IsEventuallyCoherent j x ↔ ∃ N : ℕ, ∀ n ≥ N, j n (x n) = x (n + 1) := by rfl

/-- Along a sequence coherent from index `N` onwards, coordinate norms stabilize at `‖x N‖`. -/
theorem norm_eq_of_coherent_ge {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {x : ∀ n, E n} {N : ℕ}
    (h : ∀ k ≥ N, j k (x k) = x (k + 1)) {n : ℕ} (hn : N ≤ n) :
    ‖x n‖ = ‖x N‖ := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [← h k hk, LinearIsometry.norm_map, ih]

/-- Along a sequence coherent from index `N` onwards, `n ↦ ‖x n‖` converges to `‖x N‖`. -/
theorem tendsto_norm_of_coherent_ge {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {x : ∀ n, E n} {N : ℕ}
    (h : ∀ k ≥ N, j k (x k) = x (k + 1)) :
    Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖x N‖) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (norm_eq_of_coherent_ge h hn).symm

/-- Submodule of `∀ n, E n` consisting of sequences eventually coherent under `j`. -/
def indSeqSubmodule (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) : Submodule 𝕜 (∀ n, E n) where
  carrier := {x | IsEventuallyCoherent j x}
  zero_mem' := ⟨0, fun n _ ↦ map_zero (j n)⟩
  add_mem' := by
    rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [map_add, h₁ n ((le_max_left _ _).trans hn), h₂ n ((le_max_right _ _).trans hn)]⟩
  smul_mem' := by
    rintro c x ⟨N, h⟩
    exact ⟨N, fun n hn ↦ by simp [map_smul, h n hn]⟩

theorem indSeqSubmodule_def (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    (indSeqSubmodule j : Set (∀ n, E n)) = {x | IsEventuallyCoherent j x} := by rfl

@[simp, grind =]
theorem mem_indSeqSubmodule_iff {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {x : ∀ n, E n} :
    x ∈ indSeqSubmodule j ↔ IsEventuallyCoherent j x := by rfl

/-- Space of eventually coherent sequences along `j`, equipped with the limiting seminorm
`‖x‖ = lim_{n → ∞} ‖x_n‖`. Packaged as a structure so its seminorm topology does not collide
with the product topology on `∀ n, E n`. -/
structure IndSeqSpace (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) : Type _ where
  /-- Underlying sequence in `∀ n, E n`. -/
  val : ∀ n, E n
  /-- Proof of eventual coherence along `j`. -/
  property : val ∈ indSeqSubmodule j

@[ext]
theorem IndSeqSpace.ext {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {x y : IndSeqSpace j}
    (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; congr; exact funext h

instance instAddCommGroupIndSeqSpace (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    AddCommGroup (IndSeqSpace j) where
  zero := ⟨0, (indSeqSubmodule j).zero_mem⟩
  add x y := ⟨x.val + y.val, (indSeqSubmodule j).add_mem x.property y.property⟩
  neg x := ⟨-x.val, (indSeqSubmodule j).neg_mem x.property⟩
  sub x y := ⟨x.val - y.val, (indSeqSubmodule j).sub_mem x.property y.property⟩
  nsmul n x := ⟨n • x.val, (indSeqSubmodule j).nsmul_mem x.property n⟩
  zsmul z x := ⟨z • x.val, (indSeqSubmodule j).toAddSubgroup.zsmul_mem x.property z⟩
  add_assoc _ _ _ := IndSeqSpace.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := IndSeqSpace.ext fun _ ↦ zero_add _
  add_zero _ := IndSeqSpace.ext fun _ ↦ add_zero _
  nsmul_zero _ := IndSeqSpace.ext fun _ ↦ zero_nsmul _
  nsmul_succ n _ := IndSeqSpace.ext fun _ ↦ succ_nsmul _ n
  zsmul_zero' _ := IndSeqSpace.ext fun _ ↦ zero_zsmul _
  zsmul_succ' n _ := IndSeqSpace.ext fun _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := IndSeqSpace.ext fun _ ↦ SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := IndSeqSpace.ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := IndSeqSpace.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := IndSeqSpace.ext fun _ ↦ sub_eq_add_neg _ _

instance instModuleIndSeqSpace (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    Module 𝕜 (IndSeqSpace j) where
  smul c x := ⟨c • x.val, (indSeqSubmodule j).smul_mem c x.property⟩
  one_smul _ := IndSeqSpace.ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := IndSeqSpace.ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := IndSeqSpace.ext fun _ ↦ smul_zero _
  smul_add _ _ _ := IndSeqSpace.ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := IndSeqSpace.ext fun _ ↦ add_smul _ _ _
  zero_smul _ := IndSeqSpace.ext fun _ ↦ zero_smul _ _

@[simp, grind =]
theorem IndSeqSpace.val_zero {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} :
    (0 : IndSeqSpace j).val = 0 := by rfl

@[simp, grind =]
theorem IndSeqSpace.val_add {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} (x y : IndSeqSpace j) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =]
theorem IndSeqSpace.val_neg {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} (x : IndSeqSpace j) :
    (-x).val = -x.val := by rfl

@[simp, grind =]
theorem IndSeqSpace.val_sub {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} (x y : IndSeqSpace j) :
    (x - y).val = x.val - y.val := by rfl

@[simp, grind =]
theorem IndSeqSpace.val_smul {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} (c : 𝕜) (x : IndSeqSpace j) :
    (c • x).val = c • x.val := by rfl

/-- Linear equivalence identifying `IndSeqSpace j` with `↥(indSeqSubmodule j)`. -/
def IndSeqSpace.equivSubmodule (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    IndSeqSpace j ≃ₗ[𝕜] indSeqSubmodule j where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem IndSeqSpace.coe_equivSubmodule_apply {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} (x : IndSeqSpace j) :
    ((IndSeqSpace.equivSubmodule j x : indSeqSubmodule j) : ∀ n, E n) = x.val := by rfl

@[simp, grind =]
theorem IndSeqSpace.equivSubmodule_symm_val {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)}
    (x : indSeqSubmodule j) :
    ((IndSeqSpace.equivSubmodule j).symm x).val = x.1 := by rfl

noncomputable instance instNormIndSeqSpace (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    Norm (IndSeqSpace j) where
  norm x := limUnder atTop (fun n ↦ ‖x.val n‖)

theorem IndSeqSpace.norm_def {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} (x : IndSeqSpace j) :
    ‖x‖ = limUnder atTop (fun n ↦ ‖x.val n‖) := by rfl

/-- If `x : IndSeqSpace j` is coherent from stage `N` onwards, its seminorm equals `‖x.1 N‖`. -/
theorem IndSeqSpace.norm_eq_of_ge {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {x : IndSeqSpace j} {N : ℕ}
    (h : ∀ k ≥ N, j k (x.val k) = x.val (k + 1)) :
    ‖x‖ = ‖x.val N‖ :=
  (tendsto_norm_of_coherent_ge h).limUnder_eq

/-- For every `x : IndSeqSpace j`, the sequence of norms `n ↦ ‖x.1 n‖` converges to `‖x‖`. -/
theorem IndSeqSpace.tendsto_norm {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} (x : IndSeqSpace j) :
    Tendsto (fun n ↦ ‖x.val n‖) atTop (𝓝 ‖x‖) := by
  obtain ⟨N, hN⟩ := x.property
  rw [IndSeqSpace.norm_eq_of_ge hN]
  exact tendsto_norm_of_coherent_ge hN

private theorem indSeqSpace_seminormCore (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    SeminormedSpace.Core 𝕜 (IndSeqSpace j) where
  norm_nonneg x := by
    obtain ⟨N, hN⟩ := x.property
    rw [IndSeqSpace.norm_eq_of_ge hN]
    exact norm_nonneg _
  norm_smul c x := by
    obtain ⟨N, hN⟩ := x.property
    have hcN : ∀ k ≥ N, j k ((c • x).val k) = (c • x).val (k + 1) := fun k hk ↦ by
      simp [map_smul, hN k hk]
    rw [IndSeqSpace.norm_eq_of_ge hcN, IndSeqSpace.norm_eq_of_ge hN, IndSeqSpace.val_smul,
      Pi.smul_apply, norm_smul]
  norm_triangle x y := by
    obtain ⟨N₁, h₁⟩ := x.property
    obtain ⟨N₂, h₂⟩ := y.property
    let N := max N₁ N₂
    have hxN : ∀ k ≥ N, j k (x.val k) = x.val (k + 1) :=
      fun k hk ↦ h₁ k ((le_max_left _ _).trans hk)
    have hyN : ∀ k ≥ N, j k (y.val k) = y.val (k + 1) :=
      fun k hk ↦ h₂ k ((le_max_right _ _).trans hk)
    have hxyN : ∀ k ≥ N, j k ((x + y).val k) = (x + y).val (k + 1) := fun k hk ↦ by
      simp [map_add, hxN k hk, hyN k hk]
    rw [IndSeqSpace.norm_eq_of_ge hxyN, IndSeqSpace.norm_eq_of_ge hxN,
      IndSeqSpace.norm_eq_of_ge hyN]
    exact norm_add_le (x.val N) (y.val N)

noncomputable instance instSeminormedAddCommGroupIndSeqSpace (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    SeminormedAddCommGroup (IndSeqSpace j) :=
  SeminormedAddCommGroup.ofCore (𝕜 := 𝕜) (by exact indSeqSpace_seminormCore j)

instance instNormedSpaceIndSeqSpace (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    NormedSpace 𝕜 (IndSeqSpace j) :=
  { instModuleIndSeqSpace j with
    norm_smul_le := fun c x ↦ by exact ((indSeqSpace_seminormCore j).norm_smul c x).le }

/-- Null submodule `ker ρ = {x ∈ IndSeqSpace j | ‖x‖ = 0}` of the limiting seminorm. -/
noncomputable def indKer (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) : Submodule 𝕜 (IndSeqSpace j) where
  carrier := {x | ‖x‖ = 0}
  zero_mem' := norm_zero
  add_mem' {x y} hx hy := by
    change ‖x + y‖ = 0
    exact le_antisymm ((norm_add_le x y).trans (by rw [hx, hy, add_zero])) (norm_nonneg _)
  smul_mem' c {x} hx := by
    change ‖c • x‖ = 0
    rw [norm_smul, hx, mul_zero]

theorem indKer_def (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    (indKer j : Set (IndSeqSpace j)) = {x | ‖x‖ = 0} := by rfl

@[simp, grind =]
theorem mem_indKer_iff {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {x : IndSeqSpace j} :
    x ∈ indKer j ↔ ‖x‖ = 0 := by rfl

/-- An eventually coherent sequence lies in `indKer j` if and only if its coordinates vanish
eventually. -/
theorem mem_indKer_iff_eventually_zero {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {x : IndSeqSpace j} :
    x ∈ indKer j ↔ ∃ N : ℕ, ∀ n ≥ N, x.val n = 0 := by
  rw [mem_indKer_iff]
  constructor
  · intro hx
    obtain ⟨N, hN⟩ := x.property
    refine ⟨N, fun n hn ↦ norm_eq_zero.mp ?_⟩
    rw [norm_eq_of_coherent_ge hN hn, ← IndSeqSpace.norm_eq_of_ge hN, hx]
  · rintro ⟨N₁, h₁⟩
    obtain ⟨N₂, h₂⟩ := x.property
    let N := max N₁ N₂
    have hN : ∀ k ≥ N, j k (x.val k) = x.val (k + 1) :=
      fun k hk ↦ h₂ k ((le_max_right _ _).trans hk)
    rw [IndSeqSpace.norm_eq_of_ge hN, h₁ N (le_max_left _ _), norm_zero]

instance instIsClosedIndKer (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    IsClosed (indKer j : Set (IndSeqSpace j)) := by
  rw [indKer_def]
  exact isClosed_singleton.preimage continuous_norm

@[simp, grind =]
theorem norm_indKer_quotient_mk {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} (x : IndSeqSpace j) :
    ‖(Submodule.Quotient.mk x : IndSeqSpace j ⧸ indKer j)‖ = ‖x‖ := by
  refine le_antisymm (Submodule.Quotient.norm_mk_le _ x) ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨y, hy, hnorm⟩ :=
    Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : IndSeqSpace j ⧸ indKer j) hε
  have hxy : y - x ∈ indKer j := (Submodule.Quotient.eq (indKer j)).mp hy
  have hnx : ‖x‖ ≤ ‖y‖ := by
    calc
      ‖x‖ = ‖y - (y - x)‖ := by abel_nf
      _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le y (y - x)
      _ = ‖y‖ := by rw [mem_indKer_iff.mp hxy, add_zero]
  exact hnx.trans_lt hnorm

/-- The Banach inductive limit $\mathrm{Ind}(E_n, j_n)$, constructed as the Hausdorff completion
of `IndSeqSpace j ⧸ indKer j`. -/
def BanachInductiveLimit (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) : Type _ :=
  UniformSpace.Completion (IndSeqSpace j ⧸ indKer j)

theorem banachInductiveLimit_def (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    BanachInductiveLimit j = UniformSpace.Completion (IndSeqSpace j ⧸ indKer j) := by rfl

noncomputable instance instNormedAddCommGroupBanachInductiveLimit
    (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    NormedAddCommGroup (BanachInductiveLimit j) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (IndSeqSpace j ⧸ indKer j)))

noncomputable instance instNormedSpaceBanachInductiveLimit
    (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    NormedSpace 𝕜 (BanachInductiveLimit j) :=
  inferInstanceAs (NormedSpace 𝕜 (UniformSpace.Completion (IndSeqSpace j ⧸ indKer j)))

instance instCompleteSpaceBanachInductiveLimit
    (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    CompleteSpace (BanachInductiveLimit j) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (IndSeqSpace j ⧸ indKer j)))

/-- Iterated transition linear isometry `E m →ₗᵢ[𝕜] E n` for `m ≤ n`. -/
def iteratedTransition (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (m : ℕ) :
    ∀ (n : ℕ), m ≤ n → (E m →ₗᵢ[𝕜] E n)
  | 0, h =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    hm ▸ LinearIsometry.id
  | n + 1, h =>
    if hmn : m ≤ n then
      (j n).comp (iteratedTransition j m n hmn)
    else
      have hm : m = n + 1 := by omega
      hm ▸ LinearIsometry.id

@[simp, grind =]
theorem iteratedTransition_self (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) :
    iteratedTransition j n n le_rfl = LinearIsometry.id := by
  cases n with
  | zero => rfl
  | succ n => simp [iteratedTransition]

@[simp, grind =]
theorem iteratedTransition_succ (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (m n : ℕ) (h : m ≤ n) :
    iteratedTransition j m (n + 1) (Nat.le_succ_of_le h) =
      (j n).comp (iteratedTransition j m n h) := by
  simp [iteratedTransition, h]

theorem iteratedTransition_comp (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (l m n : ℕ)
    (hlm : l ≤ m) (hmn : m ≤ n) :
    (iteratedTransition j m n hmn).comp (iteratedTransition j l m hlm) =
      iteratedTransition j l n (hlm.trans hmn) := by
  induction n, hmn using Nat.le_induction with
  | base => rw [iteratedTransition_self]; rfl
  | succ k hmk ih =>
    rw [iteratedTransition_succ j m k hmk, iteratedTransition_succ j l k (hlm.trans hmk)]
    ext x
    simp [← ih]

/-- Coherent tail sequence `(0, ..., 0, x, j_n x, j_{n+1} (j_n x), ...)` starting at stage `n`. -/
noncomputable def indTailSeq (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) :
    E n →ₗᵢ[𝕜] IndSeqSpace j where
  toFun x :=
    { val := fun k ↦ if hnk : n ≤ k then iteratedTransition j n k hnk x else 0
      property := ⟨n, fun k hk ↦ by
        have hk' : n ≤ k + 1 := Nat.le_succ_of_le hk
        simp [hk, hk']⟩ }
  map_add' x y := by
    ext k; rw [IndSeqSpace.val_add, Pi.add_apply]; dsimp only
    split_ifs with hnk <;> simp
  map_smul' c x := by
    ext k; rw [IndSeqSpace.val_smul, Pi.smul_apply]; dsimp only
    split_ifs with hnk <;> simp
  norm_map' x := by
    have hcoh : ∀ k ≥ n,
        j k ((if hnk : n ≤ k then iteratedTransition j n k hnk x else 0 : E k)) =
          (if hnk' : n ≤ k + 1 then iteratedTransition j n (k + 1) hnk' x else 0) := by
      intro k hk
      have hk' : n ≤ k + 1 := Nat.le_succ_of_le hk
      simp [hk, hk']
    rw [IndSeqSpace.norm_eq_of_ge hcoh]
    simp

theorem indTailSeq_val_apply (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) (x : E n) (k : ℕ) :
    (indTailSeq j n x).val k = if hnk : n ≤ k then iteratedTransition j n k hnk x else 0 := by rfl

@[simp, grind =]
theorem indTailSeq_val_of_lt (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) (x : E n) {k : ℕ}
    (hk : k < n) :
    (indTailSeq j n x).val k = 0 := by
  simp [indTailSeq_val_apply, not_le.mpr hk]

@[simp, grind =]
theorem indTailSeq_val_of_ge (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) (x : E n) {k : ℕ}
    (hk : n ≤ k) :
    (indTailSeq j n x).val k = iteratedTransition j n k hk x := by
  simp [indTailSeq_val_apply, hk]

/-- Canonical linear isometric embedding of the separated sequence quotient into
`BanachInductiveLimit j`. -/
noncomputable def indCompletionMap (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    (IndSeqSpace j ⧸ indKer j) →ₗᵢ[𝕜] BanachInductiveLimit j :=
  UniformSpace.Completion.toComplₗᵢ

private noncomputable def indQuotMap (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) :
    E n →ₗᵢ[𝕜] (IndSeqSpace j ⧸ indKer j) where
  toLinearMap := (indKer j).mkQ.comp (indTailSeq j n).toLinearMap
  norm_map' x := by
    change ‖(Submodule.Quotient.mk (indTailSeq j n x) : IndSeqSpace j ⧸ indKer j)‖ = ‖x‖
    rw [norm_indKer_quotient_mk, LinearIsometry.norm_map]

/-- Canonical linear isometric embedding $i_n : E_n \to \mathrm{Ind}(E_n, j_n)$. -/
noncomputable def indMap (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) :
    E n →ₗᵢ[𝕜] BanachInductiveLimit j :=
  (indCompletionMap j).comp (indQuotMap j n)

theorem indMap_def (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) (x : E n) :
    indMap j n x =
      indCompletionMap j (Submodule.Quotient.mk (indTailSeq j n x)) := by rfl

private theorem indQuotMap_apply_transition (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) (x : E n) :
    indQuotMap j (n + 1) (j n x) = indQuotMap j n x := by
  change (Submodule.Quotient.mk (indTailSeq j (n + 1) (j n x)) : IndSeqSpace j ⧸ indKer j) =
    Submodule.Quotient.mk (indTailSeq j n x)
  rw [Submodule.Quotient.eq, mem_indKer_iff_eventually_zero]
  refine ⟨n + 1, fun k hk ↦ ?_⟩
  have hnk : n ≤ k := (Nat.le_succ n).trans hk
  rw [IndSeqSpace.val_sub, Pi.sub_apply, sub_eq_zero, indTailSeq_val_of_ge j (n + 1) (j n x) hk,
    indTailSeq_val_of_ge j n x hnk]
  have hstep : j n x = iteratedTransition j n (n + 1) (Nat.le_succ n) x := by simp
  have hcomp := congrArg (fun f : E n →ₗᵢ[𝕜] E k ↦ f x)
    (iteratedTransition_comp j n (n + 1) k (Nat.le_succ n) hk)
  rw [hstep]
  exact hcomp

@[simp, grind =]
theorem indMap_apply_transition (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) (x : E n) :
    indMap j (n + 1) (j n x) = indMap j n x :=
  congrArg (indCompletionMap j) (indQuotMap_apply_transition j n x)

@[simp, grind =]
theorem indMap_comp_transition (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) :
    (indMap j (n + 1)).comp (j n) = indMap j n := by
  ext x; exact indMap_apply_transition j n x

@[simp, grind =]
theorem indMap_iteratedTransition (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (m n : ℕ)
    (hmn : m ≤ n) (x : E m) :
    indMap j n (iteratedTransition j m n hmn x) = indMap j m x := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [iteratedTransition_succ]
    change indMap j (k + 1) (j k (iteratedTransition j m k hmk x)) = indMap j m x
    rw [indMap_apply_transition, ih]

private theorem exists_indQuotMap_eq (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1))
    (q : IndSeqSpace j ⧸ indKer j) :
    ∃ n : ℕ, ∃ y : E n, indQuotMap j n y = q := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (indKer j) q
  obtain ⟨N, hN⟩ := x.property
  refine ⟨N, x.val N, ?_⟩
  change (Submodule.Quotient.mk (indTailSeq j N (x.val N)) : IndSeqSpace j ⧸ indKer j) =
    Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq, mem_indKer_iff_eventually_zero]
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [IndSeqSpace.val_sub, Pi.sub_apply, sub_eq_zero, indTailSeq_val_of_ge j N (x.val N) hk]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [iteratedTransition_succ]
    change j m (iteratedTransition j N m hm (x.val N)) = x.val (m + 1)
    rw [ih, hN m hm]

/-- The union of the stage subspaces `⋃ n, range (indMap j n)` is dense in
`BanachInductiveLimit j`. -/
theorem dense_iUnion_range_indMap (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    Dense (⋃ n : ℕ, Set.range (indMap j n)) := by
  have hrange : (⋃ n : ℕ, Set.range (indMap j n)) = Set.range (indCompletionMap j) := by
    ext z; simp only [Set.mem_iUnion, Set.mem_range]
    refine ⟨fun ⟨n, x, hx⟩ ↦ ⟨indQuotMap j n x, hx⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨n, y, rfl⟩ := exists_indQuotMap_eq j q
    exact ⟨n, y, hq⟩
  rw [hrange]
  exact UniformSpace.Completion.denseRange_coe

/-- Two continuous linear maps out of `BanachInductiveLimit j` into a Hausdorff space coincide
whenever they agree on every stage `indMap j n`. -/
theorem indMap_ext {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [T2Space F]
    {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {f g : BanachInductiveLimit j →L[𝕜] F}
    (h : ∀ n (x : E n), f (indMap j n x) = g (indMap j n x)) :
    f = g := by
  apply DFunLike.coe_injective
  refine Continuous.ext_on (dense_iUnion_range_indMap j) f.continuous g.continuous ?_
  rintro _ ⟨_, ⟨n, rfl⟩, x, rfl⟩
  exact h n x

/-! #### Compatible Operator Family Lifting and Shift Equivalence -/

private noncomputable def indSeqLiftLM (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1))
    (P : ∀ n, E n →L[𝕜] E n) (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x)) :
    IndSeqSpace j →ₗ[𝕜] IndSeqSpace j where
  toFun x :=
    { val := fun n ↦ P n (x.val n)
      property := by
        obtain ⟨N, hN⟩ := x.property
        exact ⟨N, fun n hn ↦ by rw [← hcompat n (x.val n), hN n hn]⟩ }
  map_add' x y := IndSeqSpace.ext fun n ↦ map_add (P n) (x.val n) (y.val n)
  map_smul' c x := IndSeqSpace.ext fun n ↦ map_smul (P n) c (x.val n)

private theorem norm_indSeqLiftLM_apply_le (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1))
    (P : ∀ n, E n →L[𝕜] E n) (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    {C : ℝ} (h : ∀ n, ‖P n‖ ≤ C) (x : IndSeqSpace j) :
    ‖indSeqLiftLM j P hcompat x‖ ≤ C * ‖x‖ := by
  obtain ⟨N, hN⟩ := x.property
  have hPx : ∀ k ≥ N,
      j k ((indSeqLiftLM j P hcompat x).val k) = (indSeqLiftLM j P hcompat x).val (k + 1) :=
    fun k hk ↦ by
      change j k (P k (x.val k)) = P (k + 1) (x.val (k + 1))
      rw [← hcompat k (x.val k), hN k hk]
  rw [IndSeqSpace.norm_eq_of_ge hPx, IndSeqSpace.norm_eq_of_ge hN]
  exact (ContinuousLinearMap.le_opNorm (P N) (x.val N)).trans
    (mul_le_mul_of_nonneg_right (h N) (norm_nonneg _))

private noncomputable def indSeqLiftCLM (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1))
    (P : ∀ n, E n →L[𝕜] E n) (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C) : IndSeqSpace j →L[𝕜] IndSeqSpace j :=
  (indSeqLiftLM j P hcompat).mkContinuous hbdd.choose
    (norm_indSeqLiftLM_apply_le j P hcompat hbdd.choose_spec.2)

private noncomputable def indQuotLiftCLM (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1))
    (P : ∀ n, E n →L[𝕜] E n) (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C) :
    (IndSeqSpace j ⧸ indKer j) →L[𝕜] (IndSeqSpace j ⧸ indKer j) :=
  (indKer j).liftQL ((indKer j).mkQL.comp (indSeqLiftCLM j P hcompat hbdd)) fun x hx ↦ by
    change (indKer j).mkQL (indSeqLiftCLM j P hcompat hbdd x) = 0
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_indKer_iff]
    exact le_antisymm
      ((norm_indSeqLiftLM_apply_le j P hcompat hbdd.choose_spec.2 x).trans_eq
        (by rw [mem_indKer_iff.mp hx, mul_zero]))
      (norm_nonneg _)

/-- Continuous linear operator on `BanachInductiveLimit j` induced by a uniformly bounded
compatible family of operators `P : ∀ n, E n →L[𝕜] E n`. -/
noncomputable def indLiftOp (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (P : ∀ n, E n →L[𝕜] E n)
    (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C) :
    BanachInductiveLimit j →L[𝕜] BanachInductiveLimit j :=
  ContinuousLinearMap.completion (indQuotLiftCLM j P hcompat hbdd)

private theorem iteratedTransition_comm_op (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1))
    (P : ∀ n, E n →L[𝕜] E n) (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (m n : ℕ) (hmn : m ≤ n) (x : E m) :
    P n (iteratedTransition j m n hmn x) = iteratedTransition j m n hmn (P m x) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [iteratedTransition_succ]
    change P (k + 1) (j k (iteratedTransition j m k hmk x)) =
      j k (iteratedTransition j m k hmk (P m x))
    rw [hcompat, ih]

@[simp, grind =]
theorem indLiftOp_indMap (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (P : ∀ n, E n →L[𝕜] E n)
    (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C) (n : ℕ) (x : E n) :
    indLiftOp j P hcompat hbdd (indMap j n x) = indMap j n (P n x) := by
  change ContinuousLinearMap.completion (indQuotLiftCLM j P hcompat hbdd)
      (indQuotMap j n x : UniformSpace.Completion (IndSeqSpace j ⧸ indKer j)) =
    (indQuotMap j n (P n x) : UniformSpace.Completion (IndSeqSpace j ⧸ indKer j))
  rw [ContinuousLinearMap.completion_apply_coe]
  congr 1
  change indQuotLiftCLM j P hcompat hbdd (Submodule.Quotient.mk (indTailSeq j n x)) =
    Submodule.Quotient.mk (indTailSeq j n (P n x))
  rw [indQuotLiftCLM, Submodule.liftQL_apply, Submodule.liftQ_apply]
  change Submodule.Quotient.mk (indSeqLiftLM j P hcompat (indTailSeq j n x)) =
    Submodule.Quotient.mk (indTailSeq j n (P n x))
  congr 1; ext k
  change P k ((indTailSeq j n x).val k) = (indTailSeq j n (P n x)).val k
  by_cases hnk : n ≤ k
  · simp [hnk, iteratedTransition_comm_op j P hcompat n k hnk x]
  · simp [not_le.mp hnk]

/-- Uniqueness of `indLiftOp`: any continuous linear endomorphism of `BanachInductiveLimit j`
intertwining every `indMap j n` with `P n` equals `indLiftOp j P hcompat hbdd`. -/
theorem eq_indLiftOp_of_indMap {j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)} {P : ∀ n, E n →L[𝕜] E n}
    {hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x)}
    {hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C}
    {T : BanachInductiveLimit j →L[𝕜] BanachInductiveLimit j}
    (hT : ∀ n (x : E n), T (indMap j n x) = indMap j n (P n x)) :
    T = indLiftOp j P hcompat hbdd :=
  indMap_ext fun n x ↦ by rw [hT, indLiftOp_indMap]

/-- Any uniform upper bound `C ≥ 0` on `‖P n‖` bounds `‖indLiftOp j P hcompat hbdd‖`. -/
theorem norm_indLiftOp_le (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (P : ∀ n, E n →L[𝕜] E n)
    (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖P n‖ ≤ C) :
    ‖indLiftOp j P hcompat hbdd‖ ≤ C := by
  change ‖ContinuousLinearMap.completion (indQuotLiftCLM j P hcompat hbdd)‖ ≤ C
  rw [ContinuousLinearMap.norm_completion]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (indKer j) q
  change ‖(Submodule.Quotient.mk (indSeqLiftLM j P hcompat x) : IndSeqSpace j ⧸ indKer j)‖ ≤
    C * ‖(Submodule.Quotient.mk x : IndSeqSpace j ⧸ indKer j)‖
  rw [norm_indKer_quotient_mk, norm_indKer_quotient_mk]
  exact norm_indSeqLiftLM_apply_le j P hcompat h x

/-- Every stage operator norm `‖P n‖` is bounded above by `‖indLiftOp j P hcompat hbdd‖`. -/
theorem norm_le_norm_indLiftOp (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (P : ∀ n, E n →L[𝕜] E n)
    (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C) (n : ℕ) :
    ‖P n‖ ≤ ‖indLiftOp j P hcompat hbdd‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  calc
    ‖P n x‖ = ‖indMap j n (P n x)‖ := (LinearIsometry.norm_map (indMap j n) _).symm
    _ = ‖indLiftOp j P hcompat hbdd (indMap j n x)‖ := by rw [indLiftOp_indMap]
    _ ≤ ‖indLiftOp j P hcompat hbdd‖ * ‖indMap j n x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖indLiftOp j P hcompat hbdd‖ * ‖x‖ := by rw [LinearIsometry.norm_map]

/-- If every stage operator has the same norm `‖P 0‖`, so does `indLiftOp j P hcompat hbdd`. -/
theorem norm_indLiftOp_eq_zero_level (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (P : ∀ n, E n →L[𝕜] E n)
    (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C) (hnorm : ∀ n, ‖P n‖ = ‖P 0‖) :
    ‖indLiftOp j P hcompat hbdd‖ = ‖P 0‖ :=
  le_antisymm
    (norm_indLiftOp_le j P hcompat hbdd (norm_nonneg (P 0)) fun n ↦ (hnorm n).le)
    (norm_le_norm_indLiftOp j P hcompat hbdd 0)

/-- Composition of two compatible lifted operator families equals the lift of their stagewise
composites. -/
theorem indLiftOp_comp (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (P Q : ∀ n, E n →L[𝕜] E n)
    (hcompatP : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbddP : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C)
    (hcompatQ : ∀ n (x : E n), Q (n + 1) (j n x) = j n (Q n x))
    (hbddQ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Q n‖ ≤ C) :
    (indLiftOp j P hcompatP hbddP).comp (indLiftOp j Q hcompatQ hbddQ) =
      indLiftOp j (fun n ↦ (P n).comp (Q n))
        (fun n x ↦ by simp [hcompatQ, hcompatP])
        (by
          obtain ⟨C₁, hC₁, h₁⟩ := hbddP; obtain ⟨C₂, hC₂, h₂⟩ := hbddQ
          exact ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n ↦
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (h₁ n) (h₂ n) (norm_nonneg _) hC₁)⟩) :=
  eq_indLiftOp_of_indMap fun n x ↦ by simp

/-- If each stage operator `P n` is idempotent, then `indLiftOp j P hcompat hbdd` is idempotent. -/
theorem isIdempotentElem_indLiftOp (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (P : ∀ n, E n →L[𝕜] E n)
    (hcompat : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C) (hidem : ∀ n, IsIdempotentElem (P n)) :
    IsIdempotentElem (indLiftOp j P hcompat hbdd) := by
  change (indLiftOp j P hcompat hbdd).comp (indLiftOp j P hcompat hbdd) =
    indLiftOp j P hcompat hbdd
  refine indMap_ext fun n x ↦ ?_
  have hn : P n (P n x) = P n x := congrArg (fun T : E n →L[𝕜] E n ↦ T x) (hidem n)
  simp [hn]

@[simp]
theorem indLiftOp_eq_iff (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (P Q : ∀ n, E n →L[𝕜] E n)
    (hcompatP : ∀ n (x : E n), P (n + 1) (j n x) = j n (P n x))
    (hbddP : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖P n‖ ≤ C)
    (hcompatQ : ∀ n (x : E n), Q (n + 1) (j n x) = j n (Q n x))
    (hbddQ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Q n‖ ≤ C) :
    indLiftOp j P hcompatP hbddP = indLiftOp j Q hcompatQ hbddQ ↔ ∀ n, P n = Q n := by
  constructor
  · intro h n; ext x; apply (indMap j n).injective
    simpa using congrArg (fun T : BanachInductiveLimit j →L[𝕜] BanachInductiveLimit j ↦
      T (indMap j n x)) h
  · intro h; refine indMap_ext fun n x ↦ ?_; simp [h n]

private noncomputable def indShiftQuotEquiv (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    (IndSeqSpace j ⧸ indKer j) ≃ₗᵢ[𝕜]
      (IndSeqSpace (fun n ↦ j (n + 1)) ⧸ indKer (fun n ↦ j (n + 1))) :=
  let j' : ∀ n, E (n + 1) →ₗᵢ[𝕜] E (n + 2) := fun n ↦ j (n + 1)
  let fwdSeq : IndSeqSpace j →ₗ[𝕜] IndSeqSpace j' :=
    { toFun := fun x ↦
        { val := fun n ↦ x.val (n + 1)
          property := by
            obtain ⟨N, hN⟩ := x.property
            exact ⟨N, fun n hn ↦ hN (n + 1) (Nat.le_succ_of_le hn)⟩ }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bwdSeq : IndSeqSpace j' →ₗ[𝕜] IndSeqSpace j :=
    { toFun := fun y ↦
        { val := fun n ↦ match n with | 0 => 0 | k + 1 => y.val k
          property := by
            obtain ⟨N, hN⟩ := y.property
            refine ⟨N + 1, fun n hn ↦ ?_⟩
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            exact hN k (by omega) }
      map_add' := fun x y ↦ IndSeqSpace.ext fun n ↦ by cases n <;> simp
      map_smul' := fun c x ↦ IndSeqSpace.ext fun n ↦ by cases n <;> simp }
  have hnorm_fwd : ∀ x : IndSeqSpace j, ‖fwdSeq x‖ = ‖x‖ := fun x ↦ by
    obtain ⟨N, hN⟩ := x.property
    have hN' : ∀ k ≥ N, j' k ((fwdSeq x).val k) = (fwdSeq x).val (k + 1) :=
      fun k hk ↦ hN (k + 1) (Nat.le_succ_of_le hk)
    rw [IndSeqSpace.norm_eq_of_ge hN', IndSeqSpace.norm_eq_of_ge hN]
    exact norm_eq_of_coherent_ge hN (Nat.le_succ N)
  let fwdQ : (IndSeqSpace j ⧸ indKer j) →ₗ[𝕜] (IndSeqSpace j' ⧸ indKer j') :=
    (indKer j).liftQ ((indKer j').mkQ.comp fwdSeq) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mem_indKer_iff, hnorm_fwd]
      exact mem_indKer_iff.mp hx
  let bwdQ : (IndSeqSpace j' ⧸ indKer j') →ₗ[𝕜] (IndSeqSpace j ⧸ indKer j) :=
    (indKer j').liftQ ((indKer j).mkQ.comp bwdSeq) fun y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mem_indKer_iff_eventually_zero]
      obtain ⟨N, hN⟩ := mem_indKer_iff_eventually_zero.mp hy
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact hN k (by omega)
  { toLinearEquiv := LinearEquiv.ofLinearMap fwdQ bwdQ
      (LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (indKer j') q
        change Submodule.Quotient.mk (fwdSeq (bwdSeq y)) = Submodule.Quotient.mk y
        congr 1)
      (LinearMap.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (indKer j) q
        change Submodule.Quotient.mk (bwdSeq (fwdSeq x)) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq, mem_indKer_iff_eventually_zero]
        refine ⟨1, fun n hn ↦ ?_⟩
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp [bwdSeq, fwdSeq])
    norm_map' := fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (indKer j) q
      change ‖(Submodule.Quotient.mk (fwdSeq x) : IndSeqSpace j' ⧸ indKer j')‖ =
        ‖(Submodule.Quotient.mk x : IndSeqSpace j ⧸ indKer j)‖
      rw [norm_indKer_quotient_mk, norm_indKer_quotient_mk, hnorm_fwd] }

/-- Shift linear isometric equivalence identifying `BanachInductiveLimit j` with the inductive
limit of the shifted sequence `fun n ↦ j (n + 1)`. -/
noncomputable def indShiftEquiv (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) :
    BanachInductiveLimit j ≃ₗᵢ[𝕜] BanachInductiveLimit (fun n ↦ j (n + 1)) :=
  LinearIsometryEquiv.completion (indShiftQuotEquiv j)

@[simp, grind =]
theorem indShiftEquiv_indMap_succ (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) (x : E (n + 1)) :
    indShiftEquiv j (indMap j (n + 1) x) = indMap (fun m ↦ j (m + 1)) n x := by
  let j' : ∀ m, E (m + 1) →ₗᵢ[𝕜] E (m + 2) := fun m ↦ j (m + 1)
  change LinearIsometryEquiv.completion (indShiftQuotEquiv j)
      (indQuotMap j (n + 1) x : UniformSpace.Completion (IndSeqSpace j ⧸ indKer j)) =
    (indQuotMap j' n x : UniformSpace.Completion (IndSeqSpace j' ⧸ indKer j'))
  rw [LinearIsometryEquiv.completion_apply_coe]
  congr 1
  change indShiftQuotEquiv j (Submodule.Quotient.mk (indTailSeq j (n + 1) x)) =
    Submodule.Quotient.mk (indTailSeq j' n x)
  change Submodule.Quotient.mk
      ⟨fun k ↦ (indTailSeq j (n + 1) x).val (k + 1), _⟩ =
    Submodule.Quotient.mk (indTailSeq j' n x)
  rw [Submodule.Quotient.eq, mem_indKer_iff_eventually_zero]
  refine ⟨n, fun k hk ↦ ?_⟩
  rw [IndSeqSpace.val_sub, Pi.sub_apply, sub_eq_zero]
  change (indTailSeq j (n + 1) x).val (k + 1) = (indTailSeq j' n x).val k
  have hk1 : n + 1 ≤ k + 1 := Nat.succ_le_succ hk
  rw [indTailSeq_val_of_ge j (n + 1) x hk1, indTailSeq_val_of_ge j' n x hk]
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm1 : n + 1 ≤ m + 1 := Nat.succ_le_succ hm
    rw [iteratedTransition_succ j (n + 1) (m + 1) hm1, iteratedTransition_succ j' n m hm]
    simp [j', ih]

@[simp, grind =]
theorem indShiftEquiv_indMap_zero (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (x : E 0) :
    indShiftEquiv j (indMap j 0 x) = indMap (fun m ↦ j (m + 1)) 0 (j 0 x) := by
  rw [← indMap_apply_transition j 0 x, indShiftEquiv_indMap_succ]

@[simp, grind =]
theorem indShiftEquiv_symm_indMap (j : ∀ n, E n →ₗᵢ[𝕜] E (n + 1)) (n : ℕ) (x : E (n + 1)) :
    (indShiftEquiv j).symm (indMap (fun m ↦ j (m + 1)) n x) = indMap j (n + 1) x := by
  apply (indShiftEquiv j).injective
  simp

end InductiveLimit

/-! ### Part 2: Kisljakov's Pushout Construction -/

section Kisljakov

variable {𝕜 : Type*} [RCLike 𝕜]
variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Norm of an element in `WithLp 1 (B × E)` is the sum of its coordinate norms. -/
theorem norm_withLp_one (z : WithLp 1 (B × E)) :
    ‖z‖ = ‖z.fst‖ + ‖z.snd‖ := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  rw [WithLp.prod_norm_eq_add hp]
  simp

@[scoped simp, scoped grind =]
theorem norm_toLp_one (b : B) (e : E) :
    ‖WithLp.toLp 1 (b, e)‖ = ‖b‖ + ‖e‖ :=
  norm_withLp_one (WithLp.toLp 1 (b, e))

private def kisljakovGraphLM (S : Submodule 𝕜 B) (u : S →L[𝕜] E) :
    S →ₗ[𝕜] WithLp 1 (B × E) where
  toFun s := WithLp.toLp 1 ((s : B), -u s)
  map_add' s₁ s₂ := by rw [← WithLp.toLp_add]; simp [add_comm]
  map_smul' c s := by rw [← WithLp.toLp_smul]; simp

/-- Antidiagonal graph submodule `{(s, -u s) : s ∈ S}` in `WithLp 1 (B × E)`. -/
def kisljakovKernel (S : Submodule 𝕜 B) (u : S →L[𝕜] E) :
    Submodule 𝕜 (WithLp 1 (B × E)) :=
  LinearMap.range (kisljakovGraphLM S u)

theorem kisljakovKernel_def (S : Submodule 𝕜 B) (u : S →L[𝕜] E) :
    (kisljakovKernel S u : Set (WithLp 1 (B × E))) =
      Set.range (fun s : S ↦ WithLp.toLp 1 ((s : B), -u s)) := by rfl

@[simp, grind =]
theorem mem_kisljakovKernel_iff {S : Submodule 𝕜 B} {u : S →L[𝕜] E} {z : WithLp 1 (B × E)} :
    z ∈ kisljakovKernel S u ↔ ∃ s : S, WithLp.toLp 1 ((s : B), -u s) = z := by rfl

theorem toLp_mem_kisljakovKernel_iff {S : Submodule 𝕜 B} {u : S →L[𝕜] E} {b : B} {e : E} :
    WithLp.toLp 1 (b, e) ∈ kisljakovKernel S u ↔ ∃ hb : b ∈ S, e = -u ⟨b, hb⟩ := by
  rw [mem_kisljakovKernel_iff]
  constructor
  · rintro ⟨s, hs⟩
    rcases Prod.mk.inj (WithLp.toLp_injective 1 hs) with ⟨rfl, rfl⟩
    exact ⟨s.2, rfl⟩
  · rintro ⟨hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩

instance instIsClosedKisljakovKernel (S : Submodule 𝕜 B) [hS : IsClosed (S : Set B)]
    (u : S →L[𝕜] E) :
    IsClosed (kisljakovKernel S u : Set (WithLp 1 (B × E))) := by
  refine IsSeqClosed.isClosed fun seq z₀ hmem hlim ↦ ?_
  have hfst : Tendsto (fun n ↦ (seq n).fst) atTop (𝓝 z₀.fst) :=
    ((WithLp.fstL 1 𝕜 B E).continuous.tendsto z₀).comp hlim
  have hsnd : Tendsto (fun n ↦ (seq n).snd) atTop (𝓝 z₀.snd) :=
    ((WithLp.sndL 1 𝕜 B E).continuous.tendsto z₀).comp hlim
  have hmem_pair : ∀ n, ∃ hb : (seq n).fst ∈ S, (seq n).snd = -u ⟨(seq n).fst, hb⟩ := fun n ↦
    toLp_mem_kisljakovKernel_iff.mp (hmem n)
  have hz₀_fst : z₀.fst ∈ S :=
    hS.mem_of_tendsto hfst (Filter.Eventually.of_forall fun n ↦ (hmem_pair n).fst)
  have hsub : Tendsto (fun n ↦ (⟨(seq n).fst, (hmem_pair n).fst⟩ : S)) atTop
      (𝓝 ⟨z₀.fst, hz₀_fst⟩) :=
    tendsto_subtype_rng.mpr hfst
  have husnd : Tendsto (fun n ↦ -u ⟨(seq n).fst, (hmem_pair n).fst⟩) atTop
      (𝓝 (-u ⟨z₀.fst, hz₀_fst⟩)) :=
    (u.continuous.neg.tendsto ⟨z₀.fst, hz₀_fst⟩).comp hsub
  have heq : z₀.snd = -u ⟨z₀.fst, hz₀_fst⟩ :=
    tendsto_nhds_unique hsnd (husnd.congr fun n ↦ ((hmem_pair n).choose_spec).symm)
  exact toLp_mem_kisljakovKernel_iff.mpr ⟨hz₀_fst, heq⟩

/-- Kisljakov's pushout space `(B ⊕₁ E) ⧸ {(s, -u s) : s ∈ S}`. -/
abbrev KisljakovSpace (S : Submodule 𝕜 B) (u : S →L[𝕜] E) : Type _ :=
  WithLp 1 (B × E) ⧸ kisljakovKernel S u

/-- Canonical quotient projection `π : WithLp 1 (B × E) →L[𝕜] KisljakovSpace S u`. -/
noncomputable def kisljakovQuot (S : Submodule 𝕜 B) (u : S →L[𝕜] E) :
    WithLp 1 (B × E) →L[𝕜] KisljakovSpace S u :=
  (kisljakovKernel S u).mkQL

theorem kisljakovQuot_def (S : Submodule 𝕜 B) (u : S →L[𝕜] E) :
    kisljakovQuot S u = (kisljakovKernel S u).mkQL := by rfl

theorem kisljakovQuot_apply (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (z : WithLp 1 (B × E)) :
    kisljakovQuot S u z = Submodule.Quotient.mk z := by rfl

private noncomputable def inlWithLpOne : B →L[𝕜] WithLp 1 (B × E) :=
  ({ toFun := fun b ↦ WithLp.toLp 1 (b, (0 : E))
     map_add' := fun _ _ ↦ by rw [← WithLp.toLp_add]; simp
     map_smul' := fun _ _ ↦ by rw [← WithLp.toLp_smul]; simp } :
    B →ₗ[𝕜] WithLp 1 (B × E)).mkContinuous 1 (fun _ ↦ by simp)

/-- Contractive linear operator `ũ : B →L[𝕜] KisljakovSpace S u` given by `x ↦ π(x, 0)`. -/
noncomputable def kisljakovExt (S : Submodule 𝕜 B) (u : S →L[𝕜] E) :
    B →L[𝕜] KisljakovSpace S u :=
  (kisljakovQuot S u).comp inlWithLpOne

theorem kisljakovExt_apply (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (x : B) :
    kisljakovExt S u x = kisljakovQuot S u (WithLp.toLp 1 (x, 0)) := by rfl

theorem norm_kisljakovExt_le (S : Submodule 𝕜 B) (u : S →L[𝕜] E) :
    ‖kisljakovExt S u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [kisljakovExt_apply, kisljakovQuot_apply]
  exact (Submodule.Quotient.norm_mk_le _ _).trans_eq (by simp)

/-- Canonical linear isometric embedding `j : E →ₗᵢ[𝕜] KisljakovSpace S u` given by
`e ↦ π(0, e)` whenever `‖u‖ ≤ 1`. -/
noncomputable def kisljakovEmbed (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) :
    E →ₗᵢ[𝕜] KisljakovSpace S u where
  toFun e := kisljakovQuot S u (WithLp.toLp 1 (0, e))
  map_add' _ _ := by rw [← map_add, ← WithLp.toLp_add]; simp
  map_smul' _ _ := by rw [← map_smul, ← WithLp.toLp_smul]; simp
  norm_map' e := by
    change ‖(Submodule.Quotient.mk (WithLp.toLp 1 (0, e)) : KisljakovSpace S u)‖ = ‖e‖
    refine le_antisymm ((Submodule.Quotient.norm_mk_le _ _).trans_eq (by simp)) ?_
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨z, hz, hnorm⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk (WithLp.toLp 1 (0, e)) : KisljakovSpace S u) hε
    obtain ⟨s, hs⟩ := mem_kisljakovKernel_iff.mp
      ((Submodule.Quotient.eq (kisljakovKernel S u)).mp hz)
    have hfst : (s : B) = z.fst := by simpa using congrArg WithLp.fst hs
    have hsnd : -u s = z.snd - e := by simpa using congrArg WithLp.snd hs
    have hus : ‖u s‖ ≤ ‖(s : B)‖ :=
      (ContinuousLinearMap.le_opNorm u s).trans
        ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq (one_mul _))
    have he_eq : e = z.snd + u s := by
      calc
        e = z.snd - (z.snd - e) := (sub_sub_cancel z.snd e).symm
        _ = z.snd - (-u s) := by rw [hsnd]
        _ = z.snd + u s := sub_neg_eq_add z.snd (u s)
    have he_le : ‖e‖ ≤ ‖z‖ := by
      calc
        ‖e‖ = ‖z.snd + u s‖ := by rw [he_eq]
        _ ≤ ‖z.snd‖ + ‖u s‖ := norm_add_le _ _
        _ ≤ ‖z.snd‖ + ‖(s : B)‖ := add_le_add_right hus _
        _ = ‖z.fst‖ + ‖z.snd‖ := by rw [hfst, add_comm]
        _ = ‖z‖ := (norm_withLp_one z).symm
    exact he_le.trans_lt hnorm

theorem kisljakovEmbed_apply (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) (e : E) :
    kisljakovEmbed S u hu e = kisljakovQuot S u (WithLp.toLp 1 (0, e)) := by rfl

/-- Commutativity of Kisljakov's pushout diagram: `ũ|_{S} = j ∘ u`. -/
@[simp, grind =]
theorem kisljakovExt_coe (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) (s : S) :
    kisljakovExt S u (s : B) = kisljakovEmbed S u hu (u s) := by
  rw [kisljakovExt_apply, kisljakovEmbed_apply, kisljakovQuot_apply, kisljakovQuot_apply,
    Submodule.Quotient.eq, ← WithLp.toLp_sub]
  exact mem_kisljakovKernel_iff.mpr ⟨s, by simp⟩

theorem kisljakovQuot_toLp_eq (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) (b : B) (e : E) :
    kisljakovQuot S u (WithLp.toLp 1 (b, e)) = kisljakovExt S u b + kisljakovEmbed S u hu e := by
  rw [kisljakovExt_apply, kisljakovEmbed_apply, ← map_add, ← WithLp.toLp_add]
  simp

instance instIsClosedRangeKisljakovEmbed [CompleteSpace E] (S : Submodule 𝕜 B)
    [IsClosed (S : Set B)] (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) :
    IsClosed (LinearMap.range (kisljakovEmbed S u hu).toLinearMap : Set (KisljakovSpace S u)) :=
  ((kisljakovEmbed S u hu).isometry.isUniformInducing.isComplete_range).isClosed

/-- Canonical linear isometric equivalence between `B ⧸ S` and `KisljakovSpace S u ⧸ range j`
sending `x + S` to `π(x, 0) + j(E)`. -/
noncomputable def kisljakovQuotientEquiv [CompleteSpace E]
    (S : Submodule 𝕜 B) [IsClosed (S : Set B)] (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) :
    (B ⧸ S) ≃ₗᵢ[𝕜]
      (KisljakovSpace S u ⧸ LinearMap.range (kisljakovEmbed S u hu).toLinearMap) :=
  let J : Submodule 𝕜 (KisljakovSpace S u) := LinearMap.range (kisljakovEmbed S u hu).toLinearMap
  let fwd : (B ⧸ S) →ₗ[𝕜] (KisljakovSpace S u ⧸ J) :=
    S.liftQ (J.mkQ.comp (kisljakovExt S u).toLinearMap) fun s hs ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [kisljakovExt_coe S u hu ⟨s, hs⟩]
      exact ⟨u ⟨s, hs⟩, rfl⟩
  let bwd₀ : KisljakovSpace S u →ₗ[𝕜] (B ⧸ S) :=
    (kisljakovKernel S u).liftQ (S.mkQ.comp (WithLp.fstₗ 1 𝕜 B E)) fun z hz ↦ by
      obtain ⟨s, rfl⟩ := mem_kisljakovKernel_iff.mp hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, WithLp.fstₗ_apply, WithLp.toLp_fst,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact s.2
  let bwd : (KisljakovSpace S u ⧸ J) →ₗ[𝕜] (B ⧸ S) :=
    J.liftQ bwd₀ fun w hw ↦ by
      obtain ⟨e, rfl⟩ := hw
      rw [LinearMap.mem_ker]
      change bwd₀ (Submodule.Quotient.mk (WithLp.toLp 1 (0, e))) = 0
      simp [bwd₀]
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun qq ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective J qq
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (kisljakovKernel S u) w
        change Submodule.Quotient.mk (kisljakovExt S u z.fst) =
          (Submodule.Quotient.mk (kisljakovQuot S u z) : KisljakovSpace S u ⧸ J)
        have hz : z = WithLp.toLp 1 (z.fst, z.snd) := rfl
        rw [hz, kisljakovQuot_toLp_eq S u hu, Submodule.Quotient.eq]
        refine ⟨-z.snd, ?_⟩
        change kisljakovEmbed S u hu (-z.snd) =
          kisljakovExt S u z.fst - (kisljakovExt S u z.fst + kisljakovEmbed S u hu z.snd)
        rw [map_neg]
        abel)
      (LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective S q
        rfl)
    norm_map' := fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
      change ‖(Submodule.Quotient.mk (kisljakovExt S u x) : KisljakovSpace S u ⧸ J)‖ =
        ‖(Submodule.Quotient.mk x : B ⧸ S)‖
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨y, hy, hnorm⟩ :=
          Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : B ⧸ S) hε
        have hyx : x - y ∈ S := by
          have h := S.neg_mem ((Submodule.Quotient.eq S).mp hy)
          simpa [neg_sub] using h
        have hmk :
            (Submodule.Quotient.mk (kisljakovExt S u x) : KisljakovSpace S u ⧸ J) =
              Submodule.Quotient.mk (kisljakovExt S u y) := by
          rw [Submodule.Quotient.eq, ← map_sub, kisljakovExt_coe S u hu ⟨x - y, hyx⟩]
          exact ⟨u ⟨x - y, hyx⟩, rfl⟩
        calc
          ‖(Submodule.Quotient.mk (kisljakovExt S u x) : KisljakovSpace S u ⧸ J)‖
            = ‖(Submodule.Quotient.mk (kisljakovExt S u y) : KisljakovSpace S u ⧸ J)‖ := by
              rw [hmk]
          _ ≤ ‖kisljakovExt S u y‖ := Submodule.Quotient.norm_mk_le _ _
          _ ≤ ‖kisljakovExt S u‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (norm_kisljakovExt_le S u) (norm_nonneg _)
          _ = ‖y‖ := one_mul _
          _ < ‖(Submodule.Quotient.mk x : B ⧸ S)‖ + ε := hnorm
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have hε2 : 0 < ε / 2 := half_pos hε
        obtain ⟨w, hw, hnorm_w⟩ := Submodule.Quotient.norm_mk_lt
          (Submodule.Quotient.mk (kisljakovExt S u x) : KisljakovSpace S u ⧸ J) hε2
        obtain ⟨e, he⟩ := (Submodule.Quotient.eq J).mp hw
        have hw_eq : w = kisljakovQuot S u (WithLp.toLp 1 (x, e)) := by
          rw [kisljakovQuot_toLp_eq S u hu]
          calc
            w = kisljakovExt S u x + (w - kisljakovExt S u x) := by abel
            _ = kisljakovExt S u x + (kisljakovEmbed S u hu).toLinearMap e := by rw [← he]
            _ = kisljakovExt S u x + kisljakovEmbed S u hu e := rfl
        obtain ⟨z, hz, hnorm_z⟩ := Submodule.Quotient.norm_mk_lt w hε2
        have hmem : z - WithLp.toLp 1 (x, e) ∈ kisljakovKernel S u := by
          apply (Submodule.Quotient.eq (kisljakovKernel S u)).mp
          rw [hz, hw_eq, kisljakovQuot_apply]
        obtain ⟨s, hs⟩ := mem_kisljakovKernel_iff.mp hmem
        have hzfst : z.fst = x + (s : B) := by
          have h1 : (s : B) = z.fst - x := by simpa using congrArg WithLp.fst hs
          calc
            z.fst = x + (z.fst - x) := by abel
            _ = x + (s : B) := by rw [← h1]
        have hmk_x :
            (Submodule.Quotient.mk x : B ⧸ S) = Submodule.Quotient.mk z.fst := by
          rw [hzfst, Submodule.Quotient.eq]
          simp [s.2]
        calc
          ‖(Submodule.Quotient.mk x : B ⧸ S)‖
            = ‖(Submodule.Quotient.mk z.fst : B ⧸ S)‖ := by rw [hmk_x]
          _ ≤ ‖z.fst‖ := Submodule.Quotient.norm_mk_le _ _
          _ ≤ ‖z.fst‖ + ‖z.snd‖ := le_add_of_nonneg_right (norm_nonneg _)
          _ = ‖z‖ := (norm_withLp_one z).symm
          _ < ‖w‖ + ε / 2 := hnorm_z
          _ < ‖(Submodule.Quotient.mk (kisljakovExt S u x) : KisljakovSpace S u ⧸ J)‖ +
                ε / 2 + ε / 2 := by linarith
          _ = ‖(Submodule.Quotient.mk (kisljakovExt S u x) : KisljakovSpace S u ⧸ J)‖ + ε := by
              ring }

@[simp, grind =]
theorem kisljakovQuotientEquiv_apply_mk [CompleteSpace E]
    (S : Submodule 𝕜 B) [IsClosed (S : Set B)] (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) (x : B) :
    kisljakovQuotientEquiv S u hu (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (kisljakovExt S u x) := by rfl

@[simp, grind =]
theorem kisljakovQuotientEquiv_symm_apply_mk_ext [CompleteSpace E]
    (S : Submodule 𝕜 B) [IsClosed (S : Set B)] (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) (x : B) :
    (kisljakovQuotientEquiv S u hu).symm (Submodule.Quotient.mk (kisljakovExt S u x)) =
      Submodule.Quotient.mk x := by rfl

@[simp, grind =]
theorem kisljakovQuotientEquiv_symm_apply_mk_quot [CompleteSpace E]
    (S : Submodule 𝕜 B) [IsClosed (S : Set B)] (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1) (b : B) (e : E) :
    (kisljakovQuotientEquiv S u hu).symm
        (Submodule.Quotient.mk (kisljakovQuot S u (WithLp.toLp 1 (b, e)))) =
      Submodule.Quotient.mk b := by rfl

/-! #### Quotient Operator Descent on `KisljakovSpace` -/

private noncomputable def prodWithLpOneCLM (Q : B →L[𝕜] B) (P : E →L[𝕜] E) :
    WithLp 1 (B × E) →L[𝕜] WithLp 1 (B × E) :=
  ({ toFun := fun z ↦ WithLp.toLp 1 (Q z.fst, P z.snd)
     map_add' := fun z₁ z₂ ↦ by
       rw [WithLp.add_fst, WithLp.add_snd, map_add, map_add, ← Prod.mk_add_mk, WithLp.toLp_add]
     map_smul' := fun c z ↦ by
       rw [WithLp.smul_fst, WithLp.smul_snd, map_smul, map_smul, RingHom.id_apply,
         ← Prod.smul_mk, WithLp.toLp_smul] } :
    WithLp 1 (B × E) →ₗ[𝕜] WithLp 1 (B × E)).mkContinuous (max ‖Q‖ ‖P‖) fun z ↦ by
      change ‖WithLp.toLp 1 (Q z.fst, P z.snd)‖ ≤ max ‖Q‖ ‖P‖ * ‖z‖
      rw [norm_toLp_one, norm_withLp_one]
      calc
        ‖Q z.fst‖ + ‖P z.snd‖
          ≤ ‖Q‖ * ‖z.fst‖ + ‖P‖ * ‖z.snd‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm Q z.fst)
              (ContinuousLinearMap.le_opNorm P z.snd)
        _ ≤ max ‖Q‖ ‖P‖ * ‖z.fst‖ + max ‖Q‖ ‖P‖ * ‖z.snd‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        _ = max ‖Q‖ ‖P‖ * (‖z.fst‖ + ‖z.snd‖) := (mul_add _ _ _).symm

/-- Operator induced on `KisljakovSpace S u` by `Q : B →L[𝕜] B` and `P : E →L[𝕜] E` leaving
the antidiagonal graph of `u` invariant. -/
noncomputable def kisljakovMap (S : Submodule 𝕜 B) (u : S →L[𝕜] E)
    (Q : B →L[𝕜] B) (P : E →L[𝕜] E)
    (hQP : ∀ s : S, ∃ s' : S, Q (s : B) = (s' : B) ∧ P (u s) = u s') :
    KisljakovSpace S u →L[𝕜] KisljakovSpace S u :=
  (kisljakovKernel S u).liftQL
    ((kisljakovKernel S u).mkQL.comp (prodWithLpOneCLM Q P))
    (by
      intro z hz
      obtain ⟨s, rfl⟩ := mem_kisljakovKernel_iff.mp hz
      obtain ⟨s', hs₁, hs₂⟩ := hQP s
      change (kisljakovKernel S u).mkQL (prodWithLpOneCLM Q P (WithLp.toLp 1 ((s : B), -u s))) = 0
      rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change WithLp.toLp 1 (Q (s : B), P (-u s)) ∈ kisljakovKernel S u
      rw [map_neg, hs₁, hs₂]
      exact mem_kisljakovKernel_iff.mpr ⟨s', rfl⟩)

@[simp, grind =]
theorem kisljakovMap_mk (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (Q : B →L[𝕜] B) (P : E →L[𝕜] E)
    (hQP : ∀ s : S, ∃ s' : S, Q (s : B) = (s' : B) ∧ P (u s) = u s') (z : WithLp 1 (B × E)) :
    kisljakovMap S u Q P hQP (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (WithLp.toLp 1 (Q z.fst, P z.snd)) := by rfl

@[simp, grind =]
theorem kisljakovMap_quot (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (Q : B →L[𝕜] B) (P : E →L[𝕜] E)
    (hQP : ∀ s : S, ∃ s' : S, Q (s : B) = (s' : B) ∧ P (u s) = u s') (b : B) (e : E) :
    kisljakovMap S u Q P hQP (kisljakovQuot S u (WithLp.toLp 1 (b, e))) =
      kisljakovQuot S u (WithLp.toLp 1 (Q b, P e)) := by rfl

@[simp, grind =]
theorem kisljakovMap_ext (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (Q : B →L[𝕜] B) (P : E →L[𝕜] E)
    (hQP : ∀ s : S, ∃ s' : S, Q (s : B) = (s' : B) ∧ P (u s) = u s') (b : B) :
    kisljakovMap S u Q P hQP (kisljakovExt S u b) = kisljakovExt S u (Q b) := by
  rw [kisljakovExt_apply, kisljakovMap_quot, map_zero, ← kisljakovExt_apply]

@[simp, grind =]
theorem kisljakovMap_embed (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (hu : ‖u‖ ≤ 1)
    (Q : B →L[𝕜] B) (P : E →L[𝕜] E)
    (hQP : ∀ s : S, ∃ s' : S, Q (s : B) = (s' : B) ∧ P (u s) = u s') (e : E) :
    kisljakovMap S u Q P hQP (kisljakovEmbed S u hu e) = kisljakovEmbed S u hu (P e) := by
  rw [kisljakovEmbed_apply, kisljakovMap_quot, map_zero, ← kisljakovEmbed_apply]

theorem norm_kisljakovMap_le (S : Submodule 𝕜 B) (u : S →L[𝕜] E) (Q : B →L[𝕜] B) (P : E →L[𝕜] E)
    (hQP : ∀ s : S, ∃ s' : S, Q (s : B) = (s' : B) ∧ P (u s) = u s') :
    ‖kisljakovMap S u Q P hQP‖ ≤ max ‖Q‖ ‖P‖ := by
  have hmax : 0 ≤ max ‖Q‖ ‖P‖ := le_max_of_le_left (norm_nonneg Q)
  refine ContinuousLinearMap.opNorm_le_bound _ hmax fun w ↦ ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  by_cases hM : max ‖Q‖ ‖P‖ = 0
  · have hQ0 : Q = 0 :=
      norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hM.le) (norm_nonneg _))
    have hP0 : P = 0 :=
      norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hM.le) (norm_nonneg _))
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (kisljakovKernel S u) w
    rw [kisljakovMap_mk, hM, hQ0, hP0, zero_mul, zero_add]
    have hzero : WithLp.toLp 1 ((0 : B), (0 : E)) = 0 := by simp
    simpa [hzero] using hε
  · have hMpos : 0 < max ‖Q‖ ‖P‖ := lt_of_le_of_ne hmax (Ne.symm hM)
    obtain ⟨z, rfl, hnorm⟩ := Submodule.Quotient.norm_mk_lt w (div_pos hε hMpos)
    have hstep : ‖WithLp.toLp 1 (Q z.fst, P z.snd)‖ ≤ max ‖Q‖ ‖P‖ * ‖z‖ := by
      rw [norm_toLp_one, norm_withLp_one, mul_add]
      exact add_le_add
        ((ContinuousLinearMap.le_opNorm Q z.fst).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        ((ContinuousLinearMap.le_opNorm P z.snd).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    calc
      ‖kisljakovMap S u Q P hQP (Submodule.Quotient.mk z)‖
        ≤ ‖WithLp.toLp 1 (Q z.fst, P z.snd)‖ := by
          rw [kisljakovMap_mk]; exact Submodule.Quotient.norm_mk_le _ _
      _ ≤ max ‖Q‖ ‖P‖ * ‖z‖ := hstep
      _ < max ‖Q‖ ‖P‖ * (‖(Submodule.Quotient.mk z : KisljakovSpace S u)‖ +
            ε / max ‖Q‖ ‖P‖) := mul_lt_mul_of_pos_left hnorm hMpos
      _ = max ‖Q‖ ‖P‖ * ‖(Submodule.Quotient.mk z : KisljakovSpace S u)‖ + ε := by
          rw [mul_add, mul_div_cancel₀ ε hMpos.ne']

theorem kisljakovMap_comp (S : Submodule 𝕜 B) (u : S →L[𝕜] E)
    (Q₁ Q₂ : B →L[𝕜] B) (P₁ P₂ : E →L[𝕜] E)
    (h₁ : ∀ s : S, ∃ s' : S, Q₁ (s : B) = (s' : B) ∧ P₁ (u s) = u s')
    (h₂ : ∀ s : S, ∃ s' : S, Q₂ (s : B) = (s' : B) ∧ P₂ (u s) = u s') :
    (kisljakovMap S u Q₁ P₁ h₁).comp (kisljakovMap S u Q₂ P₂ h₂) =
      kisljakovMap S u (Q₁.comp Q₂) (P₁.comp P₂)
        (fun s ↦ by
          obtain ⟨s₂, hs₂, hu₂⟩ := h₂ s
          obtain ⟨s₁, hs₁, hu₁⟩ := h₁ s₂
          exact ⟨s₁, by simp [hs₂, hs₁], by simp [hu₂, hu₁]⟩) := by
  apply ContinuousLinearMap.ext fun w ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (kisljakovKernel S u) w
  simp

theorem isIdempotentElem_kisljakovMap (S : Submodule 𝕜 B) (u : S →L[𝕜] E)
    (Q : B →L[𝕜] B) (P : E →L[𝕜] E)
    (hQP : ∀ s : S, ∃ s' : S, Q (s : B) = (s' : B) ∧ P (u s) = u s')
    (hQ : IsIdempotentElem Q) (hP : IsIdempotentElem P) :
    IsIdempotentElem (kisljakovMap S u Q P hQP) := by
  change (kisljakovMap S u Q P hQP).comp (kisljakovMap S u Q P hQP) = kisljakovMap S u Q P hQP
  apply ContinuousLinearMap.ext fun w ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (kisljakovKernel S u) w
  have hQz : Q (Q z.fst) = Q z.fst := congrArg (fun T : B →L[𝕜] B ↦ T z.fst) hQ
  have hPz : P (P z.snd) = P z.snd := congrArg (fun T : E →L[𝕜] E ↦ T z.snd) hP
  simp [hQz, hPz]

end Kisljakov

/-! ### Part 3: $\ell^1$-Direct Sum Quotient Isometry -/

section LpOneQuotient

variable {𝕜 : Type*} [RCLike 𝕜]
variable {ι : Type*} {B : ι → Type*} [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace 𝕜 (B i)]

/-- Norm of an element of `lp B 1` as an unconditionally convergent sum of coordinate norms. -/
theorem lp_one_norm_eq_tsum (x : lp B 1) :
    ‖x‖ = ∑' i, ‖x i‖ := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  simpa using lp.norm_eq_tsum_rpow hp x

/-- Coordinate norms of `x : lp B 1` are summable. -/
theorem lp_one_summable_norm (x : lp B 1) :
    Summable (fun i ↦ ‖x i‖) := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  simpa using x.2.summable hp

/-- Submodule `{x ∈ lp B 1 | ∀ i, x i ∈ S i}` of coordinatewise elements in `S`. -/
def lpSubmodule (S : ∀ i, Submodule 𝕜 (B i)) : Submodule 𝕜 (lp B 1) where
  carrier := {x : lp B 1 | ∀ i, x i ∈ S i}
  zero_mem' i := (S i).zero_mem
  add_mem' hx hy i := (S i).add_mem (hx i) (hy i)
  smul_mem' c _ hx i := (S i).smul_mem c (hx i)

theorem lpSubmodule_def (S : ∀ i, Submodule 𝕜 (B i)) :
    (lpSubmodule S : Set (lp B 1)) = {x : lp B 1 | ∀ i, x i ∈ S i} := by rfl

@[simp, grind =]
theorem mem_lpSubmodule_iff {S : ∀ i, Submodule 𝕜 (B i)} {x : lp B 1} :
    x ∈ lpSubmodule S ↔ ∀ i, x i ∈ S i := by rfl

instance instIsClosedLpSubmodule (S : ∀ i, Submodule 𝕜 (B i))
    [hS : ∀ i, IsClosed (S i : Set (B i))] :
    IsClosed (lpSubmodule S : Set (lp B 1)) := by
  have hset :
      (lpSubmodule S : Set (lp B 1)) =
        ⋂ i : ι, (lp.evalCLM (𝕜 := 𝕜) (E := B) (p := 1) i) ⁻¹' (S i : Set (B i)) := by
    ext x
    simp only [SetLike.mem_coe, mem_lpSubmodule_iff, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [hset]
  exact isClosed_iInter fun i ↦ (hS i).preimage (lp.evalCLM (𝕜 := 𝕜) (E := B) (p := 1) i).continuous

/-- Canonical linear isometric equivalence between `lp (fun i ↦ S i) 1` and `lpSubmodule S`. -/
noncomputable def lpSubmoduleEquiv (S : ∀ i, Submodule 𝕜 (B i)) :
    lp (fun i ↦ S i) 1 ≃ₗᵢ[𝕜] lpSubmodule S where
  toFun s :=
    ⟨⟨fun i ↦ (s i : B i), s.2.mono' fun _ ↦ le_rfl⟩, fun i ↦ (s i).2⟩
  invFun x :=
    ⟨fun i ↦ (⟨x.1 i, x.2 i⟩ : S i), x.1.2.mono' fun _ ↦ le_rfl⟩
  left_inv _ := by ext i; rfl
  right_inv _ := by ext i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' s := by
    change ‖(⟨fun i ↦ (s i : B i), _⟩ : lp B 1)‖ = ‖s‖
    rw [lp_one_norm_eq_tsum, lp_one_norm_eq_tsum]
    rfl

@[simp, grind =]
theorem lpSubmoduleEquiv_apply_coe_apply (S : ∀ i, Submodule 𝕜 (B i))
    (s : lp (fun i ↦ S i) 1) (i : ι) :
    ((lpSubmoduleEquiv S s : lp B 1) i) = (s i : B i) := by rfl

@[simp, grind =]
theorem lpSubmoduleEquiv_symm_apply_coe (S : ∀ i, Submodule 𝕜 (B i))
    (x : lpSubmodule S) (i : ι) :
    ((lpSubmoduleEquiv S).symm x i : B i) = (x : lp B 1) i := by rfl

private noncomputable def lpToQuotLM (S : ∀ i, Submodule 𝕜 (B i))
    [∀ i, IsClosed (S i : Set (B i))] :
    lp B 1 →ₗ[𝕜] lp (fun i ↦ B i ⧸ S i) 1 where
  toFun x :=
    ⟨fun i ↦ Submodule.Quotient.mk (x i),
      x.2.mono' fun i ↦ Submodule.Quotient.norm_mk_le (S i) (x i)⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

/-- Canonical linear isometric equivalence identifying `(lp B 1 ⧸ lpSubmodule S)` with
`lp (fun i ↦ B i ⧸ S i) 1` via `(x_i) + ℓ^1(S_i) ↦ (x_i + S_i)`. -/
noncomputable def lpOneQuotientEquiv (S : ∀ i, Submodule 𝕜 (B i))
    [∀ i, IsClosed (S i : Set (B i))] :
    (lp B 1 ⧸ lpSubmodule S) ≃ₗᵢ[𝕜] lp (fun i ↦ B i ⧸ S i) 1 :=
  let fwd : (lp B 1 ⧸ lpSubmodule S) →ₗ[𝕜] lp (fun i ↦ B i ⧸ S i) 1 :=
    (lpSubmodule S).liftQ (lpToQuotLM S) fun x hx ↦ by
      rw [LinearMap.mem_ker]
      ext i
      exact (Submodule.Quotient.mk_eq_zero (S i)).mpr (hx i)
  have hbij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (lpSubmodule S) q
      rw [Submodule.Quotient.mk_eq_zero, mem_lpSubmodule_iff]
      intro i
      rw [← Submodule.Quotient.mk_eq_zero]
      exact congrArg (fun y : lp (fun i ↦ B i ⧸ S i) 1 ↦ y i) hq
    · intro q
      classical
      have hex : ∀ i : ι, ∃ b : B i,
          Submodule.Quotient.mk b = q i ∧ ‖b‖ ≤ 2 * ‖q i‖ := fun i ↦ by
        by_cases hqi : q i = 0
        · exact ⟨0, by simp [hqi], by simp⟩
        · have hpos : 0 < ‖q i‖ := norm_pos_iff.mpr hqi
          obtain ⟨b, hb, hnorm⟩ := Submodule.Quotient.norm_mk_lt (q i) hpos
          exact ⟨b, hb, by linarith⟩
      choose b hb_mk hb_norm using hex
      have hb_mem : Memℓp b 1 := by
        refine memℓp_gen ?_
        rw [ENNReal.toReal_one]
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
          ((lp_one_summable_norm q).mul_left 2)
        simpa using hb_norm i
      refine ⟨Submodule.Quotient.mk ⟨b, hb_mem⟩, ?_⟩
      ext i
      exact hb_mk i
  { toLinearEquiv := LinearEquiv.ofBijective fwd hbij
    norm_map' := fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (lpSubmodule S) q
      change ‖lpToQuotLM S x‖ = ‖(Submodule.Quotient.mk x : lp B 1 ⧸ lpSubmodule S)‖
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨w, hw, hnorm_w⟩ := Submodule.Quotient.norm_mk_lt
          (Submodule.Quotient.mk x : lp B 1 ⧸ lpSubmodule S) hε
        have hfw : lpToQuotLM S x = lpToQuotLM S w := by
          change fwd (Submodule.Quotient.mk x) = fwd (Submodule.Quotient.mk w)
          rw [hw]
        calc
          ‖lpToQuotLM S x‖
            = ‖lpToQuotLM S w‖ := by rw [hfw]
          _ = ∑' i, ‖(Submodule.Quotient.mk (w i) : B i ⧸ S i)‖ := lp_one_norm_eq_tsum _
          _ ≤ ∑' i, ‖w i‖ :=
              Summable.tsum_le_tsum
                (fun i ↦ Submodule.Quotient.norm_mk_le (S i) (w i))
                (lp_one_summable_norm (lpToQuotLM S w))
                (lp_one_summable_norm w)
          _ = ‖w‖ := (lp_one_norm_eq_tsum w).symm
          _ < ‖(Submodule.Quotient.mk x : lp B 1 ⧸ lpSubmodule S)‖ + ε := hnorm_w
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        classical
        let supp : Set ι := Function.support (fun i ↦ ‖x i‖₊)
        have hsupp_cnt : supp.Countable := by
          have hnn : Summable (fun i ↦ ‖x i‖₊) := by
            rw [← NNReal.summable_coe]
            exact lp_one_summable_norm x
          exact Summable.countable_support_nnreal _ hnn
        obtain ⟨g, hg_inj⟩ := hsupp_cnt.exists_injective_nat
        let idx : ι → ℕ := fun i ↦ if hi : i ∈ supp then g ⟨i, hi⟩ else 0
        let δ : ι → ℝ := fun i ↦ if i ∈ supp then (ε / 4) * (1 / 2 : ℝ) ^ idx i else 0
        have hy_ex : ∀ i : ι, ∃ y : B i,
            Submodule.Quotient.mk y = (Submodule.Quotient.mk (x i) : B i ⧸ S i) ∧
              ‖y‖ ≤ ‖(Submodule.Quotient.mk (x i) : B i ⧸ S i)‖ + δ i := fun i ↦ by
          by_cases hi : i ∈ supp
          · have hδpos : 0 < δ i := by simp only [δ, hi, ↓reduceIte]; positivity
            obtain ⟨y, hy, hynorm⟩ := Submodule.Quotient.norm_mk_lt
              (Submodule.Quotient.mk (x i) : B i ⧸ S i) hδpos
            exact ⟨y, hy, hynorm.le⟩
          · have hxi : x i = 0 := by simpa [supp, Function.mem_support] using hi
            exact ⟨0, by simp [hxi], by simp [δ, hi]⟩
        choose y hy_mk hy_norm using hy_ex
        have hδ_sum : ∀ F : Finset ι, ∑ i ∈ F, δ i ≤ ε / 2 := fun F ↦ by
          let F₀ : Finset ι := F.filter (· ∈ supp)
          have hfilter : ∑ i ∈ F, δ i = ∑ i ∈ F₀, (ε / 4) * (1 / 2 : ℝ) ^ idx i :=
            (Finset.sum_filter (· ∈ supp) (fun i ↦ (ε / 4) * (1 / 2 : ℝ) ^ idx i)).symm
          have hinj : Set.InjOn idx (F₀ : Set ι) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
            have hm₁ : i₁ ∈ supp := (Finset.mem_filter.mp hi₁).2
            have hm₂ : i₂ ∈ supp := (Finset.mem_filter.mp hi₂).2
            exact congrArg Subtype.val (hg_inj (by simpa [idx, hm₁, hm₂] using heq))
          have himg :
              ∑ n ∈ F₀.image idx, (ε / 4) * (1 / 2 : ℝ) ^ n =
                ∑ i ∈ F₀, (ε / 4) * (1 / 2 : ℝ) ^ idx i :=
            Finset.sum_image (f := fun n : ℕ ↦ (ε / 4) * (1 / 2 : ℝ) ^ n) hinj
          rw [hfilter, ← himg]
          calc
            ∑ n ∈ F₀.image idx, (ε / 4) * (1 / 2 : ℝ) ^ n
              ≤ ∑' n : ℕ, (ε / 4) * (1 / 2 : ℝ) ^ n :=
                Summable.sum_le_tsum (F₀.image idx) (fun _ _ ↦ by positivity)
                  (summable_geometric_two.mul_left (ε / 4))
            _ = (ε / 4) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
            _ = ε / 2 := by rw [tsum_geometric_two]; ring
        have hy_finset : ∀ F : Finset ι, ∑ i ∈ F, ‖y i‖ ≤ ‖lpToQuotLM S x‖ + ε / 2 := fun F ↦
          (Finset.sum_le_sum fun i _ ↦ hy_norm i).trans <|
            Finset.sum_add_distrib.le.trans <| add_le_add
              ((Summable.sum_le_tsum F (fun _ _ ↦ norm_nonneg _)
                (lp_one_summable_norm (lpToQuotLM S x))).trans_eq
                (lp_one_norm_eq_tsum (lpToQuotLM S x)).symm)
              (hδ_sum F)
        have hy_mem : Memℓp y 1 :=
          memℓp_gen' (C := ‖lpToQuotLM S x‖ + ε / 2) fun F ↦ by simpa using hy_finset F
        let y_lp : lp B 1 := ⟨y, hy_mem⟩
        have hmk_eq :
            (Submodule.Quotient.mk y_lp : lp B 1 ⧸ lpSubmodule S) = Submodule.Quotient.mk x := by
          rw [Submodule.Quotient.eq, mem_lpSubmodule_iff]
          exact fun i ↦ (Submodule.Quotient.eq (S i)).mp (hy_mk i)
        have hynorm_le : ‖y_lp‖ ≤ ‖lpToQuotLM S x‖ + ε / 2 := by
          rw [lp_one_norm_eq_tsum]
          exact Summable.tsum_le_of_sum_le (lp_one_summable_norm y_lp) hy_finset
        have hmk_le : ‖(Submodule.Quotient.mk x : lp B 1 ⧸ lpSubmodule S)‖ ≤ ‖y_lp‖ := by
          rw [← hmk_eq]; exact Submodule.Quotient.norm_mk_le _ _
        linarith }

@[simp, grind =]
theorem lpOneQuotientEquiv_mk_apply (S : ∀ i, Submodule 𝕜 (B i))
    [∀ i, IsClosed (S i : Set (B i))] (x : lp B 1) (i : ι) :
    lpOneQuotientEquiv S (Submodule.Quotient.mk x) i = Submodule.Quotient.mk (x i) := by
  rfl

/-- Single-coordinate linear isometric embedding `E i →ₗᵢ[𝕜] lp E 1`. -/
noncomputable def lp.singleLI {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] (i : ι) :
    E i →ₗᵢ[𝕜] lp E 1 :=
  let _ := Classical.decEq ι
  { toLinearMap := lp.lsingle 1 i
    norm_map' := fun a ↦ lp.norm_single zero_lt_one i a }

@[simp, grind =]
theorem lp.singleLI_apply_self {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (i : ι) (a : E i) :
    lp.singleLI (𝕜 := 𝕜) i a i = a := by
  let _ := Classical.decEq ι
  exact lp.single_apply_self 1 i a

@[simp]
theorem lp.singleLI_apply_ne {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (i : ι) (a : E i) {j : ι} (hij : j ≠ i) :
    lp.singleLI (𝕜 := 𝕜) i a j = 0 := by
  let _ := Classical.decEq ι
  exact lp.single_apply_ne 1 i a hij

@[simp]
theorem lpOneQuotientEquiv_symm_singleLI (S : ∀ i, Submodule 𝕜 (B i))
    [∀ i, IsClosed (S i : Set (B i))] (i : ι) (b : B i) :
    (lpOneQuotientEquiv S).symm (lp.singleLI (𝕜 := 𝕜) i (Submodule.Quotient.mk b)) =
      Submodule.Quotient.mk (lp.singleLI (𝕜 := 𝕜) i b) := by
  apply (lpOneQuotientEquiv S).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext j
  rw [lpOneQuotientEquiv_mk_apply]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

end LpOneQuotient

end Papers.arxiv_2208_08633

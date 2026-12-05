module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahul Hameed K, Albin Mathew, Germina K A,
   Thomas Zaslavsky, "Vector Valued Switching in Signed Graphs", arXiv:2208.00149,
   https://arxiv.org/abs/2208.00149. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00149.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Negative Inner Product (NIP) Sets and Ternary Extremal Functions

This module formalizes the negative inner product (NIP) set machinery from Section 3 of
Shahul Hameed K, Albin Mathew, Germina K A, and Thomas Zaslavsky, *Vector Valued Switching in
Signed Graphs* (`arXiv:2208.00149`), built under standard Lean axioms.

## Main declarations

* **NIP sets**: `IsNIPSet`, `IsNIPOmegaSet`, `isNIPOmegaSet_iff_isNIPSet`.
* **Dimension bound**: `lem4` (Dhamacharoen–Kasempin bound `|W| ≤ dim E + 1`), `IsNIPSet.finite`,
  `lem4_ncard`, `lem4_euclidean`, `lem4_omega`.
* **Extremal functions `ν(k)` and `\bar{ν}(n)`**: `nu`, `nu_le_succ`, `card_le_nu`,
  `exists_isNIPOmegaSet_card_eq_nu`, `exists_isNIPOmegaSet_of_le_nu`, `nu_mono`, `exists_le_nu`,
  `nuBar`, `one_le_nuBar`, `le_nu_nuBar`.
* **Galois equivalence and lower bound**: `lem_NIPnu_iff`, `lem_NIPnu_lower`.
* **Concrete values and table errata**: `nu_one`, `nu_two`, `nu_three`, `nuBar_two`,
  `nuBar_three`, `nuBar_four`, `six_le_nuBar_seven`.
-/

public section

namespace Papers.arxiv_2208_00149

/-! ### 1. Negative Inner Product (NIP) Sets -/

/-- A nonempty subset `W` of a real inner product space is a negative inner product (NIP) set if
`⟪u, v⟫ < 0` for all distinct `u, v ∈ W`. -/
def IsNIPSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Set E) : Prop :=
  W.Nonempty ∧ ∀ ⦃u v : E⦄, u ∈ W → v ∈ W → u ≠ v → @inner ℝ _ _ u v < 0

theorem isNIPSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Set E) :
    IsNIPSet W ↔ W.Nonempty ∧ ∀ ⦃u v : E⦄, u ∈ W → v ∈ W → u ≠ v → @inner ℝ _ _ u v < 0 := by
  rfl

theorem IsNIPSet.nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsNIPSet W) : W.Nonempty :=
  ((isNIPSet_def W).mp hW).1

theorem IsNIPSet.inner_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsNIPSet W) {u v : E} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) :
    @inner ℝ _ _ u v < 0 :=
  ((isNIPSet_def W).mp hW).2 hu hv hne

theorem IsNIPSet.subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W W' : Set E} (hW : IsNIPSet W) (hsub : W' ⊆ W) (hne : W'.Nonempty) : IsNIPSet W' :=
  (isNIPSet_def W').mpr ⟨hne, fun _ _ hu hv h ↦ hW.inner_neg (hsub hu) (hsub hv) h⟩

/-- A finite set `W` of ternary vectors in `Ω^k` is an NIP set in `Ω^k` if it is nonempty, every
vector lies in `Ω^k`, and `dotProd u v < 0` for all distinct `u, v ∈ W`. -/
def IsNIPOmegaSet {k : ℕ} (W : Finset (Fin k → ℤ)) : Prop :=
  W.Nonempty ∧ (∀ v ∈ W, IsOmegaVec v) ∧
    ∀ ⦃u v : Fin k → ℤ⦄, u ∈ W → v ∈ W → u ≠ v → dotProd u v < 0

theorem isNIPOmegaSet_def {k : ℕ} (W : Finset (Fin k → ℤ)) :
    IsNIPOmegaSet W ↔
      W.Nonempty ∧ (∀ v ∈ W, IsOmegaVec v) ∧
        ∀ ⦃u v : Fin k → ℤ⦄, u ∈ W → v ∈ W → u ≠ v → dotProd u v < 0 := by
  rfl

theorem IsNIPOmegaSet.nonempty {k : ℕ} {W : Finset (Fin k → ℤ)} (hW : IsNIPOmegaSet W) :
    W.Nonempty :=
  ((isNIPOmegaSet_def W).mp hW).1

theorem IsNIPOmegaSet.isOmegaVec {k : ℕ} {W : Finset (Fin k → ℤ)} (hW : IsNIPOmegaSet W)
    {v : Fin k → ℤ} (hv : v ∈ W) : IsOmegaVec v :=
  ((isNIPOmegaSet_def W).mp hW).2.1 v hv

theorem IsNIPOmegaSet.dotProd_neg {k : ℕ} {W : Finset (Fin k → ℤ)} (hW : IsNIPOmegaSet W)
    {u v : Fin k → ℤ} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v) : dotProd u v < 0 :=
  ((isNIPOmegaSet_def W).mp hW).2.2 hu hv hne

theorem IsNIPOmegaSet.subset {k : ℕ} {W W' : Finset (Fin k → ℤ)} (hW : IsNIPOmegaSet W)
    (hsub : W' ⊆ W) (hne : W'.Nonempty) : IsNIPOmegaSet W' :=
  (isNIPOmegaSet_def W').mpr
    ⟨hne, fun _ hv ↦ hW.isOmegaVec (hsub hv),
      fun _ _ hu hv h ↦ hW.dotProd_neg (hsub hu) (hsub hv) h⟩

theorem isNIPOmegaSet_singleton {k : ℕ} {v : Fin k → ℤ} (hv : IsOmegaVec v) :
    IsNIPOmegaSet ({v} : Finset (Fin k → ℤ)) := by
  rw [isNIPOmegaSet_def]
  refine ⟨Finset.singleton_nonempty v, ?_, ?_⟩
  · intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact hv
  · intro x y hx hy hne
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
    exact absurd rfl hne

/-- Bridge between the integer dot-product formulation `IsNIPOmegaSet` and the Euclidean inner
product formulation `IsNIPSet`. -/
theorem isNIPOmegaSet_iff_isNIPSet {k : ℕ} (W : Finset (Fin k → ℤ)) :
    IsNIPOmegaSet W ↔
      W.Nonempty ∧ (∀ v ∈ W, IsOmegaVec v) ∧
        IsNIPSet (toEuclidean '' (W : Set (Fin k → ℤ))) := by
  rw [isNIPOmegaSet_def, isNIPSet_def]
  constructor
  · rintro ⟨hne, hΩ, hneg⟩
    refine ⟨hne, hΩ, (Finset.coe_nonempty.mpr hne).image toEuclidean, ?_⟩
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne'
    have huv : u ≠ v := fun h ↦ hne' (congrArg toEuclidean h)
    rw [inner_toEuclidean]
    exact_mod_cast hneg hu hv huv
  · rintro ⟨hne, hΩ, _, hneg⟩
    refine ⟨hne, hΩ, fun u v hu hv huv ↦ ?_⟩
    have hne' : toEuclidean u ≠ toEuclidean v := toEuclidean_injective.ne huv
    have hlt := hneg ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne'
    rw [inner_toEuclidean] at hlt
    exact_mod_cast hlt

/-! ### 2. Dimension Bound for NIP Sets -/

private theorem card_le_finrank_succ_of_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (d : ℕ) (S : Submodule ℝ E), Module.finrank ℝ S ≤ d →
      ∀ (W : Finset E), IsNIPSet (W : Set E) → (∀ w ∈ W, w ∈ S) → W.card ≤ d + 1 := by
  classical
  intro d
  induction d with
  | zero =>
    intro S hS W _ hWS
    have hS0 : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    have hsub : W ⊆ {0} := by
      intro w hw
      have hwS : w ∈ (⊥ : Submodule ℝ E) := hS0 ▸ hWS w hw
      exact Finset.mem_singleton.mpr ((Submodule.mem_bot ℝ).mp hwS)
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ d ih =>
    intro S hS W hW hWS
    by_cases h1 : W.card ≤ 1
    · omega
    have hne : W.Nonempty := Finset.coe_nonempty.mp hW.nonempty
    obtain ⟨w₀, hw₀⟩ := hne
    have herase_ne : (W.erase w₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hw₀]
      omega
    obtain ⟨w₁, hw₁⟩ := herase_ne
    have hw₁_ne : w₁ ≠ w₀ := Finset.ne_of_mem_erase hw₁
    have hw₁_mem : w₁ ∈ W := Finset.mem_of_mem_erase hw₁
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have hlt := hW.inner_neg hw₀ hw₁_mem hw₁_ne.symm
      rw [h0, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    have hw₀_pos : 0 < @inner ℝ _ _ w₀ w₀ := real_inner_self_pos.mpr hw₀_ne
    let H : Submodule ℝ E := S ⊓ (Submodule.span ℝ ({w₀} : Set E))ᗮ
    have hHS : H < S := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro hEq
      have hw₀H : w₀ ∈ H := hEq.symm ▸ hWS w₀ hw₀
      have hw₀_orth : w₀ ∈ (Submodule.span ℝ ({w₀} : Set E))ᗮ := hw₀H.2
      have hzero : @inner ℝ _ _ w₀ w₀ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton w₀))
          hw₀_orth
      linarith
    have hH_dim : Module.finrank ℝ H ≤ d := by
      have hlt : Module.finrank ℝ H < Module.finrank ℝ S :=
        Submodule.finrank_lt_finrank_of_lt hHS
      omega
    let proj : E → E := fun v ↦ v - ((@inner ℝ _ _ v w₀) / (@inner ℝ _ _ w₀ w₀)) • w₀
    have hproj_orth : ∀ v : E, @inner ℝ _ _ (proj v) w₀ = 0 := by
      intro v
      dsimp only [proj]
      rw [inner_sub_left, inner_smul_left]
      simp only [conj_trivial, div_mul_cancel₀ _ (ne_of_gt hw₀_pos), sub_self]
    have hproj_inner : ∀ u v : E,
        @inner ℝ _ _ (proj u) (proj v) =
          @inner ℝ _ _ u v -
            ((@inner ℝ _ _ u w₀) * (@inner ℝ _ _ v w₀)) / (@inner ℝ _ _ w₀ w₀) := by
      intro u v
      have h1 : @inner ℝ _ _ (proj u) (proj v) = @inner ℝ _ _ (proj u) v := by
        dsimp only [proj]
        rw [inner_sub_right, inner_smul_right]
        have h0 : @inner ℝ _ _ (proj u) w₀ = 0 := hproj_orth u
        dsimp only [proj] at h0
        rw [h0, mul_zero, sub_zero]
      rw [h1]
      dsimp only [proj]
      rw [inner_sub_left, inner_smul_left]
      simp only [conj_trivial]
      rw [real_inner_comm w₀ v, div_mul_eq_mul_div]
    have hproj_neg : ∀ ⦃u v : E⦄, u ∈ W.erase w₀ → v ∈ W.erase w₀ → u ≠ v →
        @inner ℝ _ _ (proj u) (proj v) < 0 := by
      intro u v hu hv huv
      rw [hproj_inner]
      have hu_mem : u ∈ W := Finset.mem_of_mem_erase hu
      have hv_mem : v ∈ W := Finset.mem_of_mem_erase hv
      have hu_ne : u ≠ w₀ := Finset.ne_of_mem_erase hu
      have hv_ne : v ≠ w₀ := Finset.ne_of_mem_erase hv
      have h_uv : @inner ℝ _ _ u v < 0 := hW.inner_neg hu_mem hv_mem huv
      have h_uw : @inner ℝ _ _ u w₀ < 0 := hW.inner_neg hu_mem hw₀ hu_ne
      have h_vw : @inner ℝ _ _ v w₀ < 0 := hW.inner_neg hv_mem hw₀ hv_ne
      have h_prod : 0 < ((@inner ℝ _ _ u w₀) * (@inner ℝ _ _ v w₀)) / (@inner ℝ _ _ w₀ w₀) :=
        div_pos (mul_pos_of_neg_of_neg h_uw h_vw) hw₀_pos
      linarith
    have hproj_inj : Set.InjOn proj (W.erase w₀ : Set E) := by
      intro u hu v hv heq
      by_contra huv
      have hlt : @inner ℝ _ _ (proj u) (proj v) < 0 := hproj_neg hu hv huv
      rw [heq] at hlt
      exact not_lt_of_ge (real_inner_self_nonneg (x := proj v)) hlt
    let W' : Finset E := (W.erase w₀).image proj
    have hW'_nip : IsNIPSet (W' : Set E) := by
      rw [isNIPSet_def]
      refine ⟨Finset.coe_nonempty.mpr ⟨proj w₁, Finset.mem_image_of_mem proj hw₁⟩, ?_⟩
      intro x y hx hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (congrArg proj h)
      exact hproj_neg hu hv huv
    have hW'_H : ∀ x ∈ W', x ∈ H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      refine ⟨S.sub_mem (hWS v (Finset.mem_of_mem_erase hv)) (S.smul_mem _ (hWS w₀ hw₀)), ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [inner_smul_left, real_inner_comm (proj v) w₀, hproj_orth v, mul_zero]
    have hcard_W' : W'.card ≤ d + 1 := ih H hH_dim W' hW'_nip hW'_H
    have hcard_eq : W'.card = (W.erase w₀).card := Finset.card_image_of_injOn hproj_inj
    have herase_card : (W.erase w₀).card + 1 = W.card := by
      rw [Finset.card_erase_of_mem hw₀]
      omega
    omega

/-- In a finite-dimensional real inner product space `E`, every finite NIP set has cardinality at
most `Module.finrank ℝ E + 1`. -/
theorem lem4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Finset E) (hW : IsNIPSet (W : Set E)) :
    W.card ≤ Module.finrank ℝ E + 1 := by
  refine card_le_finrank_succ_of_submodule (Module.finrank ℝ E) ⊤ ?_ W hW (fun _ _ ↦ trivial)
  simp [finrank_top]

/-- Every NIP set in a finite-dimensional real inner product space is finite. -/
theorem IsNIPSet.finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (hW : IsNIPSet W) : W.Finite := by
  by_contra hinf
  have hinf' : W.Infinite := hinf
  obtain ⟨F, hFW, hFcard⟩ := hinf'.exists_subset_card_eq (Module.finrank ℝ E + 2)
  have hFne : (F : Set E).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, hFcard]
    omega
  have hFnip : IsNIPSet (F : Set E) := hW.subset hFW hFne
  have hle := lem4 F hFnip
  omega

/-- Set-cardinality form of the NIP dimension bound: `W.ncard ≤ Module.finrank ℝ E + 1`. -/
theorem lem4_ncard {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (hW : IsNIPSet W) :
    W.ncard ≤ Module.finrank ℝ E + 1 := by
  have hfin : W.Finite := hW.finite
  have hcoe : (hfin.toFinset : Set E) = W := hfin.coe_toFinset
  rw [← hcoe, Set.ncard_coe_finset]
  exact lem4 hfin.toFinset (by rwa [hcoe])

/-- Specialization of the NIP dimension bound to `EuclideanSpace ℝ (Fin k)`. -/
theorem lem4_euclidean {k : ℕ} (W : Finset (EuclideanSpace ℝ (Fin k)))
    (hW : IsNIPSet (W : Set (EuclideanSpace ℝ (Fin k)))) :
    W.card ≤ k + 1 := by
  have h := lem4 W hW
  rwa [finrank_euclideanSpace_fin] at h

/-- Every NIP set in `Ω^k` has cardinality at most `k + 1`. -/
theorem lem4_omega {k : ℕ} {W : Finset (Fin k → ℤ)} (hW : IsNIPOmegaSet W) :
    W.card ≤ k + 1 := by
  have hnip : IsNIPSet (toEuclidean '' (W : Set (Fin k → ℤ))) :=
    ((isNIPOmegaSet_iff_isNIPSet W).mp hW).2.2
  have himg : ((W.image toEuclidean : Finset (EuclideanSpace ℝ (Fin k))) :
      Set (EuclideanSpace ℝ (Fin k))) = toEuclidean '' (W : Set (Fin k → ℤ)) := by
    simp
  have hle := lem4_euclidean (W.image toEuclidean) (himg.symm ▸ hnip)
  rwa [Finset.card_image_of_injective W toEuclidean_injective] at hle

/-! ### 3. The Extremal Functions `ν(k)` and `\bar{ν}(n)` -/

/-- The largest cardinality of an NIP set of ternary vectors in `Ω^k`. -/
noncomputable def nu (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ W : Finset (Fin k → ℤ), IsNIPOmegaSet W ∧ W.card = m}

theorem nu_def (k : ℕ) :
    nu k = sSup {m : ℕ | ∃ W : Finset (Fin k → ℤ), IsNIPOmegaSet W ∧ W.card = m} := by rfl

private theorem nu_set_nonempty (k : ℕ) :
    ({m : ℕ | ∃ W : Finset (Fin k → ℤ), IsNIPOmegaSet W ∧ W.card = m}).Nonempty :=
  ⟨1, {(0 : Fin k → ℤ)}, isNIPOmegaSet_singleton (isOmegaVec_zero k), Finset.card_singleton _⟩

private theorem nu_set_bddAbove (k : ℕ) :
    BddAbove {m : ℕ | ∃ W : Finset (Fin k → ℤ), IsNIPOmegaSet W ∧ W.card = m} := by
  refine ⟨k + 1, ?_⟩
  rintro m ⟨W, hW, rfl⟩
  exact lem4_omega hW

/-- `ν(k) ≤ k + 1` for every `k : ℕ`. -/
theorem nu_le_succ (k : ℕ) : nu k ≤ k + 1 := by
  rw [nu_def]
  refine csSup_le (nu_set_nonempty k) ?_
  rintro m ⟨W, hW, rfl⟩
  exact lem4_omega hW

/-- Every NIP set `W` in `Ω^k` satisfies `W.card ≤ ν(k)`. -/
theorem card_le_nu {k : ℕ} {W : Finset (Fin k → ℤ)} (hW : IsNIPOmegaSet W) :
    W.card ≤ nu k := by
  rw [nu_def]
  exact le_csSup (nu_set_bddAbove k) ⟨W, hW, rfl⟩

/-- `1 ≤ ν(k)` for every `k : ℕ` (witnessed by `{0}`). -/
theorem one_le_nu (k : ℕ) : 1 ≤ nu k := by
  have h := card_le_nu (isNIPOmegaSet_singleton (isOmegaVec_zero k))
  simpa using h

/-- There exists an NIP set in `Ω^k` attaining the maximum cardinality `ν(k)`. -/
theorem exists_isNIPOmegaSet_card_eq_nu (k : ℕ) :
    ∃ W : Finset (Fin k → ℤ), IsNIPOmegaSet W ∧ W.card = nu k := by
  rw [nu_def]
  exact Nat.sSup_mem (nu_set_nonempty k) (nu_set_bddAbove k)

/-- For every `1 ≤ n ≤ ν(k)`, there exists an NIP set in `Ω^k` of cardinality `n`. -/
theorem exists_isNIPOmegaSet_of_le_nu {k n : ℕ} (hn : 1 ≤ n) (hle : n ≤ nu k) :
    ∃ W : Finset (Fin k → ℤ), IsNIPOmegaSet W ∧ W.card = n := by
  obtain ⟨W, hW, hcard⟩ := exists_isNIPOmegaSet_card_eq_nu k
  obtain ⟨W', hsub, hcard'⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hle)
  have hne' : W'.Nonempty := by
    rw [← Finset.card_pos, hcard']
    omega
  exact ⟨W', hW.subset hsub hne', hcard'⟩

private def padVec {j k : ℕ} (v : Fin j → ℤ) : Fin k → ℤ :=
  fun i ↦ if h : i.1 < j then v ⟨i.1, h⟩ else 0

private theorem padVec_injective {j k : ℕ} (hjk : j ≤ k) :
    Function.Injective (@padVec j k) := by
  intro u v huv
  funext a
  have h := congrFun huv (Fin.castLE hjk a)
  simpa [padVec, Fin.castLE] using h

private theorem padVec_isOmegaVec {j k : ℕ} {v : Fin j → ℤ} (hv : IsOmegaVec v) :
    IsOmegaVec (@padVec j k v) := by
  rw [isOmegaVec_def] at hv ⊢
  intro i
  dsimp only [padVec]
  split_ifs with h
  · exact hv ⟨i.1, h⟩
  · exact isOmegaCoord_zero

private theorem dotProd_padVec {j k : ℕ} (hjk : j ≤ k) (u v : Fin j → ℤ) :
    dotProd (@padVec j k u) (@padVec j k v) = dotProd u v := by
  rw [dotProd_def, dotProd_def]
  have hfilter :
      ∑ i : Fin k, padVec u i * padVec v i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j), padVec u i * padVec v i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hi
    have hnot : ¬ i.1 < j := by simpa [Finset.mem_filter] using hi
    simp [padVec, hnot]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun (a : Fin j) _ ↦ Fin.castLE hjk a) ?_ ?_ ?_ ?_
  · intro a _
    simp [Fin.castLE]
  · intro a _ b _ h
    exact Fin.castLE_injective hjk h
  · intro i hi
    have hlt : i.1 < j := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro a _
    simp [padVec, Fin.castLE]

/-- `ν` is monotone: padding ternary vectors with zeros preserves the NIP property. -/
theorem nu_mono {j k : ℕ} (hjk : j ≤ k) : nu j ≤ nu k := by
  obtain ⟨W, hW, hcard⟩ := exists_isNIPOmegaSet_card_eq_nu j
  let W' : Finset (Fin k → ℤ) := W.image (@padVec j k)
  have hW' : IsNIPOmegaSet W' := by
    rw [isNIPOmegaSet_def]
    refine ⟨hW.nonempty.image _, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      exact padVec_isOmegaVec (hW.isOmegaVec hv)
    · intro x y hx hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hxy (congrArg padVec h)
      rw [dotProd_padVec hjk]
      exact hW.dotProd_neg hu hv huv
  have hcard' : W'.card = nu j := by
    rw [Finset.card_image_of_injective W (padVec_injective hjk), hcard]
  exact hcard' ▸ card_le_nu hW'

private def nipWitnessVec (n : ℕ) (a : Fin n) : Fin (n * n) → ℤ :=
  fun p ↦
    let ij := finProdFinEquiv.symm p
    if ij.1 < ij.2 then (if a = ij.1 then 1 else if a = ij.2 then -1 else 0) else 0

private theorem nipWitnessVec_isOmegaVec (n : ℕ) (a : Fin n) :
    IsOmegaVec (nipWitnessVec n a) := by
  rw [isOmegaVec_def]
  intro p
  dsimp only [nipWitnessVec]
  split_ifs
  · exact isOmegaCoord_one
  · exact isOmegaCoord_neg_one
  · exact isOmegaCoord_zero
  · exact isOmegaCoord_zero

private theorem dotProd_nipWitnessVec_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    dotProd (nipWitnessVec n a) (nipWitnessVec n b) = -1 := by
  rw [dotProd_def]
  let f : Fin n → Fin n × Fin n → ℤ := fun c ij ↦
    if ij.1 < ij.2 then (if c = ij.1 then 1 else if c = ij.2 then -1 else 0) else 0
  have hsum :
      ∑ p : Fin (n * n), nipWitnessVec n a p * nipWitnessVec n b p =
        ∑ ij : Fin n × Fin n, f a ij * f b ij :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ ↦ rfl)
  rw [hsum]
  rw [Finset.sum_eq_single (a, b)]
  · have hne : b ≠ a := ne_of_gt hab
    simp [f, hab, hne]
  · intro ij _ hij
    rcases ij with ⟨i, j⟩
    dsimp only [f]
    by_cases h1 : i < j
    · simp only [h1, ↓reduceIte]
      by_cases ha1 : a = i
      · subst ha1
        have hba : b ≠ a := ne_of_gt hab
        have hbj : b ≠ j := fun h ↦ hij (by subst h; rfl)
        simp [hba, hbj]
      · by_cases ha2 : a = j
        · subst ha2
          have hbi : b ≠ i := ne_of_gt (lt_trans h1 hab)
          have hba : b ≠ a := ne_of_gt hab
          simp [ha1, hbi, hba]
        · simp [ha1, ha2]
    · simp [h1]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private theorem dotProd_nipWitnessVec_neg {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    dotProd (nipWitnessVec n a) (nipWitnessVec n b) < 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [dotProd_nipWitnessVec_lt h]; omega
  · rw [dotProd_comm, dotProd_nipWitnessVec_lt h]; omega

private theorem nipWitnessVec_injective (n : ℕ) :
    Function.Injective (nipWitnessVec n) := by
  intro a b h
  by_contra hab
  have hlt := dotProd_nipWitnessVec_neg hab
  rw [h] at hlt
  exact not_lt_of_ge (dotProd_self_nonneg (nipWitnessVec n b)) hlt

/-- For every `n : ℕ`, there exists `k ≥ 1` such that `Ω^k` contains an NIP set of size at least
`n`. -/
theorem exists_le_nu (n : ℕ) : ∃ k ≥ 1, n ≤ nu k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, le_rfl, Nat.zero_le _⟩
  refine ⟨n * n, Nat.mul_pos hn hn, ?_⟩
  let W : Finset (Fin (n * n) → ℤ) := Finset.univ.image (nipWitnessVec n)
  have hW : IsNIPOmegaSet W := by
    rw [isNIPOmegaSet_def]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨hne.image _, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
      exact nipWitnessVec_isOmegaVec n a
    · intro u v hu hv huv
      rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h ↦ huv (congrArg (nipWitnessVec n) h)
      exact dotProd_nipWitnessVec_neg hab
  have hcard : W.card = n := by
    rw [Finset.card_image_of_injective _ (nipWitnessVec_injective n), Finset.card_univ,
      Fintype.card_fin]
  exact hcard.symm.trans_le (card_le_nu hW)

/-- The smallest dimension `k ≥ 1` such that `Ω^k` contains an NIP set of size at least `n`. -/
noncomputable def nuBar (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ n ≤ nu k}

theorem nuBar_def (n : ℕ) : nuBar n = sInf {k : ℕ | 1 ≤ k ∧ n ≤ nu k} := by rfl

private theorem nuBar_set_nonempty (n : ℕ) : ({k : ℕ | 1 ≤ k ∧ n ≤ nu k}).Nonempty := by
  obtain ⟨k, hk, h⟩ := exists_le_nu n
  exact ⟨k, hk, h⟩

/-- `1 ≤ \bar{ν}(n)` for every `n : ℕ`. -/
theorem one_le_nuBar (n : ℕ) : 1 ≤ nuBar n := by
  rw [nuBar_def]
  exact (Nat.sInf_mem (nuBar_set_nonempty n)).1

/-- `n ≤ ν(\bar{ν}(n))` for every `n : ℕ`. -/
theorem le_nu_nuBar (n : ℕ) : n ≤ nu (nuBar n) := by
  rw [nuBar_def]
  exact (Nat.sInf_mem (nuBar_set_nonempty n)).2

/-- Minimality of `\bar{ν}(n)`: if `1 ≤ k` and `n ≤ ν(k)`, then `\bar{ν}(n) ≤ k`. -/
theorem nuBar_le {k n : ℕ} (hk : 1 ≤ k) (h : n ≤ nu k) : nuBar n ≤ k := by
  rw [nuBar_def]
  exact Nat.sInf_le ⟨hk, h⟩

/-- `\bar{ν}` is monotone. -/
theorem nuBar_mono {m n : ℕ} (hmn : m ≤ n) : nuBar m ≤ nuBar n :=
  nuBar_le (one_le_nuBar n) (le_trans hmn (le_nu_nuBar n))

/-! ### 4. Equivalence Between `ν` and `\bar{ν}` and Lower Bound -/

/-- For every `k ≥ 1` and `n : ℕ`, `n ≤ ν(k) ↔ \bar{ν}(n) ≤ k`. -/
theorem lem_NIPnu_iff {k n : ℕ} (hk : 1 ≤ k) : n ≤ nu k ↔ nuBar n ≤ k :=
  ⟨nuBar_le hk, fun h ↦ le_trans (le_nu_nuBar n) (nu_mono h)⟩

/-- Lower bound `n - 1 ≤ \bar{ν}(n)` for every `n : ℕ`. -/
theorem lem_NIPnu_lower (n : ℕ) : n - 1 ≤ nuBar n := by
  have h1 := le_nu_nuBar n
  have h2 := nu_le_succ (nuBar n)
  omega

/-! ### 5. Concrete Values and Table Errata -/

/-- `ν(1) = 2`, witnessed by `{![1], ![-1]}`. -/
theorem nu_one : nu 1 = 2 := by
  apply le_antisymm (nu_le_succ 1)
  let v₁ : Fin 1 → ℤ := ![1]
  let v₂ : Fin 1 → ℤ := ![-1]
  let W : Finset (Fin 1 → ℤ) := {v₁, v₂}
  have hne : v₁ ≠ v₂ := by
    intro h
    have := congrFun h 0
    simp [v₁, v₂] at this
  have hW : IsNIPOmegaSet W := by
    rw [isNIPOmegaSet_def]
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro v hv
      rw [isOmegaVec_def]
      intro i
      fin_cases i
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact isOmegaCoord_one
      · exact isOmegaCoord_neg_one
    · intro u v hu hv huv
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · simp [dotProd_def, v₁, v₂]
      · simp [dotProd_def, v₁, v₂]
      · exact absurd rfl huv
  have hcard : W.card = 2 := by
    rw [Finset.card_pair hne]
  have hle := card_le_nu hW
  omega

private theorem no_three_neg_dotProd_two {u0 u1 v0 v1 w0 w1 : ℤ}
    (hu0 : IsOmegaCoord u0) (hu1 : IsOmegaCoord u1)
    (hv0 : IsOmegaCoord v0) (hv1 : IsOmegaCoord v1)
    (hw0 : IsOmegaCoord w0) (hw1 : IsOmegaCoord w1)
    (huv : u0 * v0 + u1 * v1 < 0)
    (huw : u0 * w0 + u1 * w1 < 0)
    (hvw : v0 * w0 + v1 * w1 < 0) : False := by
  have hsq : ∀ {x : ℤ}, IsOmegaCoord x → x * x ≤ 1 := by
    intro x hx
    rw [isOmegaCoord_def] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have h00 : 0 ≤ (u0 + v0 + w0) * (u0 + v0 + w0) := mul_self_nonneg _
  have h01 : 0 ≤ (u1 + v1 + w1) * (u1 + v1 + w1) := mul_self_nonneg _
  have hsum :
      (u0 + v0 + w0) * (u0 + v0 + w0) + (u1 + v1 + w1) * (u1 + v1 + w1) =
        u0 * u0 + u1 * u1 + v0 * v0 + v1 * v1 + w0 * w0 + w1 * w1 +
          2 * (u0 * v0 + u1 * v1) + 2 * (u0 * w0 + u1 * w1) + 2 * (v0 * w0 + v1 * w1) := by
    ring
  have hu0' := hsq hu0
  have hu1' := hsq hu1
  have hv0' := hsq hv0
  have hv1' := hsq hv1
  have hw0' := hsq hw0
  have hw1' := hsq hw1
  have hsum_le : (u0 + v0 + w0) * (u0 + v0 + w0) + (u1 + v1 + w1) * (u1 + v1 + w1) ≤ 0 := by
    linarith
  have hz0 : u0 + v0 + w0 = 0 := by
    have : (u0 + v0 + w0) * (u0 + v0 + w0) = 0 := by linarith
    exact mul_self_eq_zero.mp this
  have hsq_u0 : u0 * u0 = 1 := by linarith
  have hsq_v0 : v0 * v0 = 1 := by linarith
  have hsq_w0 : w0 * w0 = 1 := by linarith
  rw [isOmegaCoord_def] at hu0 hv0 hw0
  rcases hu0 with rfl | rfl | rfl <;> rcases hv0 with rfl | rfl | rfl <;>
    rcases hw0 with rfl | rfl | rfl <;> omega

/-- `ν(2) = 2`: no three ternary vectors in `Ω^2` can have pairwise negative inner products. -/
theorem nu_two : nu 2 = 2 := by
  apply le_antisymm
  · rw [nu_def]
    refine csSup_le (nu_set_nonempty 2) ?_
    rintro m ⟨W, hW, rfl⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hgt
    have hΩu := (isOmegaVec_def u).mp (hW.isOmegaVec hu)
    have hΩv := (isOmegaVec_def v).mp (hW.isOmegaVec hv)
    have hΩw := (isOmegaVec_def w).mp (hW.isOmegaVec hw)
    have h1 : u 0 * v 0 + u 1 * v 1 < 0 := by
      simpa [dotProd_def, Fin.sum_univ_two] using hW.dotProd_neg hu hv huv
    have h2 : u 0 * w 0 + u 1 * w 1 < 0 := by
      simpa [dotProd_def, Fin.sum_univ_two] using hW.dotProd_neg hu hw huw
    have h3 : v 0 * w 0 + v 1 * w 1 < 0 := by
      simpa [dotProd_def, Fin.sum_univ_two] using hW.dotProd_neg hv hw hvw
    exact no_three_neg_dotProd_two (hΩu 0) (hΩu 1) (hΩv 0) (hΩv 1) (hΩw 0) (hΩw 1) h1 h2 h3
  · calc
      2 = nu 1 := nu_one.symm
      _ ≤ nu 2 := nu_mono (by decide)

/-- `ν(3) = 4`, witnessed by `{(-1, 1, 1), (1, -1, 1), (1, 1, -1), (-1, -1, -1)}`. -/
theorem nu_three : nu 3 = 4 := by
  apply le_antisymm (nu_le_succ 3)
  let v₁ : Fin 3 → ℤ := ![-1, 1, 1]
  let v₂ : Fin 3 → ℤ := ![1, -1, 1]
  let v₃ : Fin 3 → ℤ := ![1, 1, -1]
  let v₄ : Fin 3 → ℤ := ![-1, -1, -1]
  let W : Finset (Fin 3 → ℤ) := {v₁, v₂, v₃, v₄}
  have h12 : v₁ ≠ v₂ := fun h ↦ by have := congrFun h 0; simp [v₁, v₂] at this
  have h13 : v₁ ≠ v₃ := fun h ↦ by have := congrFun h 0; simp [v₁, v₃] at this
  have h14 : v₁ ≠ v₄ := fun h ↦ by have := congrFun h 1; simp [v₁, v₄] at this
  have h23 : v₂ ≠ v₃ := fun h ↦ by have := congrFun h 1; simp [v₂, v₃] at this
  have h24 : v₂ ≠ v₄ := fun h ↦ by have := congrFun h 0; simp [v₂, v₄] at this
  have h34 : v₃ ≠ v₄ := fun h ↦ by have := congrFun h 0; simp [v₃, v₄] at this
  have hW : IsNIPOmegaSet W := by
    rw [isNIPOmegaSet_def]
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
    · intro v hv
      rw [isOmegaVec_def]
      intro i
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_neg_one
    · intro u v hu hv huv
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · simp [dotProd_def, Fin.sum_univ_three, v₁, v₂]
      · simp [dotProd_def, Fin.sum_univ_three, v₁, v₃]
      · simp [dotProd_def, Fin.sum_univ_three, v₁, v₄]
      · simp [dotProd_def, Fin.sum_univ_three, v₁, v₂]
      · exact absurd rfl huv
      · simp [dotProd_def, Fin.sum_univ_three, v₂, v₃]
      · simp [dotProd_def, Fin.sum_univ_three, v₂, v₄]
      · simp [dotProd_def, Fin.sum_univ_three, v₁, v₃]
      · simp [dotProd_def, Fin.sum_univ_three, v₂, v₃]
      · exact absurd rfl huv
      · simp [dotProd_def, Fin.sum_univ_three, v₃, v₄]
      · simp [dotProd_def, Fin.sum_univ_three, v₁, v₄]
      · simp [dotProd_def, Fin.sum_univ_three, v₂, v₄]
      · simp [dotProd_def, Fin.sum_univ_three, v₃, v₄]
      · exact absurd rfl huv
  have hcard : W.card = 4 := by
    simp [W, h12, h13, h14, h23, h24, h34]
  have hle := card_le_nu hW
  omega

/-- For any `k ≥ 2` with `k % 4 ≠ 3`, no NIP set in `Ω^k` has cardinality `k + 1`: hence
`ν(k) ≤ k`. -/
theorem nu_le_of_mod_four_ne_three {k : ℕ} (hk : 2 ≤ k) (hmod : k % 4 ≠ 3) : nu k ≤ k := by
  by_contra hgt
  have hle : nu k ≤ k + 1 := nu_le_succ k
  have heq : nu k = k + 1 := by omega
  obtain ⟨W, hW, hcard⟩ := exists_isNIPOmegaSet_card_eq_nu k
  rw [heq] at hcard
  have hsq_le : ∀ v ∈ W, dotProd v v ≤ (k : ℤ) := by
    intro v hv
    rw [dotProd_def]
    calc
      ∑ i : Fin k, v i * v i ≤ ∑ _i : Fin k, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by
        rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hW.isOmegaVec hv) i) with
          h | h | h <;> simp [h]
      _ = (k : ℤ) := by simp
  have hoff_le : ∀ u ∈ W, ∀ v ∈ W.erase u, dotProd u v ≤ -1 := by
    intro u hu v hv
    have hneg := hW.dotProd_neg hu (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
    omega
  have hsum_sq_nonneg : (0 : ℤ) ≤ ∑ j : Fin k, (∑ v ∈ W, v j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_id : (∑ j : Fin k, (∑ v ∈ W, v j) ^ 2) =
      (∑ v ∈ W, dotProd v v) + ∑ u ∈ W, ∑ v ∈ W.erase u, dotProd u v := by
    have h1 : ∀ j : Fin k, (∑ v ∈ W, v j) ^ 2 =
        (∑ v ∈ W, v j * v j) + ∑ u ∈ W, ∑ v ∈ W.erase u, u j * v j := by
      intro j
      rw [sq, Finset.sum_mul_sum]
      have hsplit : ∀ u ∈ W, (∑ v ∈ W, u j * v j) = u j * u j + ∑ v ∈ W.erase u, u j * v j :=
        fun u hu ↦ (Finset.add_sum_erase W (fun v ↦ u j * v j) hu).symm
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp_rw [h1, Finset.sum_add_distrib, dotProd_def]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hdiag_sum : (∑ v ∈ W, dotProd v v) ≤ ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
    calc
      ∑ v ∈ W, dotProd v v ≤ ∑ _v ∈ W, (k : ℤ) := Finset.sum_le_sum hsq_le
      _ = (W.card : ℤ) * (k : ℤ) := by simp
      _ = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by rw [hcard]
  have hoff_sum : (∑ u ∈ W, ∑ v ∈ W.erase u, dotProd u v) ≤ -(((k + 1 : ℕ) : ℤ) * (k : ℤ)) := by
    calc
      ∑ u ∈ W, ∑ v ∈ W.erase u, dotProd u v
          ≤ ∑ u ∈ W, ∑ _v ∈ W.erase u, (-1 : ℤ) :=
        Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hoff_le u hu v hv
      _ = ∑ u ∈ W, -((W.erase u).card : ℤ) := by simp
      _ = ∑ _u ∈ W, -(k : ℤ) := Finset.sum_congr rfl fun u hu ↦ by
        rw [Finset.card_erase_of_mem hu, hcard]; simp
      _ = -(((k + 1 : ℕ) : ℤ) * (k : ℤ)) := by simp [hcard]
  have hdiag_eq : ∀ v ∈ W, dotProd v v = (k : ℤ) := by
    intro v hv
    by_contra hne
    have hlt : dotProd v v < (k : ℤ) := lt_of_le_of_ne (hsq_le v hv) hne
    have hstrict : (∑ u ∈ W, dotProd u u) < ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
      have hrest := Finset.sum_le_sum fun u (hu : u ∈ W.erase v) ↦
        hsq_le u (Finset.mem_of_mem_erase hu)
      have hcard_er : (W.erase v).card = k := by rw [Finset.card_erase_of_mem hv, hcard]; simp
      rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hrest
      rw [← Finset.add_sum_erase W (fun u ↦ dotProd u u) hv]
      push_cast
      linarith
    linarith
  have hoff_eq : ∀ u ∈ W, ∀ v ∈ W.erase u, dotProd u v = -1 := by
    intro u hu v hv
    by_contra hne
    have hlt : dotProd u v < -1 := lt_of_le_of_ne (hoff_le u hu v hv) hne
    have hinner : (∑ w ∈ W.erase u, dotProd u w) < -(k : ℤ) := by
      have hrest := Finset.sum_le_sum fun w (hw : w ∈ (W.erase u).erase v) ↦
        hoff_le u hu w (Finset.mem_of_mem_erase hw)
      have hcard_er : ((W.erase u).erase v).card = k - 1 := by
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hcard]; simp
      rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hrest
      rw [← Finset.add_sum_erase (W.erase u) (fun w ↦ dotProd u w) hv]
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      linarith
    have houter : (∑ x ∈ W, ∑ w ∈ W.erase x, dotProd x w) < -(((k + 1 : ℕ) : ℤ) * (k : ℤ)) := by
      have hrest : (∑ x ∈ W.erase u, ∑ w ∈ W.erase x, dotProd x w) ≤ -(k : ℤ) * (k : ℤ) := by
        calc
          ∑ x ∈ W.erase u, ∑ w ∈ W.erase x, dotProd x w
              ≤ ∑ x ∈ W.erase u, ∑ _w ∈ W.erase x, (-1 : ℤ) :=
            Finset.sum_le_sum fun x hx ↦
              Finset.sum_le_sum fun w hw ↦ hoff_le x (Finset.mem_of_mem_erase hx) w hw
          _ = ∑ x ∈ W.erase u, -((W.erase x).card : ℤ) := by simp
          _ = ∑ _x ∈ W.erase u, -(k : ℤ) := Finset.sum_congr rfl fun x hx ↦ by
            rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hx), hcard]; simp
          _ = -(k : ℤ) * (k : ℤ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hu, hcard]; simp
      rw [← Finset.add_sum_erase W (fun x ↦ ∑ w ∈ W.erase x, dotProd x w) hu]
      push_cast
      linarith
    linarith
  have hpm : ∀ v ∈ W, ∀ j : Fin k, v j = -1 ∨ v j = 1 := by
    intro v hv j
    rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hW.isOmegaVec hv) j) with h | h | h
    · exact Or.inl h
    · exfalso
      have hdot := hdiag_eq v hv
      rw [dotProd_def, ← Finset.add_sum_erase Finset.univ (fun i ↦ v i * v i) (Finset.mem_univ j),
        h, mul_zero, zero_add] at hdot
      have hrest : (∑ i ∈ Finset.univ.erase j, v i * v i) ≤ (k : ℤ) - 1 := by
        calc
          ∑ i ∈ Finset.univ.erase j, v i * v i ≤ ∑ _i ∈ Finset.univ.erase j, (1 : ℤ) :=
            Finset.sum_le_sum fun i _ ↦ by
              rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hW.isOmegaVec hv) i) with
                hi | hi | hi <;> simp [hi]
          _ = ((Finset.univ.erase j).card : ℤ) := by simp
          _ = (k : ℤ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            omega
      linarith
    · exact Or.inr h
  have hcard3 : 2 < W.card := by omega
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hcard3
  have htriple_sum : (∑ j : Fin k, (u j + v j + w j) ^ 2) = 3 * (k : ℤ) - 6 := by
    have hexp : ∀ j : Fin k, (u j + v j + w j) ^ 2 =
        u j * u j + v j * v j + w j * w j + 2 * (u j * v j + v j * w j + w j * u j) := by
      intro j; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← dotProd_def]
    rw [hdiag_eq u hu, hdiag_eq v hv, hdiag_eq w hw,
      hoff_eq u hu v (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
      hoff_eq v hv w (Finset.mem_erase.mpr ⟨hvw.symm, hw⟩),
      hoff_eq w hw u (Finset.mem_erase.mpr ⟨huw, hu⟩)]
    ring
  have hdvd8 : (8 : ℤ) ∣ (∑ j : Fin k, ((u j + v j + w j) ^ 2 - 1)) := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    rcases hpm u hu j with h1 | h1 <;> rcases hpm v hv j with h2 | h2 <;>
      rcases hpm w hw j with h3 | h3 <;> rw [h1, h2, h3] <;> decide
  rw [Finset.sum_sub_distrib, htriple_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hdvd8
  omega

/-- `ν(4) = 4`. -/
theorem nu_four : nu 4 = 4 :=
  le_antisymm (nu_le_of_mod_four_ne_three (by decide) (by decide))
    (calc
      4 = nu 3 := nu_three.symm
      _ ≤ nu 4 := nu_mono (by decide))

private def nu5Vec : Fin 5 → Fin 5 → ℤ
  | 0 => ![0, 1, -1, -1, 1]
  | 1 => ![1, 0, 1, -1, -1]
  | 2 => ![-1, 1, 0, 1, -1]
  | 3 => ![-1, -1, 1, 0, 1]
  | 4 => ![1, -1, -1, 1, 0]

/-- `ν(5) = 5`, witnessed by the five cyclic shifts of `(0, 1, -1, -1, 1)` in `Ω^5`. -/
theorem nu_five : nu 5 = 5 := by
  apply le_antisymm (nu_le_of_mod_four_ne_three (by decide) (by decide))
  let W : Finset (Fin 5 → ℤ) := Finset.univ.image nu5Vec
  have hinj : Function.Injective nu5Vec := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | (exfalso; have h0 := congrFun hab 0; have h1 := congrFun hab 1; simp [nu5Vec] at h0 h1)
  have hW : IsNIPOmegaSet W := by
    rw [isNIPOmegaSet_def]
    refine ⟨Finset.image_nonempty.mpr Finset.univ_nonempty, ?_, ?_⟩
    · intro v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      refine (isOmegaVec_def _).mpr fun i ↦ ?_
      fin_cases a <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_zero | exact isOmegaCoord_neg_one
    · intro u v hu hv huv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      have hab : a ≠ b := fun h ↦ huv (congrArg nu5Vec h)
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd rfl hab
        | (rw [dotProd_def, Fin.sum_univ_five]; decide)
  have hcard : W.card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle := card_le_nu hW
  omega

private theorem even_dotProd_of_even_nonzero {k : ℕ} {u v : Fin k → ℤ}
    (hu : IsOmegaVec u) (hv : IsOmegaVec v)
    (heven : Even (Finset.univ.filter fun j : Fin k ↦ u j ≠ 0 ∧ v j ≠ 0).card) :
    Even (dotProd u v) := by
  rw [dotProd_def]
  let S := Finset.univ.filter fun j : Fin k ↦ u j ≠ 0 ∧ v j ≠ 0
  have hpart : (∑ j : Fin k, u j * v j) = ∑ j ∈ S, u j * v j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hj
    rcases hj with h | h <;> simp [h]
  rw [hpart]
  have hdvd : (2 : ℤ) ∣ ∑ j ∈ S, (u j * v j - 1) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    obtain ⟨hu0, hv0⟩ := (Finset.mem_filter.mp hj).2
    rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hu j) with h1 | h1 | h1 <;>
      rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp hv j) with h2 | h2 | h2
    all_goals first | exact absurd h1 hu0 | exact absurd h2 hv0 | (rw [h1, h2]; decide)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hdvd
  obtain ⟨m, hm⟩ := heven
  change S.card = m + m at hm
  obtain ⟨t, ht⟩ := hdvd
  exact ⟨t + (m : ℤ), by omega⟩

/-- `ν(6) = 5`: no NIP set of size `6` exists in `Ω^6`. -/
theorem nu_six : nu 6 = 5 := by
  apply le_antisymm _ (calc 5 = nu 5 := nu_five.symm
    _ ≤ nu 6 := nu_mono (by decide))
  by_contra hgt
  have hle6 : nu 6 ≤ 6 := nu_le_of_mod_four_ne_three (by decide) (by decide)
  have heq6 : nu 6 = 6 := by omega
  obtain ⟨W, hW, hcard⟩ := exists_isNIPOmegaSet_card_eq_nu 6
  rw [heq6] at hcard
  let zCount : (Fin 6 → ℤ) → ℕ := fun v ↦ (Finset.univ.filter fun j : Fin 6 ↦ v j = 0).card
  have hdot_self : ∀ v ∈ W, dotProd v v = 6 - (zCount v : ℤ) := by
    intro v hv
    rw [dotProd_def]
    have hsplit : (∑ j : Fin 6, v j * v j) =
        ∑ j : Fin 6, (1 - if v j = 0 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hW.isOmegaVec hv) j) with
          h | h | h <;> simp [h]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
    simp [zCount]
  let Z : ℤ := ∑ v ∈ W, (zCount v : ℤ)
  let D : ℤ := ∑ u ∈ W, ∑ v ∈ W.erase u, (-1 - dotProd u v)
  let C : ℤ := ∑ j : Fin 6, (∑ v ∈ W, v j) ^ 2
  have hD_term : ∀ u ∈ W, ∀ v ∈ W.erase u, (0 : ℤ) ≤ -1 - dotProd u v := by
    intro u hu v hv
    have hneg := hW.dotProd_neg hu (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
    omega
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_nonneg : 0 ≤ D :=
    Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦ hD_term u hu v hv
  have hbalance : C + Z + D = 6 := by
    have hsum_id : C = (∑ v ∈ W, dotProd v v) + ∑ u ∈ W, ∑ v ∈ W.erase u, dotProd u v := by
      have h1 : ∀ j : Fin 6, (∑ v ∈ W, v j) ^ 2 =
          (∑ v ∈ W, v j * v j) + ∑ u ∈ W, ∑ v ∈ W.erase u, u j * v j := by
        intro j
        rw [sq, Finset.sum_mul_sum]
        have hsplit : ∀ u ∈ W, (∑ v ∈ W, u j * v j) = u j * u j + ∑ v ∈ W.erase u, u j * v j :=
          fun u hu ↦ (Finset.add_sum_erase W (fun v ↦ u j * v j) hu).symm
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      simp_rw [C, h1, Finset.sum_add_distrib, dotProd_def]
      congr 1
      · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hdiag : (∑ v ∈ W, dotProd v v) = 36 - Z := by
      rw [Finset.sum_congr rfl hdot_self, Finset.sum_sub_distrib, Finset.sum_const, hcard]
      simp [Z]
    have hoff : (∑ u ∈ W, ∑ v ∈ W.erase u, dotProd u v) = -30 - D := by
      have h1 : D = -30 - ∑ u ∈ W, ∑ v ∈ W.erase u, dotProd u v := by
        simp only [D, Finset.sum_sub_distrib]
        have hconst : (∑ u ∈ W, ∑ _v ∈ W.erase u, (-1 : ℤ)) = -30 := by
          have : ∀ u ∈ W, (∑ _v ∈ W.erase u, (-1 : ℤ)) = -5 := fun u hu ↦ by
            rw [Finset.sum_const, Finset.card_erase_of_mem hu, hcard]; decide
          rw [Finset.sum_congr rfl this, Finset.sum_const, hcard]; decide
        rw [hconst]
      omega
    linarith
  let R₀ : Finset (Fin 6 → ℤ) := W.filter fun v ↦ zCount v = 0
  let R₁ : Finset (Fin 6 → ℤ) := W.filter fun v ↦ zCount v ≠ 0
  have hR_card : R₀.card + R₁.card = 6 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := W) (fun v ↦ zCount v = 0)
    change R₀.card + R₁.card = W.card at h1
    omega
  have hZ_ge : (R₁.card : ℤ) ≤ Z := by
    have h1 : (R₁.card : ℤ) ≤ ∑ v ∈ R₁, (zCount v : ℤ) := by
      calc
        (R₁.card : ℤ) = ∑ _v ∈ R₁, (1 : ℤ) := by simp
        _ ≤ ∑ v ∈ R₁, (zCount v : ℤ) := Finset.sum_le_sum fun v hv ↦ by
          have hne : zCount v ≠ 0 := (Finset.mem_filter.mp hv).2
          omega
    have h2 : ∑ v ∈ R₁, (zCount v : ℤ) ≤ Z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    linarith
  have hR0_even : ∀ u ∈ R₀, ∀ v ∈ R₀.erase u, (1 : ℤ) ≤ -1 - dotProd u v := by
    intro u hu v hv
    have huW := (Finset.mem_filter.mp hu).1
    have hvW := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1
    have hu0 : ∀ j : Fin 6, u j ≠ 0 := fun j hj ↦ by
      have hpos : 0 < zCount u :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have := (Finset.mem_filter.mp hu).2
      omega
    have hv0 : ∀ j : Fin 6, v j ≠ 0 := fun j hj ↦ by
      have hpos : 0 < zCount v :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      omega
    have hev : Even (dotProd u v) := even_dotProd_of_even_nonzero (hW.isOmegaVec huW)
      (hW.isOmegaVec hvW) (by
        have hflt : (Finset.univ.filter fun j : Fin 6 ↦ u j ≠ 0 ∧ v j ≠ 0) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ ↦ ⟨hu0 j, hv0 j⟩
        rw [hflt, Finset.card_univ, Fintype.card_fin]
        exact ⟨3, rfl⟩)
    have hneg := hW.dotProd_neg huW hvW (Finset.ne_of_mem_erase hv).symm
    obtain ⟨m, hm⟩ := hev
    omega
  have hD_R0 : (R₀.card : ℤ) * ((R₀.card : ℤ) - 1) ≤
      ∑ u ∈ R₀, ∑ v ∈ R₀.erase u, (-1 - dotProd u v) := by
    calc
      (R₀.card : ℤ) * ((R₀.card : ℤ) - 1)
          = ∑ u ∈ R₀, ∑ _v ∈ R₀.erase u, (1 : ℤ) := by
        have : ∀ u ∈ R₀, (∑ _v ∈ R₀.erase u, (1 : ℤ)) = (R₀.card : ℤ) - 1 := fun u hu ↦ by
          rw [Finset.sum_const, Finset.card_erase_of_mem hu]; simp
          have hpos : 1 ≤ R₀.card := Finset.card_pos.mpr ⟨u, hu⟩
          omega
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ R₀, ∑ v ∈ R₀.erase u, (-1 - dotProd u v) :=
        Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hR0_even u hu v hv
  have hD_split : (∑ u ∈ R₀, ∑ v ∈ R₀.erase u, (-1 - dotProd u v)) ≤ D := by
    refine le_trans (Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase u (Finset.filter_subset _ _))
      (fun v hv _ ↦ hD_term u (Finset.mem_filter.mp hu).1 v hv)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun u hu _ ↦ Finset.sum_nonneg fun v hv ↦ hD_term u hu v hv
  have hr_le2 : R₀.card ≤ 2 := by
    have hineq : (R₁.card : ℤ) + (R₀.card : ℤ) * ((R₀.card : ℤ) - 1) ≤ 6 := by linarith
    have : (R₀.card : ℤ) * ((R₀.card : ℤ) - 1) ≤ (R₀.card : ℤ) := by omega
    nlinarith
  have hdot_nonR0 : ∀ u ∈ W, ∀ v ∈ W.erase u, ¬ (u ∈ R₀ ∧ v ∈ R₀) → dotProd u v = -1 := by
    intro u hu v hv hnot
    by_cases h1 : -1 - dotProd u v = 0
    · omega
    · exfalso
      have hge1 : (1 : ℤ) ≤ -1 - dotProd u v := by have := hD_term u hu v hv; omega
      have hge1' : (1 : ℤ) ≤ -1 - dotProd v u := by
        rw [dotProd_comm]; exact hge1
      have hD_extra : (R₀.card : ℤ) * ((R₀.card : ℤ) - 1) + 2 ≤ D := by
        have hmem_v : v ∈ W := Finset.mem_of_mem_erase hv
        have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        have hu_er_v : u ∈ W.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
        have hpair_ge : ∀ x ∈ W,
            (∑ y ∈ W.erase x, (-1 - dotProd x y)) ≥
              (if x ∈ R₀ then ∑ y ∈ R₀.erase x, (-1 - dotProd x y) else 0) +
              (if x = u then (-1 - dotProd u v) else 0) +
              (if x = v then (-1 - dotProd v u) else 0) := by
          intro x hx
          by_cases hxu : x = u
          · subst x
            simp only [↓reduceIte, huv, add_zero]
            by_cases huR : u ∈ R₀
            · simp only [huR, ↓reduceIte]
              have hvR : v ∉ R₀ := fun h ↦ hnot ⟨huR, h⟩
              have hdisj : v ∉ R₀.erase u := fun h ↦ hvR (Finset.mem_of_mem_erase h)
              have hsub : insert v (R₀.erase u) ⊆ W.erase u := by
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hy'
                · exact hv
                · exact Finset.erase_subset_erase u (Finset.filter_subset _ _) hy'
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun y hy _ ↦ hD_term u hu y hy)
              rw [Finset.sum_insert hdisj] at hsum
              linarith
            · simp only [huR, ↓reduceIte, zero_add]
              exact Finset.single_le_sum (fun y hy ↦ hD_term u hu y hy) hv
          · by_cases hxv : x = v
            · subst x
              simp only [hxu, ↓reduceIte, add_zero]
              by_cases hvR : v ∈ R₀
              · simp only [hvR, ↓reduceIte]
                have huR : u ∉ R₀ := fun h ↦ hnot ⟨h, hvR⟩
                have hdisj : u ∉ R₀.erase v := fun h ↦ huR (Finset.mem_of_mem_erase h)
                have hsub : insert u (R₀.erase v) ⊆ W.erase v := by
                  intro y hy
                  rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact hu_er_v
                  · exact Finset.erase_subset_erase v (Finset.filter_subset _ _) hy'
                have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun y hy _ ↦ hD_term v hmem_v y hy)
                rw [Finset.sum_insert hdisj] at hsum
                linarith
              · simp only [hvR, ↓reduceIte, zero_add]
                exact Finset.single_le_sum (fun y hy ↦ hD_term v hmem_v y hy) hu_er_v
            · simp only [hxu, hxv, ↓reduceIte, add_zero]
              by_cases hxR : x ∈ R₀
              · simp only [hxR, ↓reduceIte]
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.erase_subset_erase x (Finset.filter_subset _ _))
                  (fun y hy _ ↦ hD_term x hx y hy)
              · simp only [hxR, ↓reduceIte]
                exact Finset.sum_nonneg fun y hy ↦ hD_term x hx y hy
        have htot := Finset.sum_le_sum hpair_ge
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hu, hmem_v, ↓reduceIte] at htot
        have hR0_sum : (∑ x ∈ W, if x ∈ R₀ then ∑ y ∈ R₀.erase x, (-1 - dotProd x y) else 0) =
            ∑ x ∈ R₀, ∑ y ∈ R₀.erase x, (-1 - dotProd x y) := by
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp [R₀]
        rw [hR0_sum] at htot
        linarith
      have hlim : (R₁.card : ℤ) + (R₀.card : ℤ) * ((R₀.card : ℤ) - 1) + 2 ≤ 6 := by linarith
      have hr012 : R₀.card = 0 ∨ R₀.card = 1 ∨ R₀.card = 2 := by omega
      rcases hr012 with hr | hr | hr
      · rw [hr] at hlim hR_card; norm_num at hlim; omega
      · rw [hr] at hlim hR_card; norm_num at hlim; omega
      · rw [hr] at hlim hR_card; norm_num at hlim; omega
  have hz1 : ∀ w ∈ R₁, zCount w = 1 := by
    intro w hw
    have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
    have hge1 : 1 ≤ zCount w := Nat.pos_of_ne_zero (Finset.mem_filter.mp hw).2
    by_contra hne1
    have hge2 : 2 ≤ zCount w := by omega
    have hZ_ge' : (R₁.card : ℤ) + 1 ≤ Z := by
      have h1 : ∑ v ∈ R₁, (zCount v : ℤ) ≥ (R₁.card : ℤ) + 1 := by
        rw [← Finset.add_sum_erase R₁ (fun v ↦ (zCount v : ℤ)) hw]
        have hrest : (R₁.card : ℤ) - 1 ≤ ∑ v ∈ R₁.erase w, (zCount v : ℤ) := by
          calc
            (R₁.card : ℤ) - 1 = ((R₁.erase w).card : ℤ) := by
              rw [Finset.card_erase_of_mem hw]; have := Finset.card_pos.mpr ⟨w, hw⟩; omega
            _ = ∑ _v ∈ R₁.erase w, (1 : ℤ) := by simp
            _ ≤ ∑ v ∈ R₁.erase w, (zCount v : ℤ) := Finset.sum_le_sum fun v hv ↦ by
              have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2; omega
        omega
      have h2 : ∑ v ∈ R₁, (zCount v : ℤ) ≤ Z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      linarith
    have hr1 : R₀.card = 1 := by
      have hlim : (R₁.card : ℤ) + 1 + (R₀.card : ℤ) * ((R₀.card : ℤ) - 1) ≤ 6 := by linarith
      have hr012 : R₀.card = 0 ∨ R₀.card = 1 ∨ R₀.card = 2 := by omega
      rcases hr012 with hr | hr | hr
      · rw [hr] at hlim hR_card; norm_num at hlim; omega
      · exact hr
      · rw [hr] at hlim hR_card; norm_num at hlim; omega
    have hZ6 : Z = 6 := by
      have : (R₁.card : ℤ) = 5 := by omega
      linarith
    have hzw2 : zCount w = 2 := by
      have h1 : ∑ v ∈ R₁, (zCount v : ℤ) ≤ Z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      rw [← Finset.add_sum_erase R₁ (fun v ↦ (zCount v : ℤ)) hw] at h1
      have hrest : 4 ≤ ∑ v ∈ R₁.erase w, (zCount v : ℤ) := by
        calc
          (4 : ℤ) = ((R₁.erase w).card : ℤ) := by
            rw [Finset.card_erase_of_mem hw]; omega
          _ = ∑ _v ∈ R₁.erase w, (1 : ℤ) := by simp
          _ ≤ ∑ v ∈ R₁.erase w, (zCount v : ℤ) := Finset.sum_le_sum fun v hv ↦ by
            have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2; omega
      omega
    obtain ⟨u, huR⟩ := Finset.card_pos.mp (by omega : 0 < R₀.card)
    have huW : u ∈ W := (Finset.mem_filter.mp huR).1
    have hu0 : ∀ j : Fin 6, u j ≠ 0 := fun j hj ↦ by
      have hpos : 0 < zCount u :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have := (Finset.mem_filter.mp huR).2
      omega
    have huw : u ≠ w := fun h ↦ by
      rw [h] at huR
      have := (Finset.mem_filter.mp huR).2
      omega
    have hdot_uw : dotProd u w = -1 :=
      hdot_nonR0 u huW w (Finset.mem_erase.mpr ⟨huw.symm, hwW⟩) (fun h ↦ by
        have := (Finset.mem_filter.mp h.2).2; omega)
    have hev : Even (dotProd u w) := even_dotProd_of_even_nonzero (hW.isOmegaVec huW)
      (hW.isOmegaVec hwW) (by
        have hflt : (Finset.univ.filter fun j : Fin 6 ↦ u j ≠ 0 ∧ w j ≠ 0) =
            Finset.univ.filter fun j : Fin 6 ↦ w j ≠ 0 := by
          ext j; simp [hu0 j]
        rw [hflt]
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 6))) (fun j ↦ w j = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at hcomp
        have h4 : (Finset.univ.filter fun j : Fin 6 ↦ w j ≠ 0).card = 4 := by
          change zCount w + (Finset.univ.filter fun j : Fin 6 ↦ w j ≠ 0).card = 6 at hcomp
          omega
        rw [h4]; exact ⟨2, rfl⟩)
    obtain ⟨m, hm⟩ := hev
    omega
  have hR1_ne : R₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w₀, hw₀⟩ := hR1_ne
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (hz1 w₀ hw₀)
  have hw₀_z : w₀ j₀ = 0 := by
    have : j₀ ∈ Finset.univ.filter fun j : Fin 6 ↦ w₀ j = 0 := by rw [hj₀]; simp
    exact (Finset.mem_filter.mp this).2
  have hall_z : ∀ w ∈ R₁, w j₀ = 0 := by
    intro w hw
    by_cases hww : w = w₀
    · exact hww ▸ hw₀_z
    · obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp (hz1 w hw)
      have hw_z : w j₁ = 0 := by
        have : j₁ ∈ Finset.univ.filter fun j : Fin 6 ↦ w j = 0 := by rw [hj₁]; simp
        exact (Finset.mem_filter.mp this).2
      by_contra hne0
      have hj_ne : j₀ ≠ j₁ := fun h ↦ hne0 (h ▸ hw_z)
      have hflt : (Finset.univ.filter fun j : Fin 6 ↦ w₀ j ≠ 0 ∧ w j ≠ 0) =
          (Finset.univ.erase j₀).erase j₁ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        have h0 : w₀ j = 0 ↔ j = j₀ := by
          constructor
          · intro h
            have : j ∈ Finset.univ.filter fun i : Fin 6 ↦ w₀ i = 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
            rw [hj₀, Finset.mem_singleton] at this; exact this
          · rintro rfl; exact hw₀_z
        have h1 : w j = 0 ↔ j = j₁ := by
          constructor
          · intro h
            have : j ∈ Finset.univ.filter fun i : Fin 6 ↦ w i = 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
            rw [hj₁, Finset.mem_singleton] at this; exact this
          · rintro rfl; exact hw_z
        tauto
      have hcard4 : (Finset.univ.filter fun j : Fin 6 ↦ w₀ j ≠ 0 ∧ w j ≠ 0).card = 4 := by
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j₁⟩),
          Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      have hev := even_dotProd_of_even_nonzero (hW.isOmegaVec (Finset.mem_filter.mp hw₀).1)
        (hW.isOmegaVec (Finset.mem_filter.mp hw).1) (by rw [hcard4]; exact ⟨2, rfl⟩)
      have hdot := hdot_nonR0 w₀ (Finset.mem_filter.mp hw₀).1 w
        (Finset.mem_erase.mpr ⟨hww, (Finset.mem_filter.mp hw).1⟩)
        (fun h ↦ by have := (Finset.mem_filter.mp h.1).2; have := hz1 w₀ hw₀; omega)
      obtain ⟨m, hm⟩ := hev
      omega
  -- Restrict W to the 5 coordinates other than j₀
  let e : Fin 5 ≃ {j : Fin 6 // j ≠ j₀} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
  let proj : (Fin 6 → ℤ) → (Fin 5 → ℤ) := fun v i ↦ v (e i).1
  have hproj_dot : ∀ u v : Fin 6 → ℤ, dotProd (proj u) (proj v) = dotProd u v - u j₀ * v j₀ := by
    intro u v
    rw [dotProd_def, dotProd_def]
    have hsum : (∑ i : Fin 5, u (e i).1 * v (e i).1) =
        ∑ j ∈ Finset.univ.erase j₀, u j * v j := by
      rw [Equiv.sum_comp e (fun x : {j : Fin 6 // j ≠ j₀} ↦ u x.1 * v x.1)]
      refine Finset.sum_bij (fun x _ ↦ x.1)
        (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsum, ← Finset.add_sum_erase Finset.univ (fun j ↦ u j * v j) (Finset.mem_univ j₀)]
    ring
  have hproj_neg : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → dotProd (proj u) (proj v) < 0 := by
    intro u hu v hv huv
    rw [hproj_dot]
    by_cases huR : u ∈ R₁
    · rw [hall_z u huR, zero_mul, sub_zero]
      exact hW.dotProd_neg hu hv huv
    · by_cases hvR : v ∈ R₁
      · rw [hall_z v hvR, mul_zero, sub_zero]
        exact hW.dotProd_neg hu hv huv
      · have huR0 : u ∈ R₀ := Finset.mem_filter.mpr ⟨hu, by
          simp only [R₁, Finset.mem_filter, hu, true_and, not_not] at huR; exact huR⟩
        have hvR0 : v ∈ R₀ := Finset.mem_filter.mpr ⟨hv, by
          simp only [R₁, Finset.mem_filter, hv, true_and, not_not] at hvR; exact hvR⟩
        have hR0_eq : R₀ = {u, v} := by
          have hsub : ({u, v} : Finset _) ⊆ R₀ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard2 : ({u, v} : Finset _).card = 2 := Finset.card_pair huv
          have hR0_ge : 2 ≤ R₀.card := hcard2 ▸ Finset.card_le_card hsub
          have hR0_2 : R₀.card = 2 := le_antisymm hr_le2 hR0_ge
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hR0_card2 : R₀.card = 2 := by rw [hR0_eq, Finset.card_pair huv]
        have hC0 : C = 0 := by
          have hD2 : 2 ≤ D := by
            have : (R₀.card : ℤ) * ((R₀.card : ℤ) - 1) = 2 := by rw [hR0_card2]; decide
            linarith
          linarith
        have hcj0 : ∑ x ∈ W, x j₀ = 0 := by
          have hsq0 : (∑ x ∈ W, x j₀) ^ 2 = 0 := by
            have hsingle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (∑ x ∈ W, x j))
              (Finset.mem_univ j₀)
            have hle0 : (∑ x ∈ W, x j₀) ^ 2 ≤ 0 := by linarith
            exact le_antisymm hle0 (sq_nonneg _)
          exact sq_eq_zero_iff.mp hsq0
        have huv_sum0 : u j₀ + v j₀ = 0 := by
          have hpart : (∑ x ∈ W, x j₀) = ∑ x ∈ R₀, x j₀ := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx0 ↦ ?_
            have hx1 : x ∈ R₁ := Finset.mem_filter.mpr ⟨hx, fun h ↦
              hx0 (Finset.mem_filter.mpr ⟨hx, h⟩)⟩
            exact hall_z x hx1
          rw [hpart, hR0_eq, Finset.sum_pair huv] at hcj0
          exact hcj0
        have hu_nz : u j₀ ≠ 0 := fun h ↦ by
          have hpos : 0 < zCount u :=
            Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h⟩⟩
          have := (Finset.mem_filter.mp huR0).2; omega
        have huv_prod : u j₀ * v j₀ = -1 := by
          rcases (isOmegaCoord_def _).mp ((isOmegaVec_def _).mp (hW.isOmegaVec hu) j₀) with
            h | h | h
          · have hv1 : v j₀ = 1 := by omega
            rw [h, hv1]; decide
          · exact absurd h hu_nz
          · have hv1 : v j₀ = -1 := by omega
            rw [h, hv1]; decide
        have hdot_le_neg2 : dotProd u v ≤ -2 := by
          have := hR0_even u huR0 v (Finset.mem_erase.mpr ⟨huv.symm, hvR0⟩)
          omega
        omega
  have hproj_inj : Set.InjOn proj W := by
    intro u hu v hv heq
    by_contra huv
    have hneg := hproj_neg u hu v hv huv
    rw [heq] at hneg
    have hnn := dotProd_self_nonneg (proj v)
    omega
  let W' : Finset (Fin 5 → ℤ) := W.image proj
  have hW' : IsNIPOmegaSet W' := by
    rw [isNIPOmegaSet_def]
    refine ⟨Finset.image_nonempty.mpr hW.nonempty, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (isOmegaVec_def _).mpr fun i ↦ (isOmegaVec_def _).mp (hW.isOmegaVec hu) (e i).1
    · intro x y hx hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hproj_neg u hu v hv (fun h ↦ hxy (congrArg proj h))
  have hcard' : W'.card = 6 := by
    rw [Finset.card_image_of_injOn hproj_inj, hcard]
  have hle5 : W'.card ≤ nu 5 := card_le_nu hW'
  rw [nu_five, hcard'] at hle5
  omega

private def hadamard7Vec : Fin 8 → Fin 7 → ℤ
  | 0 => ![1, 1, 1, 1, 1, 1, 1]
  | 1 => ![-1, 1, -1, 1, -1, 1, -1]
  | 2 => ![1, -1, -1, 1, 1, -1, -1]
  | 3 => ![-1, -1, 1, 1, -1, -1, 1]
  | 4 => ![1, 1, 1, -1, -1, -1, -1]
  | 5 => ![-1, 1, -1, -1, 1, -1, 1]
  | 6 => ![1, -1, -1, -1, -1, 1, 1]
  | 7 => ![-1, -1, 1, -1, 1, 1, -1]

/-- `ν(7) = 8`, witnessed by the eight rows of the normalized Sylvester Hadamard matrix of order
`8` with its initial all-ones column removed. -/
theorem nu_seven : nu 7 = 8 := by
  apply le_antisymm (nu_le_succ 7)
  let W : Finset (Fin 7 → ℤ) := Finset.univ.image hadamard7Vec
  have hinj : Function.Injective hadamard7Vec := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first
      | rfl
      | (exfalso; have h0 := congrFun hab 0; have h1 := congrFun hab 1; have h3 := congrFun hab 3
         simp [hadamard7Vec] at h0 h1 h3)
  have hW : IsNIPOmegaSet W := by
    rw [isNIPOmegaSet_def]
    refine ⟨Finset.image_nonempty.mpr Finset.univ_nonempty, ?_, ?_⟩
    · intro v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      refine (isOmegaVec_def _).mpr fun i ↦ ?_
      fin_cases a <;> fin_cases i <;>
        first | exact isOmegaCoord_one | exact isOmegaCoord_neg_one
    · intro u v hu hv huv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      have hab : a ≠ b := fun h ↦ huv (congrArg hadamard7Vec h)
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd rfl hab
        | (rw [dotProd_def, Fin.sum_univ_seven]; decide)
  have hcard : W.card = 8 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle := card_le_nu hW
  omega

/-- `\bar{ν}(0) = 1`. -/
theorem nuBar_zero : nuBar 0 = 1 :=
  le_antisymm (nuBar_le le_rfl (Nat.zero_le _)) (one_le_nuBar 0)

/-- `\bar{ν}(1) = 1`. -/
theorem nuBar_one : nuBar 1 = 1 :=
  le_antisymm (nuBar_le le_rfl (one_le_nu 1)) (one_le_nuBar 1)

/-- `\bar{ν}(2) = 1` since `ν(1) = 2`. -/
theorem nuBar_two : nuBar 2 = 1 :=
  le_antisymm (nuBar_le le_rfl (by rw [nu_one])) (one_le_nuBar 2)

/-- `\bar{ν}(3) = 3` since `ν(2) = 2 < 3 ≤ 4 = ν(3)`. -/
theorem nuBar_three : nuBar 3 = 3 := by
  apply le_antisymm (nuBar_le (by decide) (by rw [nu_three]; decide))
  by_contra hlt
  have hle : nuBar 3 ≤ 2 := by omega
  have h3 := (lem_NIPnu_iff (by decide : 1 ≤ 2)).mpr hle
  rw [nu_two] at h3
  omega

/-- `\bar{ν}(4) = 3` since `ν(2) = 2 < 4 = ν(3)`. -/
theorem nuBar_four : nuBar 4 = 3 :=
  le_antisymm (nuBar_le (by decide) (by rw [nu_three])) (lem_NIPnu_lower 4)

/-- `\bar{ν}(5) = 5` since `ν(4) = 4 < 5 = ν(5)`. -/
theorem nuBar_five : nuBar 5 = 5 := by
  apply le_antisymm (nuBar_le (by decide) (by rw [nu_five]))
  by_contra hlt
  have hle : nuBar 5 ≤ 4 := by omega
  have h5 := (lem_NIPnu_iff (by decide : 1 ≤ 4)).mpr hle
  rw [nu_four] at h5
  omega

/-- `\bar{ν}(6) = 7` since `ν(6) = 5 < 6 ≤ 8 = ν(7)`. -/
theorem nuBar_six : nuBar 6 = 7 := by
  apply le_antisymm (nuBar_le (by decide) (by rw [nu_seven]; decide))
  by_contra hlt
  have hle : nuBar 6 ≤ 6 := by omega
  have h6 := (lem_NIPnu_iff (by decide : 1 ≤ 6)).mpr hle
  rw [nu_six] at h6
  omega

/-- `\bar{ν}(7) = 7` since `ν(6) = 5 < 7 ≤ 8 = ν(7)`. -/
theorem nuBar_seven : nuBar 7 = 7 := by
  apply le_antisymm (nuBar_le (by decide) (by rw [nu_seven]; decide))
  by_contra hlt
  have hle : nuBar 7 ≤ 6 := by omega
  have h7 := (lem_NIPnu_iff (by decide : 1 ≤ 6)).mpr hle
  rw [nu_six] at h7
  omega

/-- `\bar{ν}(8) = 7` since `ν(6) = 5 < 8 = ν(7)`. -/
theorem nuBar_eight : nuBar 8 = 7 :=
  le_antisymm (nuBar_le (by decide) (by rw [nu_seven])) (lem_NIPnu_lower 8)

/-- `6 ≤ \bar{ν}(7)` directly from `\bar{ν}(n) ≥ n - 1`. -/
theorem six_le_nuBar_seven : 6 ≤ nuBar 7 :=
  lem_NIPnu_lower 7

end Papers.arxiv_2208_00149

end

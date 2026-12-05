module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14100.RowSpaceRank

/-!
# Explicit Block-Matrix Coding Scheme

This module formalizes the explicit block-matrix coding scheme of
Simon R. Blackburn and Jessica Claridge, *The Capacity of a Finite Field Matrix Channel*
(`arXiv:2210.14100`), including the optimal message dimensions $(x, y)$, the $(m - t)$-dimensional
support subspace $V$, the block encoder and row-space decoder, deterministic subspace recovery, and
simultaneous all-message decoding reliability as $q \to \infty$.

## Main declarations

- `codingDimX`, `codingDimX_def`, `codingDimY`, `codingDimY_def`, `codingDimX_add_codingDimY`,
  `add_codingDimX_le_left`, `add_codingDimX_le_right`, `codingDimX_mul_codingDimY_eq`: optimal
  message dimensions $(x, y)$ in the regimes $2n \le m + t$ and $m + t < 2n$, and product identity.
- `codingSubspace`, `codingSubspace_def`, `mem_codingSubspace_iff`, `codingSubspaceEquiv`,
  `codingSubspaceEquiv_apply`, `codingSubspaceEquiv_symm_apply`, `finrank_codingSubspace`,
  `codingEncode`, `codingEncode_def`, `rowSpace_codingEncode_le`, `rank_codingEncode`,
  `rowSpace_codingEncode_injective`, `codingEncode_injective`: the $(m - t)$-dimensional support
  subspace $V$ and injective block encoder.
- `codingDecode`, `codingDecode_def`, `codingDecode_eq_some_iff`,
  `rowSpace_gl_mul_add_inf_codingSubspace`, `codingDecode_gl_mul_add_eq_some`,
  `probCodingSuccess`, `probCodingSuccess_def`, `le_probCodingSuccess`,
  `tendsto_coding_scheme_success_primePow`: row-space decoder, exact recovery, finite-$q$
  reliability lower bound, and simultaneous all-message decoding reliability as $q \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2210.14100`):
  - : `codingDimX`, `codingDimY`, `codingDimX_mul_codingDimY_eq`,
    `codingSubspace`, `finrank_codingSubspace`, `codingEncode`, `rank_codingEncode`,
    `codingEncode_injective`, `codingDecode`, `codingDecode_gl_mul_add_eq_some`,
    `le_probCodingSuccess`, `tendsto_coding_scheme_success_primePow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_14100

open Filter Topology
open scoped BigOperators ENNReal Matrix

section InternalHelpers

private lemma nonempty_submodule_finrank_eq {F : Type*} [Field F] {m k : ℕ} (hk : k ≤ m) :
    Nonempty {U : Submodule F (Fin m → F) // Module.finrank F U = k} := by
  have htop : k ≤ Module.finrank F (⊤ : Submodule F (Fin m → F)) := by
    rwa [finrank_top, Module.finrank_fin_fun]
  obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin m → F)) htop
  exact ⟨⟨U, hU⟩⟩

private lemma toReal_toOuterMeasure_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [DecidablePred (· ∈ s)] :
    ((PMF.uniformFintype α).toOuterMeasure s).toReal =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  have hsum : (PMF.uniformFintype α).toOuterMeasure s =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    trans ∑ x ∈ Finset.univ.filter (· ∈ s), (Fintype.card α : ℝ≥0∞)⁻¹
    · rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hxs : x ∈ s <;> simp [hxs]
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma toReal_toOuterMeasure_uniformFintype_le_one {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) : ((PMF.uniformFintype α).toOuterMeasure s).toReal ≤ 1 := by
  classical
  rw [toReal_toOuterMeasure_uniformFintype, div_le_one (by positivity)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

private lemma uniformFintype_congr_fintype {α : Type*} [Nonempty α] (i₁ i₂ : Fintype α)
    (s : Set α) :
    ((@PMF.uniformFintype α i₁ _).toOuterMeasure s).toReal =
      ((@PMF.uniformFintype α i₂ _).toOuterMeasure s).toReal := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma uniformFintype_prod_right_invariant {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (p : α → Prop) :
    ((PMF.uniformFintype (α × β)).toOuterMeasure {q | p q.1}).toReal =
      ((PMF.uniformFintype α).toOuterMeasure {a | p a}).toReal := by
  classical
  rw [toReal_toOuterMeasure_uniformFintype, toReal_toOuterMeasure_uniformFintype]
  have hfilt : (Finset.univ.filter (· ∈ {q : α × β | p q.1})) =
      (Finset.univ.filter (· ∈ {a : α | p a})) ×ˢ (Finset.univ : Finset β) := by ext ⟨a, b⟩; simp
  have hb_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by positivity
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hb_pos.ne']

private lemma fiber_prob_ge_mul {α β : Type*} {γ : β → Type*}
    [Fintype α] [Fintype β] [Nonempty β] [∀ b, Fintype (γ b)]
    (e : α ≃ Σ b : β, γ b) {C : ℕ} (hC_pos : 0 < C) (hC : ∀ b : β, Fintype.card (γ b) = C)
    (goodB : Finset β) (goodA : α → Prop) [DecidablePred goodA] {c : ℝ}
    (hfib : ∀ b ∈ goodB,
      c ≤ ((Finset.univ.filter fun y : γ b ↦ goodA (e.symm ⟨b, y⟩)).card : ℝ) / (C : ℝ)) :
    ((goodB.card : ℝ) / (Fintype.card β : ℝ)) * c ≤
      ((Finset.univ.filter goodA).card : ℝ) / (Fintype.card α : ℝ) := by
  have hC_real : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have hβ_real : (0 : ℝ) < (Fintype.card β : ℝ) := by positivity
  have hcard_α : Fintype.card α = Fintype.card β * C := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [hC, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htotal : (Finset.univ.filter goodA).card =
      ∑ b : β, (Finset.univ.filter fun y : γ b ↦ goodA (e.symm ⟨b, y⟩)).card := by
    classical
    rw [← Finset.card_sigma]
    refine Finset.card_bij' (fun a _ ↦ e a) (fun p _ ↦ e.symm p)
      (fun a ha ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; simp [ha])
      (fun p hp ↦ by simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2)
      (fun a _ ↦ e.symm_apply_apply a) (fun p _ ↦ e.apply_symm_apply p)
  have hcomb : (goodB.card : ℝ) * (c * (C : ℝ)) ≤ ((Finset.univ.filter goodA).card : ℝ) := by
    refine (?_ : _ ≤ ∑ b ∈ goodB,
      ((Finset.univ.filter fun y : γ b ↦ goodA (e.symm ⟨b, y⟩)).card : ℝ)).trans ?_
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun b hb ↦ (le_div_iff₀ hC_real).mp (hfib b hb)
    · rw [htotal, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodB) fun _ _ _ ↦ by
        positivity
  rw [hcard_α, Nat.cast_mul]
  calc ((goodB.card : ℝ) / (Fintype.card β : ℝ)) * c
      = ((goodB.card : ℝ) * (c * (C : ℝ))) / ((Fintype.card β : ℝ) * (C : ℝ)) := by
          field_simp [hβ_real.ne', hC_real.ne']
    _ ≤ ((Finset.univ.filter goodA).card : ℝ) / ((Fintype.card β : ℝ) * (C : ℝ)) :=
          div_le_div_of_nonneg_right hcomb (mul_pos hβ_real hC_real).le

private def matrixRankSigmaEquiv (F : Type*) [Field F] (n m d : ℕ) :
    {M : Matrix (Fin n) (Fin m) F // M.rank = d} ≃
      Σ U : {U : Submodule F (Fin m → F) // Module.finrank F U = d},
        {M : Matrix (Fin n) (Fin m) F // rowSpace M = U.1} where
  toFun M := ⟨⟨rowSpace M.1, by rw [finrank_rowSpace, M.2]⟩, ⟨M.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [← finrank_rowSpace, p.2.2, p.1.2]⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨U, hU⟩, ⟨M, hM⟩⟩ ↦ by dsimp only at hM ⊢; subst hM; rfl

private def matOfSubmoduleRows {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦ (x i).1 j

private lemma matOfSubmoduleRows_row {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) (i : Fin n) :
    (matOfSubmoduleRows U x).row i = (x i).1 := by
  rfl

private lemma matOfSubmoduleRows_rowSpace {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) :
    rowSpace (matOfSubmoduleRows U x) = (Submodule.span F (Set.range x)).map U.subtype := by
  rw [rowSpace_eq_span_row, Submodule.map_span]
  congr 1; ext v; simp [matOfSubmoduleRows_row]

private lemma matOfSubmoduleRows_rowSpace_eq_iff {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (x : Fin n → U) :
    rowSpace (matOfSubmoduleRows U x) = U ↔ Submodule.span F (Set.range x) = ⊤ := by
  rw [matOfSubmoduleRows_rowSpace]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Submodule.map_top, Submodule.range_subtype]⟩
  rw [← Submodule.comap_map_eq_of_injective U.injective_subtype (Submodule.span F (Set.range x)), h]
  ext v; simp

private def matOfSubmoduleRowsSpanEquiv {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) :
    {x : Fin n → U // Submodule.span F (Set.range x) = ⊤} ≃
      {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} where
  toFun p := ⟨matOfSubmoduleRows U p.1, (matOfSubmoduleRows_rowSpace_eq_iff U p.1).mpr p.2⟩
  invFun q := ⟨fun i ↦ ⟨q.1.row i, by have hm := row_mem_rowSpace q.1 i; rwa [q.2] at hm⟩, by
    have hM : matOfSubmoduleRows U
        (fun i ↦ ⟨q.1.row i, by have hm := row_mem_rowSpace q.1 i; rwa [q.2] at hm⟩) =
        q.1 := by ext i j; rfl
    exact (matOfSubmoduleRows_rowSpace_eq_iff U _).mp (by rw [hM]; exact q.2)⟩
  left_inv p := by ext i j; rfl
  right_inv q := by ext i j; rfl

@[simp]
private lemma matOfSubmoduleRowsSpanEquiv_apply_val {F : Type*} [Field F] {n m : ℕ}
    (U : Submodule F (Fin m → F)) (p : {x : Fin n → U // Submodule.span F (Set.range x) = ⊤}) :
    (matOfSubmoduleRowsSpanEquiv U p).1 = matOfSubmoduleRows U p.1 := by
  rfl

private lemma card_span_eq_top_div_eq_probSpanDimEqMin {F : Type*} [Field F]
    {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] {n : ℕ} (hn : Module.finrank F U ≤ n)
    [DecidablePred fun x : Fin n → U ↦ Submodule.span F (Set.range x) = ⊤] :
    ((Finset.univ.filter fun x : Fin n → U ↦ Submodule.span F (Set.range x) = ⊤).card : ℝ) /
        (Fintype.card (Fin n → U) : ℝ) = probSpanDimEqMin F U n := by
  classical
  rw [probSpanDimEqMin_eq_card_div]
  have hfilt : (Finset.univ.filter fun x : Fin n → U ↦ Submodule.span F (Set.range x) = ⊤) =
      Finset.univ.filter fun x : Fin n → U ↦
        Module.finrank F (Submodule.span F (Set.range x)) = min (Module.finrank F U) n := by
    ext x; simp [Submodule.eq_top_iff_finrank_eq, Nat.min_eq_left hn]
  rw [hfilt]

private def splitFinEquiv {d n : ℕ} (hd : d ≤ n) : Fin d ⊕ Fin (n - d) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))

private def splitTupleEquiv {d n : ℕ} (hd : d ≤ n) (α : Type*) :
    (Fin d → α) × (Fin (n - d) → α) ≃ (Fin n → α) :=
  (Equiv.sumArrowEquivProdArrow (Fin d) (Fin (n - d)) α).symm.trans
    (Equiv.arrowCongr (splitFinEquiv hd) (Equiv.refl α))

private lemma splitTupleEquiv_inl {d n : ℕ} (hd : d ≤ n) {α : Type*}
    (p : (Fin d → α) × (Fin (n - d) → α)) (j : Fin d) :
    splitTupleEquiv hd α p (splitFinEquiv hd (Sum.inl j)) = p.1 j := by
  simp [splitTupleEquiv, Equiv.sumArrowEquivProdArrow]

end InternalHelpers

/-! ### 1. Message Dimensions and Support Subspace -/

section CodingScheme

/-- Row dimension $x$ of the data matrix $U$ in the block-matrix coding scheme: $x = n - t$ when
$2n \le m + t$, and $x = \lfloor (m - t)/2 \rfloor$ otherwise. -/
def codingDimX (n m t : ℕ) : ℕ := if 2 * n ≤ m + t then n - t else (m - t) / 2

/-- Definitional unfolding of `codingDimX`. -/
theorem codingDimX_def (n m t : ℕ) :
    codingDimX n m t = if 2 * n ≤ m + t then n - t else (m - t) / 2 := by
  rfl

/-- Column dimension $y$ of the data matrix $U$ in the block-matrix coding scheme: $y = m - n$
when $2n \le m + t$, and $y = \lceil (m - t)/2 \rceil = (m - t + 1) / 2$ otherwise. -/
def codingDimY (n m t : ℕ) : ℕ := if 2 * n ≤ m + t then m - n else (m - t + 1) / 2

/-- Definitional unfolding of `codingDimY`. -/
theorem codingDimY_def (n m t : ℕ) :
    codingDimY n m t = if 2 * n ≤ m + t then m - n else (m - t + 1) / 2 := by
  rfl

/-- When $t \le \min\{n, m\}$, the message dimensions satisfy $x + y = m - t$ in both regimes. -/
theorem codingDimX_add_codingDimY {n m t : ℕ} (ht : t ≤ min n m) :
    codingDimX n m t + codingDimY n m t = m - t := by
  rw [codingDimX_def, codingDimY_def]; split_ifs with h <;> omega

/-- When $t \le \min\{n, m\}$, $t + x \le n$. -/
theorem add_codingDimX_le_left {n m t : ℕ} (ht : t ≤ min n m) : t + codingDimX n m t ≤ n := by
  rw [codingDimX_def]; split_ifs with h <;> omega

/-- When $t \le \min\{n, m\}$, $t + x \le m$. -/
theorem add_codingDimX_le_right {n m t : ℕ} (ht : t ≤ min n m) : t + codingDimX n m t ≤ m := by
  have := codingDimX_add_codingDimY ht; omega

/-- Product of message dimensions $x \cdot y$ cast to $\mathbb{R}$, matching the two-regime
asymptotic AMMC capacity formula $(m - n)(n - t)$ for $2n \le m + t$ and
$\lceil (m - t)/2 \rceil \cdot \lfloor (m - t)/2 \rfloor$ otherwise. -/
theorem codingDimX_mul_codingDimY_eq {n m t : ℕ} (ht : t ≤ min n m) :
    ((codingDimX n m t * codingDimY n m t : ℕ) : ℝ) =
      if 2 * n ≤ m + t then (((m : ℤ) - n) * ((n : ℤ) - t) : ℝ)
      else (⌈((m : ℝ) - t) / 2⌉ : ℝ) * (⌊((m : ℝ) - t) / 2⌋ : ℝ) := by
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have htm : t ≤ m := ht.trans (Nat.min_le_right n m)
  rw [codingDimX_def, codingDimY_def]; split_ifs with h
  · rw [Nat.cast_mul, Nat.cast_sub htn, Nat.cast_sub (by omega : n ≤ m)]; push_cast; ring
  · rw [← Nat.cast_sub htm]; generalize m - t = d
    rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      rw [show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
        show ((2 * k : ℕ) : ℝ) / 2 = ((k : ℤ) : ℝ) by push_cast; ring,
        Int.ceil_intCast, Int.floor_intCast]
      push_cast; ring
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
      have hceil : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉ = (k : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      have hfloor : ⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋ = (k : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        hceil, hfloor]
      push_cast; ring

/-- The support subspace $V = \{v \in F^m \mid \forall j < t,\, v_j = 0\}$ whose first $t$
coordinates vanish. -/
def codingSubspace (F : Type*) [Field F] (m t : ℕ) : Submodule F (Fin m → F) where
  carrier := {v : Fin m → F | ∀ j : Fin m, (j : ℕ) < t → v j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv j hj := by simp [hv j hj]

/-- Definitional carrier characterization of `codingSubspace`. -/
theorem codingSubspace_def (F : Type*) [Field F] (m t : ℕ) :
    (codingSubspace F m t : Set (Fin m → F)) =
      {v : Fin m → F | ∀ j : Fin m, (j : ℕ) < t → v j = 0} := by
  rfl

/-- Membership characterization for `codingSubspace`. -/
@[simp, grind =]
theorem mem_codingSubspace_iff {F : Type*} [Field F] {m t : ℕ} {v : Fin m → F} :
    v ∈ codingSubspace F m t ↔ ∀ j : Fin m, (j : ℕ) < t → v j = 0 := by
  rfl

/-- Canonical coordinate projection equivalence `codingSubspace F m t ≃ₗ[F] (Fin (m - t) → F)`. -/
def codingSubspaceEquiv (F : Type*) [Field F] (m t : ℕ) :
    codingSubspace F m t ≃ₗ[F] (Fin (m - t) → F) where
  toFun v k := v.1 ⟨t + k.1, by have := k.2; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun j : Fin m ↦ if hj : j.1 < t then 0 else w ⟨j.1 - t, by have := j.2; omega⟩,
    fun _ hj ↦ by simp [hj]⟩
  left_inv v := by
    ext j; by_cases hj : j.1 < t
    · simp [hj, v.2 j hj]
    · simp only [hj, ↓reduceDIte]; exact congrArg v.1 (Fin.ext (by dsimp; omega))
  right_inv w := by
    ext k; simp only [show ¬ (t + k.1 < t) by omega, ↓reduceDIte]
    exact congrArg w (Fin.ext (by dsimp; omega))

/-- Evaluation of `codingSubspaceEquiv` at coordinate `k`. -/
@[simp]
theorem codingSubspaceEquiv_apply (F : Type*) [Field F] (m t : ℕ)
    (v : codingSubspace F m t) (k : Fin (m - t)) :
    codingSubspaceEquiv F m t v k = v.1 ⟨t + k.1, by have := k.2; omega⟩ := by
  rfl

/-- Evaluation of `(codingSubspaceEquiv F m t).symm` at coordinate `j`. -/
@[simp]
theorem codingSubspaceEquiv_symm_apply (F : Type*) [Field F] (m t : ℕ)
    (w : Fin (m - t) → F) (j : Fin m) :
    ((codingSubspaceEquiv F m t).symm w).1 j =
      if hj : j.1 < t then 0 else w ⟨j.1 - t, by have := j.2; omega⟩ := by
  rfl

/-- The dimension of `codingSubspace F m t` is $m - t$. -/
@[simp]
theorem finrank_codingSubspace (F : Type*) [Field F] (m t : ℕ) :
    Module.finrank F (codingSubspace F m t) = m - t := by
  rw [(codingSubspaceEquiv F m t).finrank_eq, Module.finrank_fin_fun]

/-! ### 2. Block Encoder, Row-Space Decoder, and Decoding Reliability -/

/-- Explicit block encoder `codingEncode`, embedding an $x \times y$ message matrix $U$ into
$M_{n \times m}(F)$ as
$\bigl[\begin{smallmatrix} 0_{(n-x)\times t} & 0_{(n-x)\times x} & 0_{(n-x)\times y} \\
0_{x \times t} & I_x & U \end{smallmatrix}\bigr]$. -/
def codingEncode {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun (i : Fin n) (j : Fin m) ↦
    if hi : i.1 < n - codingDimX n m t then 0
    else if hj₁ : j.1 < t then 0
    else if hj₂ : j.1 < t + codingDimX n m t then
      if i.1 - (n - codingDimX n m t) = j.1 - t then 1 else 0
    else
      U ⟨i.1 - (n - codingDimX n m t), by have := i.2; have := add_codingDimX_le_left ht; omega⟩
        ⟨j.1 - (t + codingDimX n m t), by have := j.2; have := codingDimX_add_codingDimY ht; omega⟩

/-- Definitional unfolding of `codingEncode`. -/
theorem codingEncode_def {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F) :
    codingEncode ht U = Matrix.of fun (i : Fin n) (j : Fin m) ↦
      if hi : i.1 < n - codingDimX n m t then 0
      else if hj₁ : j.1 < t then 0
      else if hj₂ : j.1 < t + codingDimX n m t then
        if i.1 - (n - codingDimX n m t) = j.1 - t then 1 else 0
      else
        U ⟨i.1 - (n - codingDimX n m t), by have := i.2; have := add_codingDimX_le_left ht; omega⟩
          ⟨j.1 - (t + codingDimX n m t), by
            have := j.2; have := codingDimX_add_codingDimY ht; omega⟩ := by
  rfl

private lemma codingEncode_row_top {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F)
    {i : Fin n} (hi : i.1 < n - codingDimX n m t) : (codingEncode ht U).row i = 0 := by
  ext j; simp [Matrix.row_apply, codingEncode_def, hi]

private lemma codingEncode_bot_colX {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F)
    (r r' : Fin (codingDimX n m t)) :
    codingEncode ht U
        ⟨n - codingDimX n m t + r.1, by have := r.2; have := add_codingDimX_le_left ht; omega⟩
        ⟨t + r'.1, by have := r'.2; have := add_codingDimX_le_right ht; omega⟩ =
      if r = r' then 1 else 0 := by
  simp [codingEncode_def, show ¬ (n - codingDimX n m t + r.1 < n - codingDimX n m t) by omega,
    show ¬ (t + r'.1 < t) by omega, show t + r'.1 < t + codingDimX n m t by have := r'.2; omega,
    Fin.ext_iff]

private lemma codingEncode_bot_colY {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F)
    (r : Fin (codingDimX n m t)) (s : Fin (codingDimY n m t)) :
    codingEncode ht U
        ⟨n - codingDimX n m t + r.1, by have := r.2; have := add_codingDimX_le_left ht; omega⟩
        ⟨t + codingDimX n m t + s.1, by
          have := s.2; have := codingDimX_add_codingDimY ht; omega⟩ = U r s := by
  simp only [codingEncode_def, Matrix.of_apply,
    show ¬ (n - codingDimX n m t + r.1 < n - codingDimX n m t) by omega,
    show ¬ (t + codingDimX n m t + s.1 < t) by omega,
    show ¬ (t + codingDimX n m t + s.1 < t + codingDimX n m t) by omega, ↓reduceDIte]
  congr 1 <;> exact Fin.ext (by dsimp; omega)

private lemma vecMul_codingEncode_colX {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F) (a : Fin n → F)
    (r' : Fin (codingDimX n m t)) :
    Matrix.vecMul a (codingEncode ht U)
      ⟨t + r'.1, by have := r'.2; have := add_codingDimX_le_right ht; omega⟩ =
      a ⟨n - codingDimX n m t + r'.1,
        by have := r'.2; have := add_codingDimX_le_left ht; omega⟩ := by
  let j_r' : Fin m := ⟨t + r'.1, by have := r'.2; have := add_codingDimX_le_right ht; omega⟩
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single ⟨n - codingDimX n m t + r'.1,
    by have := r'.2; have := add_codingDimX_le_left ht; omega⟩]
  · rw [codingEncode_bot_colX ht U r' r']; simp
  · intro i _ hne; by_cases hi : i.1 < n - codingDimX n m t
    · have h0 := congrFun (codingEncode_row_top ht U hi) j_r'
      simp only [Matrix.row_apply, Pi.zero_apply, j_r'] at h0; rw [h0, mul_zero]
    · let r'' : Fin (codingDimX n m t) :=
        ⟨i.1 - (n - codingDimX n m t), by have := i.2; have := add_codingDimX_le_left ht; omega⟩
      have hi_eq : i = ⟨n - codingDimX n m t + r''.1, by
          have := r''.2; have := add_codingDimX_le_left ht; omega⟩ :=
        Fin.ext (by dsimp [r'']; omega)
      have hr_ne : r'' ≠ r' := fun h ↦ hne (hi_eq.trans (Fin.ext (by dsimp; rw [h])))
      rw [hi_eq, codingEncode_bot_colX ht U r'' r']; simp [hr_ne]
  · simp

/-- Every encoded matrix `codingEncode ht U` has row space contained in `codingSubspace F m t`. -/
theorem rowSpace_codingEncode_le {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F) :
    rowSpace (codingEncode ht U) ≤ codingSubspace F m t := by
  rw [rowSpace_eq_span_row, Submodule.span_le, Set.range_subset_iff]
  intro i j hj
  simp only [Matrix.row_apply, codingEncode_def, Matrix.of_apply, hj, ↓reduceDIte, dite_eq_ite,
    ite_self]

/-- Every encoded matrix `codingEncode ht U` has rank `codingDimX n m t`. -/
@[simp]
theorem rank_codingEncode {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F) :
    (codingEncode ht U).rank = codingDimX n m t := by
  let x := codingDimX n m t
  let rowEmb : Fin x → Fin n := fun r ↦
    ⟨n - x + r.1, by have := r.2; have := add_codingDimX_le_left ht; omega⟩
  let colEmb : Fin x → Fin m := fun r ↦
    ⟨t + r.1, by have := r.2; have := add_codingDimX_le_right ht; omega⟩
  have hspan : rowSpace (codingEncode ht U) =
      Submodule.span F (Set.range fun r : Fin x ↦ (codingEncode ht U).row (rowEmb r)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr
      (Set.range_subset_iff.mpr fun _ ↦ row_mem_rowSpace _ _))
    rw [rowSpace_eq_span_row, Submodule.span_le, Set.range_subset_iff]
    intro i; by_cases hi : i.1 < n - x
    · rw [codingEncode_row_top ht U hi]; exact zero_mem _
    · have hri : rowEmb ⟨i.1 - (n - x), by
          have := i.2; have := add_codingDimX_le_left ht; omega⟩ = i :=
        Fin.ext (by dsimp [rowEmb]; omega)
      rw [← hri]; exact Submodule.subset_span (Set.mem_range_self _)
  have hli : LinearIndependent F (fun r : Fin x ↦ (codingEncode ht U).row (rowEmb r)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc r' ↦ ?_
    have hj := congrFun hc (colEmb r')
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply] at hj
    rw [Finset.sum_eq_single r'] at hj
    · dsimp only [rowEmb, colEmb] at hj
      rw [codingEncode_bot_colX ht U r' r'] at hj; simpa using hj
    · intro r _ hne; dsimp only [rowEmb, colEmb]
      rw [codingEncode_bot_colX ht U r r']; simp [hne]
    · simp
  rw [← finrank_rowSpace, hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- The map `U ↦ rowSpace (codingEncode ht U)` is injective: the row space of an encoded matrix
uniquely determines the message matrix $U$. -/
theorem rowSpace_codingEncode_injective {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m) :
    Function.Injective (fun U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F ↦
      rowSpace (codingEncode ht U)) := by
  intro U₁ U₂ hrow; dsimp only at hrow; ext r s
  let i_r : Fin n := ⟨n - codingDimX n m t + r.1,
    by have := r.2; have := add_codingDimX_le_left ht; omega⟩
  have hmem : (codingEncode ht U₁).row i_r ∈ rowSpace (codingEncode ht U₂) := by
    rw [← hrow]; exact row_mem_rowSpace (codingEncode ht U₁) i_r
  obtain ⟨a, ha⟩ := mem_rowSpace_iff.mp hmem
  have ha_bot : ∀ r' : Fin (codingDimX n m t),
      a ⟨n - codingDimX n m t + r'.1,
        by have := r'.2; have := add_codingDimX_le_left ht; omega⟩ =
        if r = r' then 1 else 0 := fun r' ↦ by
    have hj := congrFun ha ⟨t + r'.1, by have := r'.2; have := add_codingDimX_le_right ht; omega⟩
    rw [vecMul_codingEncode_colX ht U₂ a r'] at hj
    simpa [Matrix.row_apply, i_r, codingEncode_bot_colX ht U₁ r r'] using hj
  let j_s : Fin m := ⟨t + codingDimX n m t + s.1,
    by have := s.2; have := codingDimX_add_codingDimY ht; omega⟩
  have hjs := congrFun ha j_s
  simp only [Matrix.vecMul, dotProduct, Matrix.row_apply, i_r, j_s] at hjs
  rw [codingEncode_bot_colY ht U₁ r s] at hjs
  rw [← hjs, Finset.sum_eq_single i_r]
  · dsimp only [i_r]; rw [ha_bot r, codingEncode_bot_colY ht U₂ r s]; simp
  · intro i _ hne; by_cases hi : i.1 < n - codingDimX n m t
    · have h0 := congrFun (codingEncode_row_top ht U₂ hi) j_s
      simp only [Matrix.row_apply, Pi.zero_apply, j_s] at h0; rw [h0, mul_zero]
    · let r'' : Fin (codingDimX n m t) :=
        ⟨i.1 - (n - codingDimX n m t), by have := i.2; have := add_codingDimX_le_left ht; omega⟩
      have hi_eq : i = ⟨n - codingDimX n m t + r''.1, by
          have := r''.2; have := add_codingDimX_le_left ht; omega⟩ :=
        Fin.ext (by dsimp [r'']; omega)
      have hr_ne : r ≠ r'' := fun h ↦ hne (hi_eq.trans (Fin.ext (by dsimp [i_r]; rw [h])))
      rw [hi_eq, ha_bot r'']; simp [hr_ne]
  · simp

/-- The block encoder `codingEncode ht` is injective. -/
theorem codingEncode_injective {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m) :
    Function.Injective (codingEncode (F := F) ht) :=
  fun _ _ h ↦ rowSpace_codingEncode_injective ht (congrArg rowSpace h)

/-- Row-space decoder: given a received matrix $Y \in M_{n \times m}(F)$, returns `some U` when
$\mathrm{rank}(Y) = t + x$ and $\mathrm{rowSpace}(Y) \sqcap V =
\mathrm{rowSpace}(\mathrm{codingEncode}(U))$, and `none` (decoding failure) otherwise. -/
noncomputable def codingDecode {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (Y : Matrix (Fin n) (Fin m) F) :
    Option (Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F) :=
  @dite _ (Y.rank = t + codingDimX n m t ∧
    ∃ U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F,
      rowSpace (codingEncode ht U) = rowSpace Y ⊓ codingSubspace F m t)
    (Classical.propDecidable _) (fun h ↦ some (Classical.choose h.2)) (fun _ ↦ none)

/-- Definitional unfolding of `codingDecode`. -/
theorem codingDecode_def {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    (Y : Matrix (Fin n) (Fin m) F) :
    codingDecode ht Y = @dite _ (Y.rank = t + codingDimX n m t ∧
      ∃ U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F,
        rowSpace (codingEncode ht U) = rowSpace Y ⊓ codingSubspace F m t)
      (Classical.propDecidable _) (fun h ↦ some (Classical.choose h.2)) (fun _ ↦ none) := by
  rfl

/-- Exact characterization of successful decoding by `codingDecode`. -/
@[simp, grind =]
theorem codingDecode_eq_some_iff {F : Type*} [Field F] {n m t : ℕ} (ht : t ≤ min n m)
    {Y : Matrix (Fin n) (Fin m) F}
    {U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F} :
    codingDecode ht Y = some U ↔ Y.rank = t + codingDimX n m t ∧
      rowSpace (codingEncode ht U) = rowSpace Y ⊓ codingSubspace F m t := by
  rw [codingDecode_def]; split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun hU ↦ ⟨h.1, hU ▸ Classical.choose_spec h.2⟩, fun ⟨_, hrow⟩ ↦ ?_⟩
    exact rowSpace_codingEncode_injective ht ((Classical.choose_spec h.2).trans hrow.symm)
  · constructor
    · intro hnone; cases hnone
    · exact fun ⟨hrk, hrow⟩ ↦ (h ⟨hrk, U, hrow⟩).elim

/-- Deterministic subspace recovery: when $\mathrm{rank}(W) = t$,
$\mathrm{rowSpace}(W) \sqcap V = \bot$, and $\mathrm{rank}(X + W) = t + x$ for
$X = \mathrm{codingEncode}(U)$, intersecting $\mathrm{rowSpace}(A(X + W))$ with $V$ recovers
$\mathrm{rowSpace}(X)$ for every $A \in \mathrm{GL}_n(F)$. -/
theorem rowSpace_gl_mul_add_inf_codingSubspace {F : Type*} [Field F] {n m t : ℕ}
    (ht : t ≤ min n m) (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F)
    (A : Matrix.GeneralLinearGroup (Fin n) F) (W : Matrix (Fin n) (Fin m) F)
    (hW_rank : W.rank = t) (hWV : rowSpace W ⊓ codingSubspace F m t = ⊥)
    (hXW_rank : (codingEncode ht U + W).rank = t + codingDimX n m t) :
    rowSpace ((A : Matrix (Fin n) (Fin n) F) * (codingEncode ht U + W)) ⊓ codingSubspace F m t =
      rowSpace (codingEncode ht U) := by
  set X := codingEncode ht U
  rw [rowSpace_gl_mul]
  have hXV : rowSpace X ≤ codingSubspace F m t := rowSpace_codingEncode_le ht U
  have hXW_inf : rowSpace X ⊓ rowSpace W = ⊥ := by
    refine le_bot_iff.mp ((inf_le_inf_right (rowSpace W) hXV).trans ?_); rw [inf_comm, hWV]
  have hsup_dim : Module.finrank F ↥(rowSpace X ⊔ rowSpace W) = t + codingDimX n m t := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace X) (rowSpace W)
    rw [hXW_inf, finrank_bot, add_zero, finrank_rowSpace, finrank_rowSpace,
      rank_codingEncode, hW_rank, add_comm (codingDimX n m t) t] at h; exact h
  have hXW_eq : rowSpace (X + W) = rowSpace X ⊔ rowSpace W :=
    Submodule.eq_of_le_of_finrank_eq (rowSpace_add_le X W)
      (by rw [finrank_rowSpace, hXW_rank, hsup_dim])
  rw [hXW_eq]; refine le_antisymm ?_ (le_inf le_sup_left hXV)
  rintro v ⟨hv_sup, hv_code⟩
  obtain ⟨u, huX, w, hwW, rfl⟩ := Submodule.mem_sup.mp hv_sup
  have hw_code : w ∈ codingSubspace F m t := by simpa using sub_mem hv_code (hXV huX)
  have hw0 : w = 0 := Submodule.mem_bot F |>.mp (hWV ▸ ⟨hwW, hw_code⟩)
  simpa [hw0] using huX

/-- Deterministic exact message recovery: whenever $\mathrm{rank}(W) = t$,
$\mathrm{rowSpace}(W) \sqcap V = \bot$, and $\mathrm{rank}(\mathrm{codingEncode}(U) + W) = t + x$,
`codingDecode` recovers `some U` from $Y = A(\mathrm{codingEncode}(U) + W)$ for every
$A \in \mathrm{GL}_n(F)$. -/
theorem codingDecode_gl_mul_add_eq_some {F : Type*} [Field F] {n m t : ℕ}
    (ht : t ≤ min n m) (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F)
    (A : Matrix.GeneralLinearGroup (Fin n) F) (W : Matrix (Fin n) (Fin m) F)
    (hW_rank : W.rank = t) (hWV : rowSpace W ⊓ codingSubspace F m t = ⊥)
    (hXW_rank : (codingEncode ht U + W).rank = t + codingDimX n m t) :
    codingDecode ht ((A : Matrix (Fin n) (Fin n) F) * (codingEncode ht U + W)) = some U := by
  rw [codingDecode_eq_some_iff]
  refine ⟨?_, (rowSpace_gl_mul_add_inf_codingSubspace ht U A W hW_rank hWV hXW_rank).symm⟩
  rw [← finrank_rowSpace, rowSpace_gl_mul, finrank_rowSpace, hXW_rank]

/-- Probability over uniform $(W, A) \in \{W \in M_{n \times m}(F) \mid \mathrm{rank}(W) = t\}
\times \mathrm{GL}_n(F)$ that `codingDecode` succeeds simultaneously for every message matrix $U$.
-/
noncomputable def probCodingSuccess (F : Type*) [Field F] [Fintype F]
    (n m t : ℕ) (ht : t ≤ min n m) : ℝ :=
  let _ : DecidableEq F := Classical.decEq F
  let _ := nonempty_matrix_rank_eq (F := F) ht
  ((PMF.uniformFintype ({W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
    Matrix.GeneralLinearGroup (Fin n) F)).toOuterMeasure
    {p | ∀ U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F,
      codingDecode ht ((p.2 : Matrix (Fin n) (Fin n) F) * (codingEncode ht U + p.1.1)) =
        some U}).toReal

/-- Definitional unfolding of `probCodingSuccess`. -/
theorem probCodingSuccess_def (F : Type*) [Field F] [Fintype F]
    (n m t : ℕ) (ht : t ≤ min n m) :
    probCodingSuccess F n m t ht =
      let _ : DecidableEq F := Classical.decEq F
      let _ := nonempty_matrix_rank_eq (F := F) ht
      ((PMF.uniformFintype ({W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
        Matrix.GeneralLinearGroup (Fin n) F)).toOuterMeasure
        {p | ∀ U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F,
          codingDecode ht ((p.2 : Matrix (Fin n) (Fin n) F) * (codingEncode ht U + p.1.1)) =
            some U}).toReal := by
  rfl

private lemma decode_all_of_top_rows_span {F : Type*} [Field F] {n m t : ℕ}
    (ht : t ≤ min n m) {W : Matrix (Fin n) (Fin m) F} (hW_rank : W.rank = t)
    (hWV : rowSpace W ⊓ codingSubspace F m t = ⊥)
    (hspan : Submodule.span F (Set.range fun i : Fin (n - codingDimX n m t) ↦
      W.row (Fin.castLE (Nat.sub_le n (codingDimX n m t)) i)) = rowSpace W)
    (A : Matrix.GeneralLinearGroup (Fin n) F)
    (U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) F) :
    codingDecode ht ((A : Matrix (Fin n) (Fin n) F) * (codingEncode ht U + W)) = some U := by
  set X := codingEncode ht U
  have hW_le : rowSpace W ≤ rowSpace (X + W) := by
    rw [← hspan, Submodule.span_le, Set.range_subset_iff]; intro i
    have hX0 := codingEncode_row_top ht U (i := Fin.castLE (Nat.sub_le n (codingDimX n m t)) i) i.2
    have hrow_eq : (X + W).row (Fin.castLE (Nat.sub_le n (codingDimX n m t)) i) =
        W.row (Fin.castLE (Nat.sub_le n (codingDimX n m t)) i) := by
      ext j; simpa [Matrix.row_apply] using congrFun hX0 j
    rw [← hrow_eq]; exact row_mem_rowSpace (X + W) _
  have hsup_eq : rowSpace (X + W) = rowSpace X ⊔ rowSpace W := by
    calc rowSpace (X + W) = rowSpace W ⊔ rowSpace (X + W) := (sup_eq_right.mpr hW_le).symm
      _ = rowSpace W ⊔ rowSpace (W + X) := by rw [add_comm X W]
      _ = rowSpace W ⊔ rowSpace X := sup_rowSpace_add_right W X
      _ = rowSpace X ⊔ rowSpace W := sup_comm _ _
  have hXW_inf : rowSpace X ⊓ rowSpace W = ⊥ := by
    refine le_bot_iff.mp
      ((inf_le_inf_right (rowSpace W) (rowSpace_codingEncode_le ht U)).trans ?_)
    rw [inf_comm, hWV]
  have hXW_rank : (X + W).rank = t + codingDimX n m t := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace X) (rowSpace W)
    rw [← hsup_eq, hXW_inf, finrank_bot, add_zero, finrank_rowSpace, finrank_rowSpace,
      finrank_rowSpace, rank_codingEncode, hW_rank, add_comm (codingDimX n m t) t] at h
    exact h
  exact codingDecode_gl_mul_add_eq_some ht U A W hW_rank hWV hXW_rank

private lemma prefix_span_eq_top_prob {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] {d n : ℕ} (hd : d ≤ n)
    (hdim : Module.finrank F V ≤ d)
    [DecidablePred fun w : Fin n → V ↦
      Submodule.span F (Set.range fun i : Fin d ↦ w (Fin.castLE hd i)) = ⊤] :
    ((Finset.univ.filter fun w : Fin n → V ↦
        Submodule.span F (Set.range fun i : Fin d ↦ w (Fin.castLE hd i)) = ⊤).card : ℝ) /
      (Fintype.card (Fin n → V) : ℝ) = probSpanDimEqMin F V d := by
  classical
  let eSplit := splitTupleEquiv hd V
  have hcast : ∀ p : (Fin d → V) × (Fin (n - d) → V),
      (fun i : Fin d ↦ eSplit p (Fin.castLE hd i)) = p.1 := fun p ↦ by
    funext i
    have hidx : splitFinEquiv hd (Sum.inl i) = Fin.castLE hd i := Fin.ext (by simp [splitFinEquiv])
    rw [← hidx]; exact splitTupleEquiv_inl hd p i
  have hcard : (Finset.univ.filter fun w : Fin n → V ↦
      Submodule.span F (Set.range fun i : Fin d ↦ w (Fin.castLE hd i)) = ⊤).card =
      (Finset.univ.filter fun w₁ : Fin d → V ↦ Submodule.span F (Set.range w₁) = ⊤).card *
        Fintype.card (Fin (n - d) → V) := by
    rw [← Finset.card_univ (α := Fin (n - d) → V), ← Finset.card_product]
    refine Finset.card_bij' (fun w _ ↦ eSplit.symm w) (fun p _ ↦ eSplit p)
      (fun w hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have h1 := hcast (eSplit.symm w); rw [eSplit.apply_symm_apply] at h1; simp [← h1, hw])
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        simp [hcast p, hp])
      (fun w _ ↦ eSplit.apply_symm_apply w) (fun p _ ↦ eSplit.symm_apply_apply p)
  have htot : Fintype.card (Fin n → V) =
      Fintype.card (Fin d → V) * Fintype.card (Fin (n - d) → V) := by
    rw [← Fintype.card_prod, Fintype.card_congr eSplit]
  have hrem_pos : (0 : ℝ) < (Fintype.card (Fin (n - d) → V) : ℝ) := by positivity
  rw [hcard, htot, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hrem_pos.ne',
    card_span_eq_top_div_eq_probSpanDimEqMin hdim]

/-- Explicit finite-$q$ reliability lower bound for the block-matrix coding scheme:
$\mathrm{eulerQProd}(t, |F|) / f_{m, t}(|F|) \le \mathrm{probCodingSuccess}(F, n, m, t, ht)$. -/
theorem le_probCodingSuccess (F : Type*) [Field F] [Fintype F]
    {n m t : ℕ} (ht : t ≤ min n m) :
    eulerQProd t (Fintype.card F) / qBinomRatio m t (Fintype.card F) ≤
      probCodingSuccess F n m t ht := by
  classical
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have htm : t ≤ m := ht.trans (Nat.min_le_right n m)
  set x := codingDimX n m t
  have htx : t ≤ n - x := by have := add_codingDimX_le_left ht; omega
  let _ : DecidableEq F := Classical.decEq F
  let _ := nonempty_matrix_rank_eq (F := F) ht
  let _ := nonempty_submodule_finrank_eq (F := F) htm
  set MW := {W : Matrix (Fin n) (Fin m) F // W.rank = t}
  set St := {V : Submodule F (Fin m → F) // Module.finrank F V = t}
  set q : ℕ := Fintype.card F
  set Ct : ℕ := ∏ i ∈ Finset.range t, (q ^ n - q ^ i)
  have hCt_pos : 0 < Ct := Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt
    (Nat.pow_lt_pow_right Fintype.one_lt_card (by have := Finset.mem_range.mp hi; omega))
  set goodW : MW → Prop := fun W ↦ rowSpace W.1 ⊓ codingSubspace F m t = ⊥ ∧ Submodule.span F
    (Set.range fun i : Fin (n - x) ↦ W.1.row (Fin.castLE (Nat.sub_le n x) i)) = rowSpace W.1
  have hW_imp : ((Finset.univ.filter goodW).card : ℝ) / (Fintype.card MW : ℝ) ≤
      probCodingSuccess F n m t ht := by
    rw [probCodingSuccess_def]
    set allDec : MW → Prop := fun W ↦ ∀ (A : Matrix.GeneralLinearGroup (Fin n) F)
      (U : Matrix (Fin x) (Fin (codingDimY n m t)) F),
      codingDecode ht ((A : Matrix (Fin n) (Fin n) F) * (codingEncode ht U + W.1)) = some U
    refine le_trans ?_ (?_ :
      ((PMF.uniformFintype (MW × Matrix.GeneralLinearGroup (Fin n) F)).toOuterMeasure
        {p | allDec p.1}).toReal ≤ _)
    · rw [uniformFintype_prod_right_invariant (β := Matrix.GeneralLinearGroup (Fin n) F) allDec,
        toReal_toOuterMeasure_uniformFintype]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun W hW ↦ ?_))
        (by positivity)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hW ⊢
      exact fun A U ↦ decode_all_of_top_rows_span ht W.2 hW.1 hW.2 A U
    · rw [toReal_toOuterMeasure_uniformFintype, toReal_toOuterMeasure_uniformFintype]
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
        (by positivity)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact fun U ↦ hp p.2 U
  let eqvW := matrixRankSigmaEquiv F n m t
  have hfib_card : ∀ V : St,
      Fintype.card {W : Matrix (Fin n) (Fin m) F // rowSpace W = V.1} = Ct :=
    fun V ↦ card_matrix_rowSpace_eq V.2 htn
  set goodV : Finset St := Finset.univ.filter fun V : St ↦ V.1 ⊓ codingSubspace F m t = ⊥
  have hgoodV_ratio : (goodV.card : ℝ) / (Fintype.card St : ℝ) = (qBinomRatio m t (q : ℝ))⁻¹ := by
    have hgoodV_card : goodV.card = q ^ ((m - t) * t) := by
      let heq_sub : {V : Submodule F (Fin m → F) //
          Module.finrank F V = t ∧ Module.finrank F ↥(V ⊓ codingSubspace F m t) = 0} ≃
          {V : St // V ∈ goodV} :=
        { toFun := fun ⟨V, hVt, hV0⟩ ↦ ⟨⟨V, hVt⟩, by simp [goodV, Submodule.finrank_eq_zero.mp hV0]⟩
          invFun := fun ⟨V, hV⟩ ↦ ⟨V.1, V.2, by
            rw [show V.1 ⊓ codingSubspace F m t = ⊥ by simpa [goodV] using hV, finrank_bot]⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [← Fintype.card_coe, ← Fintype.card_congr heq_sub, ← Nat.card_eq_fintype_card,
        Submodule.natCard_finrank_eq_and_finrank_inf_eq (codingSubspace F m t) (Nat.zero_le t),
        Nat.card_eq_fintype_card, finrank_codingSubspace, Module.finrank_fin_fun,
        qBinom_zero_right, one_mul, Nat.sub_zero, Nat.sub_zero, Nat.sub_sub_self htm, qBinom_self,
        one_mul]
    rw [hgoodV_card, ← Nat.card_eq_fintype_card (α := St), Submodule.natCard_finrank_eq,
      Nat.card_eq_fintype_card, Module.finrank_fin_fun, Nat.cast_pow, qBinom_natCast,
      qBinomRatio_def, inv_div]
  have hfib_ge : ∀ V ∈ goodV, eulerQProd t (q : ℝ) ≤
      ((Finset.univ.filter fun W : {W : Matrix (Fin n) (Fin m) F // rowSpace W = V.1} ↦
        goodW (eqvW.symm ⟨V, W⟩)).card : ℝ) / (Ct : ℝ) := by
    intro V hV
    have hV_bot : V.1 ⊓ codingSubspace F m t = ⊥ := by simpa [goodV] using hV
    set C2 : Finset (Fin n → V.1) := Finset.univ.filter fun w : Fin n → V.1 ↦
      Submodule.span F (Set.range fun i : Fin (n - x) ↦ w (Fin.castLE (Nat.sub_le n x) i)) = ⊤
    have hC2_prob : (C2.card : ℝ) / (Fintype.card (Fin n → V.1) : ℝ) =
        probSpanDimEqMin F V.1 (n - x) :=
      prefix_span_eq_top_prob (Nat.sub_le n x) (by rw [V.2]; exact htx)
    have hspan_full : ∀ w : {w : Fin n → V.1 // w ∈ C2}, Submodule.span F (Set.range w.1) = ⊤ :=
      fun w ↦ top_unique
        ((Finset.mem_filter.mp w.2).2 ▸ Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
    have hC2_le_good : C2.card ≤
        (Finset.univ.filter fun W : {W : Matrix (Fin n) (Fin m) F // rowSpace W = V.1} ↦
          goodW (eqvW.symm ⟨V, W⟩)).card := by
      rw [← Finset.card_attach]
      refine Finset.card_le_card_of_injOn
        (fun w ↦ matOfSubmoduleRowsSpanEquiv V.1 ⟨w.1, hspan_full w⟩) (fun w _ ↦ ?_)
        fun w₁ _ w₂ _ h ↦ Subtype.ext
          (congrArg (Subtype.val : {u : Fin n → V.1 // Submodule.span F (Set.range u) = ⊤} → _)
            ((matOfSubmoduleRowsSpanEquiv V.1).injective h))
      have hw := (Finset.mem_filter.mp w.2).2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, goodW, eqvW,
        matrixRankSigmaEquiv, Equiv.coe_fn_symm_mk, matOfSubmoduleRowsSpanEquiv_apply_val]
      rw [(matOfSubmoduleRows_rowSpace_eq_iff V.1 w.1).mpr (hspan_full w)]
      refine ⟨hV_bot, ?_⟩
      calc Submodule.span F (Set.range fun i : Fin (n - x) ↦
            (matOfSubmoduleRows V.1 w.1).row (Fin.castLE (Nat.sub_le n x) i))
          = (Submodule.span F (Set.range fun i : Fin (n - x) ↦
              w.1 (Fin.castLE (Nat.sub_le n x) i))).map V.1.subtype := by
            rw [Submodule.map_span]; congr 1; ext v; simp [matOfSubmoduleRows_row]
        _ = V.1 := by rw [hw, Submodule.map_top, Submodule.range_subtype]
    have hCt_le_tot : Ct ≤ Fintype.card (Fin n → V.1) := by
      rw [← hfib_card V, ← Fintype.card_congr (matOfSubmoduleRowsSpanEquiv V.1),
        Fintype.card_subtype]; exact Finset.card_le_univ _
    have heuler : eulerQProd t (q : ℝ) ≤ probSpanDimEqMin F V.1 (n - x) := by
      have hp := prod_le_probSpanDimEqMin F V.1 (n - x); rwa [V.2, ← eulerQProd_eq_prod_sub] at hp
    calc eulerQProd t (q : ℝ)
        ≤ (C2.card : ℝ) / (Fintype.card (Fin n → V.1) : ℝ) := hC2_prob ▸ heuler
      _ ≤ (C2.card : ℝ) / (Ct : ℝ) := div_le_div_of_nonneg_left (by positivity)
            (by exact_mod_cast hCt_pos) (by exact_mod_cast hCt_le_tot)
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hC2_le_good) (by positivity)
  have hcomb := fiber_prob_ge_mul eqvW hCt_pos hfib_card goodV goodW hfib_ge
  rw [hgoodV_ratio, inv_mul_eq_div] at hcomb
  exact hcomb.trans hW_imp

/-- For every fixed $n, m, t \in \mathbb{N}$ with $t \le \min\{n, m\}$, as the prime power
$q \to \infty$, the probability over uniform $(W, A) \in \{W \in M_{n \times m}(\mathbb{F}_q) \mid
\mathrm{rank}(W) = t\} \times \mathrm{GL}_n(\mathbb{F}_q)$ that `codingDecode` recovers $U$
simultaneously for all message matrices $U$ tends to $1$. -/
theorem tendsto_coding_scheme_success_primePow {n m t : ℕ} (ht : t ≤ min n m) :
    Filter.Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      let _ := nonempty_matrix_rank_eq (F := PrimePowField q) ht
      ((PMF.uniformFintype ({W : Matrix (Fin n) (Fin m) (PrimePowField q) // W.rank = t} ×
        Matrix.GeneralLinearGroup (Fin n) (PrimePowField q))).toOuterMeasure
        {p | ∀ U : Matrix (Fin (codingDimX n m t)) (Fin (codingDimY n m t)) (PrimePowField q),
          codingDecode ht
            ((p.2 : Matrix (Fin n) (Fin n) (PrimePowField q)) * (codingEncode ht U + p.1.1)) =
            some U}).toReal) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto
      (fun q : {q : ℕ // IsPrimePow q} ↦ eulerQProd t (q.1 : ℝ) / qBinomRatio m t (q.1 : ℝ))
      Filter.atTop (nhds 1) := div_one (1 : ℝ) ▸
    ((tendsto_eulerQProd_atTop t).comp tendsto_primePow_atTop).div
      ((tendsto_qBinomRatio_atTop (ht.trans (Nat.min_le_right n m))).comp tendsto_primePow_atTop)
      one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards with q
    let _ := nonempty_matrix_rank_eq (F := PrimePowField q) ht
    have hle := le_probCodingSuccess (PrimePowField q) ht
    rw [card_primePowField, probCodingSuccess_def] at hle; dsimp only at hle
    rwa [uniformFintype_congr_fintype _ inferInstance] at hle
  · filter_upwards with q; let _ := nonempty_matrix_rank_eq (F := PrimePowField q) ht
    exact toReal_toOuterMeasure_uniformFintype_le_one _

end CodingScheme

end Papers.arxiv_2210_14100

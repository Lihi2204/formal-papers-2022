module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Weijun Fang, Yueqi Chen, Shu-Tao
   Xia, Fang-Wei Fu, Xiangyu Chen, "Some Results on the Improved Bound and Construction of
   Optimal $(r,\delta)$ LRCs", arXiv:2202.03301 (v1), https://arxiv.org/abs/2202.03301. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03301.StandardPCM

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Subspace Characterization of Optimal `(r = 2, δ)` LRCs with `d = 2δ + 2`

Formalizes Section III.B (`\eqref{2.1}`, Lemma `\ref{lem3}`, Claim 1, and repaired Theorem 2
`\ref{thm2}`) of `arXiv:2202.03301v1`: special parity-check matrix `specialPCM`, block-subspace
`blockSpan`, unconditional necessity `theorem2_necessity`, and repaired sufficiency (`3 ≤ ℓ`,
`2 ≤ δ`, `δ + 1 ≤ q`) `theorem2_sufficiency` / `theorem2_iff`.

## Source correspondence

* `main.tex` lines 341–416: `\eqref{2.1}`, Lemma `\ref{lem3}`,
  Claim 1, Theorem 2.

## Formalization Notes

In `main.tex` line 394, Theorem 2 omits `3 * (δ + 1) ≤ n` (`3 ≤ ℓ`); sufficiency fails for
`ℓ = 1` and `ℓ = 2` (see `README.md#formalization-notes`). Here `theorem2_necessity` holds
for all `n`, while `theorem2_sufficiency` and `theorem2_iff` require `3 * (δ + 1) ≤ n`.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2202_03301

/-! ### 1. Special Parity-Check Matrix `\eqref{2.1}` -/

section SpecialPCM

/-- Right-hand `(δ - 1) × 2` blocks `(p_i | q_i)` of `\eqref{2.1}`. -/
def specialQ {F : Type*} {ℓ δ : ℕ} (p q_vec : Fin ℓ → Fin (δ - 1) → F) :
    Fin ℓ → Matrix (Fin (δ - 1)) (Fin 2) F := fun i a b ↦ Fin.cases (p i a) (fun _ ↦ q_vec i a) b

/-- Defining equation for `specialQ`. -/
theorem specialQ_def {F : Type*} {ℓ δ : ℕ} (p q_vec : Fin ℓ → Fin (δ - 1) → F) :
    specialQ p q_vec = fun i a b ↦ Fin.cases (p i a) (fun _ ↦ q_vec i a) b := by
  unfold specialQ; rfl

@[simp, grind =] theorem specialQ_apply_zero {F : Type*} {ℓ δ : ℕ}
    (p q_vec : Fin ℓ → Fin (δ - 1) → F) (i : Fin ℓ) (a : Fin (δ - 1)) :
    specialQ p q_vec i a 0 = p i a := by unfold specialQ; rfl

@[simp, grind =] theorem specialQ_apply_one {F : Type*} {ℓ δ : ℕ}
    (p q_vec : Fin ℓ → Fin (δ - 1) → F) (i : Fin ℓ) (a : Fin (δ - 1)) :
    specialQ p q_vec i a 1 = q_vec i a := by unfold specialQ; rfl

/-- Lower `3 × 2` blocks `(u_i | v_i)` of `\eqref{2.1}`. -/
def specialV {F : Type*} {ℓ : ℕ} (u v : Fin ℓ → Fin 3 → F) :
    Fin ℓ → Matrix (Fin 3) (Fin 2) F := fun i m b ↦ Fin.cases (u i m) (fun _ ↦ v i m) b

/-- Defining equation for `specialV`. -/
theorem specialV_def {F : Type*} {ℓ : ℕ} (u v : Fin ℓ → Fin 3 → F) :
    specialV u v = fun i m b ↦ Fin.cases (u i m) (fun _ ↦ v i m) b := by unfold specialV; rfl

@[simp, grind =] theorem specialV_apply_zero {F : Type*} {ℓ : ℕ} (u v : Fin ℓ → Fin 3 → F)
    (i : Fin ℓ) (m : Fin 3) : specialV u v i m 0 = u i m := by unfold specialV; rfl

@[simp, grind =] theorem specialV_apply_one {F : Type*} {ℓ : ℕ} (u v : Fin ℓ → Fin 3 → F)
    (i : Fin ℓ) (m : Fin 3) : specialV u v i m 1 = v i m := by unfold specialV; rfl

/-- Special parity-check matrix `\eqref{2.1}` for an optimal `(r = 2, δ)` LRC with `d = 2δ + 2`.
-/
def specialPCM {F : Type*} [Field F] {ℓ δ : ℕ} (p q_vec : Fin ℓ → Fin (δ - 1) → F)
    (u v : Fin ℓ → Fin 3 → F) :
    Matrix ((Fin ℓ × Fin (δ - 1)) ⊕ Fin 3) (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2)) F :=
  standardPCM (specialQ p q_vec) (specialV u v)

/-- Defining equation for `specialPCM`. -/
theorem specialPCM_def {F : Type*} [Field F] {ℓ δ : ℕ} (p q_vec : Fin ℓ → Fin (δ - 1) → F)
    (u v : Fin ℓ → Fin 3 → F) :
    specialPCM p q_vec u v = standardPCM (specialQ p q_vec) (specialV u v) := by
  unfold specialPCM; rfl

@[simp, grind =] theorem specialPCM_apply_inl_inl {F : Type*} [Field F] {ℓ δ : ℕ}
    (p q_vec : Fin ℓ → Fin (δ - 1) → F) (u v : Fin ℓ → Fin 3 → F)
    (i i' : Fin ℓ) (a a' : Fin (δ - 1)) :
    specialPCM p q_vec u v (Sum.inl (i, a)) (i', Sum.inl a') =
      if i = i' ∧ a = a' then 1 else 0 := by rw [specialPCM_def, standardPCM_apply_inl_inl]

@[simp, grind =] theorem specialPCM_apply_inl_inr {F : Type*} [Field F] {ℓ δ : ℕ}
    (p q_vec : Fin ℓ → Fin (δ - 1) → F) (u v : Fin ℓ → Fin 3 → F)
    (i i' : Fin ℓ) (a : Fin (δ - 1)) (b : Fin 2) :
    specialPCM p q_vec u v (Sum.inl (i, a)) (i', Sum.inr b) =
      if i = i' then specialQ p q_vec i a b else 0 := by
  rw [specialPCM_def, standardPCM_apply_inl_inr]

@[simp, grind =] theorem specialPCM_apply_inr_inl {F : Type*} [Field F] {ℓ δ : ℕ}
    (p q_vec : Fin ℓ → Fin (δ - 1) → F) (u v : Fin ℓ → Fin 3 → F)
    (m : Fin 3) (i' : Fin ℓ) (a' : Fin (δ - 1)) :
    specialPCM p q_vec u v (Sum.inr m) (i', Sum.inl a') = 0 := by
  rw [specialPCM_def, standardPCM_apply_inr_inl]

@[simp, grind =] theorem specialPCM_apply_inr_inr {F : Type*} [Field F] {ℓ δ : ℕ}
    (p q_vec : Fin ℓ → Fin (δ - 1) → F) (u v : Fin ℓ → Fin 3 → F)
    (m : Fin 3) (i' : Fin ℓ) (b : Fin 2) :
    specialPCM p q_vec u v (Sum.inr m) (i', Sum.inr b) = specialV u v i' m b := by
  rw [specialPCM_def, standardPCM_apply_inr_inr]

/-- Check characterization for `specialPCM p q_vec u v`. -/
theorem mem_checkedBy_specialPCM_iff {F : Type*} [Field F] {ℓ δ : ℕ}
    (p q_vec : Fin ℓ → Fin (δ - 1) → F) (u v : Fin ℓ → Fin 3 → F)
    (x : (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2)) → F) :
    x ∈ (specialPCM p q_vec u v).checkedBy ↔
      (∀ i : Fin ℓ, ∀ a : Fin (δ - 1),
        x (i, Sum.inl a) = -(x (i, Sum.inr 0) * p i a + x (i, Sum.inr 1) * q_vec i a)) ∧
      (∑ i : Fin ℓ, (x (i, Sum.inr 0) • u i + x (i, Sum.inr 1) • v i)) = 0 := by
  rw [Matrix.mem_checkedBy_iff, specialPCM_def, mulVec_standardPCM_eq_zero_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) ?_
  · rw [← Matrix.mem_checkedBy_iff, mem_checkedBy_localCheckBlock_iff]
    exact forall_congr' fun a ↦ by simp [Fin.sum_univ_two, mul_comm]
  · simp_rw [show ∀ i : Fin ℓ, specialV u v i *ᵥ (fun b ↦ x (i, Sum.inr b)) =
        x (i, Sum.inr 0) • u i + x (i, Sum.inr 1) • v i from fun i ↦ by
      ext m; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]]

/-- Every optimal `(r = 2, δ)` LRC with disjoint MDS repair groups and `d = 2δ + 2` (`2 ≤ δ`)
has lower-row count `u = 3` and is permutation-equivalent to a code checked by a full-row-rank
`specialPCM p q_vec u v` with nonzero `p, q_vec` and MDS local blocks. -/
theorem exists_specialPCM_of_optimal_r_two {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2)
    (hopt : 2 * δ + 2 = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ) :
    let ℓ := Fintype.card ι / (δ + 1)
    Fintype.card ι - Module.finrank F C - ℓ * (δ - 1) = 3 ∧
    ∃ (e : (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2)) ≃ ι)
      (p q_vec : Fin ℓ → Fin (δ - 1) → F) (u v : Fin ℓ → Fin 3 → F),
      (∀ i a, p i a ≠ 0) ∧ (∀ i a, q_vec i a ≠ 0) ∧
      (∀ i, TauCeti.IsMDS (localCheckBlock (specialQ p q_vec i)).checkedBy ∧
        Module.finrank F (localCheckBlock (specialQ p q_vec i)).checkedBy = 2) ∧
      (TauCeti.reindex C e).IsParityCheckMatrix (specialPCM p q_vec u v) ∧
      LinearIndependent F (specialPCM p q_vec u v).row := by
  have h2d : 2 + δ - 1 = δ + 1 := by omega
  have hfin := finrank_dual_eq_of_isOptimalInfoLocalCode (by omega) (by omega) hdisj.dvd_card
    (TauCeti.isOptimalInfoLocalCode_iff.mpr
      ⟨hC, (hdisj.hasAllSymbolLocality (by omega)).hasInfoLocality, hd.trans hopt⟩)
  rw [hd, lowerRowsParam_r_two_d_two_mul_add_two hδ, h2d] at hfin
  have hu : Fintype.card ι - Module.finrank F C - (Fintype.card ι / (δ + 1)) * (δ - 1) = 3 := by
    omega
  have hstd := exists_standardPCM_of_hasDisjointMdsRepairGroups (by omega : 1 ≤ 2) hδ hdisj
  dsimp only at hstd ⊢; rw [h2d] at hstd
  rcases hstd with ⟨-, e₀, Q, V, hQ_nz, hloc, hpc, hli⟩
  let p := fun i a ↦ Q i a 0
  let q_vec := fun i a ↦ Q i a 1
  let u_sub := fun i m ↦ V i (Fin.cast hu.symm m) 0
  let v_sub := fun i m ↦ V i (Fin.cast hu.symm m) 1
  have hQ_eq : specialQ p q_vec = Q := by ext i a b; fin_cases b <;> rfl
  have hV_eq : ∀ i m b, specialV u_sub v_sub i m b = V i (Fin.cast hu.symm m) b :=
    fun i m b ↦ by fin_cases b <;> rfl
  let σ := Equiv.sumCongr (Equiv.refl (Fin (Fintype.card ι / (δ + 1)) × Fin (δ - 1)))
    (finCongr hu.symm)
  have hPCM_eq : specialPCM p q_vec u_sub v_sub = (standardPCM Q V).submatrix σ id := by
    ext row col
    rcases row with ⟨i, a⟩ | m <;> rcases col with ⟨i', a' | b⟩ <;> simp [hQ_eq, hV_eq, σ]
  have hpc' : (TauCeti.reindex C e₀).IsParityCheckMatrix (specialPCM p q_vec u_sub v_sub) := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hpc ⊢; rw [hPCM_eq, ← hpc]; ext x
    simp only [Matrix.mem_checkedBy_iff, funext_iff, Pi.zero_apply]
    change (∀ r, (standardPCM Q V *ᵥ x) (σ r) = 0) ↔ _
    exact ⟨fun h r ↦ by simpa using h (σ.symm r), fun h r ↦ h (σ r)⟩
  refine ⟨hu, e₀, p, q_vec, u_sub, v_sub, fun i a ↦ hQ_nz i a 0, fun i a ↦ hQ_nz i a 1,
    fun i ↦ by rw [hQ_eq]; exact hloc i, hpc', hPCM_eq ▸ hli.comp σ σ.injective⟩

end SpecialPCM

/-! ### 2. Lemma 4 and Claim 1 -/

section Lemma4AndClaim1

/-- Two-column subspace $\mathcal{V}_i = \mathrm{Span}\{\mathbf{u}_i, \mathbf{v}_i\}$ inside
`Fin 3 → F`. -/
def blockSpan {F : Type*} [Field F] (u v : Fin 3 → F) : Submodule F (Fin 3 → F) :=
  Submodule.span F {u, v}

/-- Defining equation for `blockSpan`. -/
theorem blockSpan_def {F : Type*} [Field F] (u v : Fin 3 → F) :
    blockSpan u v = Submodule.span F {u, v} := by unfold blockSpan; rfl

/-- Membership characterization for `blockSpan`. -/
theorem mem_blockSpan_iff {F : Type*} [Field F] {u v w : Fin 3 → F} :
    w ∈ blockSpan u v ↔ ∃ a b : F, a • u + b • v = w := by
  rw [blockSpan_def, Submodule.mem_span_pair]

private lemma linearIndependent_pair_iff_finrank {F : Type*} [Field F] {u v : Fin 3 → F} :
    LinearIndependent F ![u, v] ↔ Module.finrank F (blockSpan u v) = 2 := by
  have hsp : blockSpan u v = Submodule.span F (Set.range ![u, v]) := by
    rw [blockSpan_def]; congr 1; ext w; simp [or_comm]
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change 2 = Module.finrank F (Submodule.span F (Set.range ![u, v])) ↔ _; rw [← hsp, eq_comm]

private lemma pair_comb_eq_zero {F : Type*} [Field F] {u v : Fin 3 → F}
    (hli : LinearIndependent F ![u, v]) {α β : F} (h : α • u + β • v = 0) : α = 0 ∧ β = 0 := by
  rw [Fintype.linearIndependent_iff] at hli
  have hcf := hli ![α, β] (by simpa [Fin.sum_univ_two] using h); exact ⟨hcf 0, hcf 1⟩

private lemma pair_comb_ne_zero {F : Type*} [Field F] {u v : Fin 3 → F}
    (hli : LinearIndependent F ![u, v]) {α β : F} (hab : (α, β) ≠ 0) : α • u + β • v ≠ 0 :=
  fun h0 ↦ hab (Prod.ext (pair_comb_eq_zero hli h0).1 (pair_comb_eq_zero hli h0).2)

private def blockVec {F : Type*} [Field F] {ℓ δ : ℕ} (p q_vec : Fin ℓ → Fin (δ - 1) → F)
    (i : Fin ℓ) (α β : F) : Fin ℓ × (Fin (δ - 1) ⊕ Fin 2) → F := fun q ↦
  if q.1 = i then match q.2 with
    | Sum.inl a => -(α * p i a + β * q_vec i a) | Sum.inr 0 => α | Sum.inr 1 => β
  else 0

private lemma hammingNorm_blockVec_le {F : Type*} [DecidableEq F] [Field F] {ℓ δ : ℕ}
    (hδ : 1 ≤ δ) (p q_vec : Fin ℓ → Fin (δ - 1) → F) (i : Fin ℓ) (α β : F) :
    hammingNorm (blockVec p q_vec i α β) ≤ δ + 1 ∧
      (∀ s₀, blockVec p q_vec i α β (i, s₀) = 0 → hammingNorm (blockVec p q_vec i α β) ≤ δ) := by
  let S := Finset.univ.image (fun s : Fin (δ - 1) ⊕ Fin 2 ↦ (i, s))
  have hS : S.card = δ + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hmemS : ∀ {q}, blockVec p q_vec i α β q ≠ 0 → q ∈ S := fun {q} hq ↦ Finset.mem_image.mpr
    ⟨q.2, Finset.mem_univ _, Prod.ext (Eq.symm (by_contra fun h ↦ hq (by simp [blockVec, h]))) rfl⟩
  refine ⟨(Finset.card_le_card (t := S) fun q hq ↦
      hmemS (Finset.mem_filter.mp hq).2).trans hS.le, fun s₀ hs₀ ↦ ?_⟩
  refine (Finset.card_le_card (t := S.erase (i, s₀)) fun q hq ↦ ?_).trans (le_of_eq ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact Finset.mem_erase.mpr ⟨fun h ↦ hq (h ▸ hs₀), hmemS hq⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨s₀, Finset.mem_univ _, rfl⟩), hS]; omega

private lemma blockVec_local_check {F : Type*} [Field F] {ℓ δ : ℕ}
    (p q_vec : Fin ℓ → Fin (δ - 1) → F) (i : Fin ℓ) (α β : F) (k : Fin ℓ) (a : Fin (δ - 1)) :
    blockVec p q_vec i α β (k, Sum.inl a) = -(blockVec p q_vec i α β (k, Sum.inr 0) * p k a +
      blockVec p q_vec i α β (k, Sum.inr 1) * q_vec k a) := by
  by_cases hk : k = i <;> simp [blockVec, hk]

private lemma blockVec_sum {F : Type*} [Field F] {ℓ δ : ℕ} (p q_vec : Fin ℓ → Fin (δ - 1) → F)
    (u v : Fin ℓ → Fin 3 → F) (i : Fin ℓ) (α β : F) :
    (∑ k : Fin ℓ, (blockVec p q_vec i α β (k, Sum.inr 0) • u k +
      blockVec p q_vec i α β (k, Sum.inr 1) • v k)) = α • u i + β • v i := by
  rw [Finset.sum_eq_single i (fun _ _ hk ↦ by simp [blockVec, hk])
    (fun hi ↦ absurd (Finset.mem_univ _) hi)]; simp [blockVec]

/-- **Lemma 4 (, part (i))**: if `specialPCM p q_vec u v` has minimum distance at
least `2 * δ + 2` (`2 ≤ δ`), then `Module.finrank F (blockSpan (u i) (v i)) = 2` for every `i`.
-/
theorem lemma4_finrank_eq_two {F : Type*} [Field F] [DecidableEq F] {ℓ δ : ℕ} (hδ : 2 ≤ δ)
    {p q_vec : Fin ℓ → Fin (δ - 1) → F} {u v : Fin ℓ → Fin 3 → F}
    (hd : 2 * δ + 2 ≤ ((specialPCM p q_vec u v).checkedBy :
      Set (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2) → F)).hammingMinDist)
    (i : Fin ℓ) : Module.finrank F (blockSpan (u i) (v i)) = 2 := by
  by_contra hne
  rw [← linearIndependent_pair_iff_finrank, Fintype.linearIndependent_iff] at hne; push Not at hne
  rcases hne with ⟨c, hsum, j₀, hj₀⟩
  have hab : (c 0, c 1) ≠ 0 := fun h0 ↦ hj₀ <| by
    fin_cases j₀; exacts [congrArg Prod.fst h0, congrArg Prod.snd h0]
  have hx_mem : blockVec p q_vec i (c 0) (c 1) ∈ (specialPCM p q_vec u v).checkedBy :=
    (mem_checkedBy_specialPCM_iff p q_vec u v _).mpr ⟨blockVec_local_check p q_vec i _ _,
      by rw [blockVec_sum]; simpa [Fin.sum_univ_two] using hsum⟩
  have hx_ne : blockVec p q_vec i (c 0) (c 1) ≠ 0 := fun h0 ↦ hab <| Prod.ext
    (by simpa [blockVec] using congrFun h0 (i, Sum.inr 0))
    (by simpa [blockVec] using congrFun h0 (i, Sum.inr 1))
  have hnorm := (hammingNorm_blockVec_le (by omega) p q_vec i (c 0) (c 1)).1
  have hmin := Set.hammingMinDist_le_hammingNorm
    (specialPCM p q_vec u v).checkedBy.zero_mem hx_mem hx_ne; omega

private lemma not_mem_other_blockSpan_aux {F : Type*} [Field F] [DecidableEq F] {ℓ δ : ℕ}
    (hδ : 2 ≤ δ) {p q_vec : Fin ℓ → Fin (δ - 1) → F} {u v : Fin ℓ → Fin 3 → F}
    (hd : 2 * δ + 2 ≤ ((specialPCM p q_vec u v).checkedBy :
      Set (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2) → F)).hammingMinDist)
    {i j : Fin ℓ} (hij : i ≠ j) {α β : F} (hab : (α, β) ≠ 0) (s₀ : Fin (δ - 1) ⊕ Fin 2)
    (hs₀ : match s₀ with
      | Sum.inl m => -(α * p i m + β * q_vec i m) = 0 | Sum.inr 0 => α = 0 | Sum.inr 1 => β = 0) :
    α • u i + β • v i ∉ blockSpan (u j) (v j) := by
  intro hmem; rcases mem_blockSpan_iff.mp hmem with ⟨γ, η, hcomb⟩
  let x₁ := blockVec p q_vec i α β; let x₂ := blockVec p q_vec j (-γ) (-η); let x := x₁ + x₂
  have hx_mem : x ∈ (specialPCM p q_vec u v).checkedBy := by
    rw [mem_checkedBy_specialPCM_iff]; refine ⟨fun k a ↦ ?_, ?_⟩
    · dsimp only [x, x₁, x₂, Pi.add_apply]; rw [blockVec_local_check, blockVec_local_check]; ring
    · rw [show (∑ k, (x (k, Sum.inr 0) • u k + x (k, Sum.inr 1) • v k)) =
          (∑ k, (x₁ (k, Sum.inr 0) • u k + x₁ (k, Sum.inr 1) • v k)) +
            (∑ k, (x₂ (k, Sum.inr 0) • u k + x₂ (k, Sum.inr 1) • v k)) by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [x, Pi.add_apply, add_smul]; abel,
        blockVec_sum, blockVec_sum, ← hcomb]; module
  have hx_ne : x ≠ 0 := fun h0 ↦ hab <| Prod.ext
    (by simpa [x, x₁, x₂, blockVec, hij] using congrFun h0 (i, Sum.inr 0))
    (by simpa [x, x₁, x₂, blockVec, hij] using congrFun h0 (i, Sum.inr 1))
  have hx₁_s₀ : x₁ (i, s₀) = 0 := by
    rcases s₀ with m | b; · simpa [x₁, blockVec] using hs₀
    · fin_cases b <;> simpa [x₁, blockVec] using hs₀
  have hnorm_add : hammingNorm x ≤ hammingNorm x₁ + hammingNorm x₂ :=
    (Finset.card_le_card fun q hq ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      by_contra h0; push Not at h0; exact hq (by simp [x, h0.1, h0.2])).trans
      (Finset.card_union_le _ _)
  have h1 : hammingNorm x₁ ≤ δ := (hammingNorm_blockVec_le (by omega) p q_vec i α β).2 s₀ hx₁_s₀
  have h2 : hammingNorm x₂ ≤ δ + 1 := (hammingNorm_blockVec_le (by omega) p q_vec j (-γ) (-η)).1
  have hmin := Set.hammingMinDist_le_hammingNorm
    (specialPCM p q_vec u v).checkedBy.zero_mem hx_mem hx_ne; omega

/-- **Lemma 4 (, part (ii))**: if `specialPCM p q_vec u v` has minimum distance at
least `2 * δ + 2` (`2 ≤ δ`), then for `i ≠ j` and any `(a, b) ≠ 0` satisfying
`a * p i m + b * q_vec i m = 0`, none of `u i`, `v i`, `a • u i + b • v i` lies in
`blockSpan (u j) (v j)`. -/
theorem lemma4_not_mem_other_blockSpan {F : Type*} [Field F] [DecidableEq F] {ℓ δ : ℕ}
    (hδ : 2 ≤ δ) {p q_vec : Fin ℓ → Fin (δ - 1) → F} {u v : Fin ℓ → Fin 3 → F}
    (hd : 2 * δ + 2 ≤ ((specialPCM p q_vec u v).checkedBy :
      Set (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2) → F)).hammingMinDist)
    {i j : Fin ℓ} (hij : i ≠ j) (m : Fin (δ - 1)) {a b : F}
    (hab : (a, b) ≠ 0) (heq : a * p i m + b * q_vec i m = 0) :
    u i ∉ blockSpan (u j) (v j) ∧ v i ∉ blockSpan (u j) (v j) ∧
    (a • u i + b • v i) ∉ blockSpan (u j) (v j) :=
  ⟨by simpa using not_mem_other_blockSpan_aux hδ hd hij (α := 1) (β := 0) (by simp) (Sum.inr 1) rfl,
   by simpa using not_mem_other_blockSpan_aux hδ hd hij (α := 0) (β := 1) (by simp) (Sum.inr 0) rfl,
   not_mem_other_blockSpan_aux hδ hd hij hab (Sum.inl m) (by simp [heq])⟩

private lemma hammingMinDist_localCheckBlock_eq {F : Type*} [Field F] [DecidableEq F] {δ : ℕ}
    (hδ : 1 ≤ δ) {Q : Matrix (Fin (δ - 1)) (Fin 2) F}
    (hmds : TauCeti.IsMDS (localCheckBlock Q).checkedBy)
    (hdim : Module.finrank F (localCheckBlock Q).checkedBy = 2) :
    ((localCheckBlock Q).checkedBy : Set (Fin (δ - 1) ⊕ Fin 2 → F)).hammingMinDist = δ := by
  have heq := hmds.hammingMinDist_eq
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim] at heq; omega

/-- **Claim 1**: in an MDS local block `i` of dimension `2` with `dim(blockSpan (u i) (v i)) = 2`,
distinct rows `m ≠ m'` yield distinct `1`-subspaces `Span{a • u i + b • v i}` and
`Span{a' • u i + b' • v i}`. -/
theorem claim1_distinct_one_subspaces {F : Type*} [Field F] [DecidableEq F] {ℓ δ : ℕ}
    {p q_vec : Fin ℓ → Fin (δ - 1) → F} {u v : Fin ℓ → Fin 3 → F} {i : Fin ℓ}
    (hmds : TauCeti.IsMDS (localCheckBlock (specialQ p q_vec i)).checkedBy)
    (hdim_loc : Module.finrank F (localCheckBlock (specialQ p q_vec i)).checkedBy = 2)
    (hdim_blk : Module.finrank F (blockSpan (u i) (v i)) = 2)
    {m m' : Fin (δ - 1)} (hmm' : m ≠ m') {a b a' b' : F}
    (hab : (a, b) ≠ 0) (hab' : (a', b') ≠ 0)
    (heq : a * p i m + b * q_vec i m = 0) (heq' : a' * p i m' + b' * q_vec i m' = 0) :
    Submodule.span F {a • u i + b • v i} ≠ Submodule.span F {a' • u i + b' • v i} := by
  intro hsp
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hsp ▸ Submodule.subset_span (Set.mem_singleton (a • u i + b • v i)))
  have hzero : (c * a' - a) • u i + (c * b' - b) • v i = 0 := by
    rw [sub_smul, sub_smul, mul_smul, mul_smul, ← add_sub_add_comm, ← smul_add, hc, sub_self]
  obtain ⟨hca0, hcb0⟩ := pair_comb_eq_zero (linearIndependent_pair_iff_finrank.mpr hdim_blk) hzero
  have hca : a = c * a' := (sub_eq_zero.mp hca0).symm
  have hcb : b = c * b' := (sub_eq_zero.mp hcb0).symm
  have hc_ne : c ≠ 0 := fun hc0 ↦ hab (by simp [hca, hcb, hc0])
  have heq_m : a' * p i m + b' * q_vec i m = 0 := (mul_eq_zero.mp (by
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← hca, ← hcb, heq])).resolve_left hc_ne
  let y : Fin (δ - 1) ⊕ Fin 2 → F := fun s ↦ match s with
    | Sum.inl s' => -(a' * p i s' + b' * q_vec i s') | Sum.inr 0 => a' | Sum.inr 1 => b'
  have hy_mem : y ∈ (localCheckBlock (specialQ p q_vec i)).checkedBy :=
    (mem_checkedBy_localCheckBlock_iff _ _).mpr fun s' ↦ by simp [y, Fin.sum_univ_two, mul_comm]
  have hy_ne : y ≠ 0 := fun h0 ↦ hab' <| Prod.ext
    (by simpa [y] using congrFun h0 (Sum.inr 0)) (by simpa [y] using congrFun h0 (Sum.inr 1))
  have h2_le : 2 ≤ δ - 1 := Nat.succ_le_of_lt
    (by simpa using Fintype.one_lt_card_iff.mpr ⟨m, m', hmm'⟩)
  have hnorm : hammingNorm y ≤ δ - 1 := by
    let S := (Finset.univ.erase (Sum.inl m : Fin (δ - 1) ⊕ Fin 2)).erase (Sum.inl m')
    refine (Finset.card_le_card (t := S) fun s hs ↦ ?_).trans (le_of_eq ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine Finset.mem_erase.mpr ⟨by rintro rfl; exact hs (by dsimp [y]; rw [heq', neg_zero]),
        Finset.mem_erase.mpr ⟨by rintro rfl; exact hs (by dsimp [y]; rw [heq_m, neg_zero]),
          Finset.mem_univ _⟩⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨fun h ↦ hmm'.symm (Sum.inl_injective h), Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]; omega
  have hd_eq := hammingMinDist_localCheckBlock_eq (by omega) hmds hdim_loc
  have hmin := Set.hammingMinDist_le_hammingNorm
    (localCheckBlock (specialQ p q_vec i)).checkedBy.zero_mem hy_mem hy_ne; omega

end Lemma4AndClaim1

/-! ### 3. Repaired Theorem 2: Necessity, Sufficiency, and Equivalence -/

section Theorem2

open scoped LinearAlgebra.Projectivization

private lemma finite_proj2 (F : Type*) [Field F] [Finite F] : Finite (ℙ F (Fin 3 → F)) :=
  Nat.finite_of_card_ne_zero
    (by rw [FiniteFieldIncidence.natCard_projectivization_fin_three]; positivity)

private lemma span_singleton_eq_iff_mk_eq {F : Type*} [Field F] {v w : Fin 3 → F}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    Submodule.span F {v} = Submodule.span F {w} ↔
      Projectivization.mk F v hv = Projectivization.mk F w hw := by
  rw [Projectivization.mk_eq_mk_iff']; refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · exact Submodule.mem_span_singleton.mp (by rw [← h]; exact Submodule.subset_span rfl)
  · have hc0 : c ≠ 0 := fun h0 ↦ hv (by rw [← hc, h0, zero_smul])
    rw [← hc]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) w

private lemma mk_linear_comb_eq_iff {F : Type*} [Field F] {u v : Fin 3 → F}
    (hli : LinearIndependent F ![u, v]) {α₁ β₁ α₂ β₂ : F}
    (h₁ : α₁ • u + β₁ • v ≠ 0) (h₂ : α₂ • u + β₂ • v ≠ 0) :
    Projectivization.mk F (α₁ • u + β₁ • v) h₁ =
      Projectivization.mk F (α₂ • u + β₂ • v) h₂ ↔ α₁ * β₂ = α₂ * β₁ := by
  rw [Projectivization.mk_eq_mk_iff']; refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hdet ↦ ?_⟩
  · have h0 : (α₁ - c * α₂) • u + (β₁ - c * β₂) • v = 0 := by
      rw [sub_smul, sub_smul, mul_smul, mul_smul, ← add_sub_add_comm, ← smul_add, hc, sub_self]
    obtain ⟨hcf0, hcf1⟩ := pair_comb_eq_zero hli h0
    rw [sub_eq_zero.mp hcf0, sub_eq_zero.mp hcf1]; ring
  · by_cases hα : α₂ = 0
    · have hβ : β₂ ≠ 0 := fun h0 ↦ h₂ (by simp [hα, h0])
      have hα₁ : α₁ = 0 := (mul_eq_zero.mp (by simpa [hα] using hdet)).resolve_right hβ
      exact ⟨β₁ * β₂⁻¹, by simp [hα, hα₁, smul_smul, mul_assoc, inv_mul_cancel₀ hβ]⟩
    · refine ⟨α₁ * α₂⁻¹, ?_⟩
      have hβ₁ : α₁ * α₂⁻¹ * β₂ = β₁ := by
        rw [mul_assoc, mul_comm α₂⁻¹ β₂, ← mul_assoc, hdet, mul_comm α₂ β₁, mul_assoc,
          mul_inv_cancel₀ hα, mul_one]
      rw [smul_add, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hα, mul_one, hβ₁]

private lemma linearIndependent_rep_pair_of_ne {F : Type*} [Field F]
    {p₁ p₂ : ℙ F (Fin 3 → F)} (hne : p₁ ≠ p₂) : LinearIndependent F ![p₁.rep, p₂.rep] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : c 0 • p₁.rep + c 1 • p₂.rep = 0 := by simpa [Fin.sum_univ_two] using hc
  by_cases hc0 : c 0 = 0
  · have hc1 : c 1 = 0 := (smul_eq_zero.mp (by simpa [hc0] using h0)).resolve_right p₂.rep_ne_zero
    intro j; fin_cases j <;> assumption
  · refine False.elim (hne ?_); rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨-((c 0)⁻¹ * c 1), by
      rw [neg_smul, ← smul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h0, inv_smul_smul₀ hc0]⟩

private lemma blockSpan_sup_eq_top_of_ne {F : Type*} [Field F]
    {V₁ V₂ : {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2}} (hne : V₁ ≠ V₂) :
    V₁.1 ⊔ V₂.1 = ⊤ := by
  by_contra htop
  have hlt : Module.finrank F (↥(V₁.1 ⊔ V₂.1)) < 3 := by
    simpa [Module.finrank_fin_fun] using
      Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
  have heq₁ : V₁.1 = V₁.1 ⊔ V₂.1 := Submodule.eq_of_le_of_finrank_eq le_sup_left
    (le_antisymm (Submodule.finrank_mono le_sup_left) (by have := V₁.2; omega))
  have heq₂ : V₂.1 = V₁.1 ⊔ V₂.1 := Submodule.eq_of_le_of_finrank_eq le_sup_right
    (le_antisymm (Submodule.finrank_mono le_sup_right) (by have := V₂.2; omega))
  exact hne (Subtype.ext (heq₁.trans heq₂.symm))

/-- **Theorem 2 (, unconditional necessity)**: any optimal `(r = 2, δ)` LRC with
disjoint MDS repair groups and `d = 2δ + 2` (`2 ≤ δ`) yields `ℓ = n / (δ + 1)` distinct
`2`-subspaces of `Fin 3 → F`, each having at most `q - δ` intersection points with the others.
-/
theorem theorem2_necessity {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2)
    (hopt : 2 * δ + 2 = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ) :
    ∃ V : Fin (Fintype.card ι / (δ + 1)) →
        {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2},
      Function.Injective V ∧ ∀ i, subspaceInterCount V i ≤ Fintype.card F - δ := by
  classical
  have _ : Finite (ℙ F (Fin 3 → F)) := finite_proj2 F
  obtain ⟨-, e, p, q_vec, u, v, hp, hq, hloc, hpc, -⟩ :=
    exists_specialPCM_of_optimal_r_two hδ hC hdisj hd hopt
  have hd_pcm : 2 * δ + 2 ≤ ((specialPCM p q_vec u v).checkedBy :
      Set (Fin (Fintype.card ι / (δ + 1)) × (Fin (δ - 1) ⊕ Fin 2) → F)).hammingMinDist := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hpc
    rw [hpc, TauCeti.hammingMinDist_reindex, hd]
  have hdim : ∀ i, Module.finrank F (blockSpan (u i) (v i)) = 2 := lemma4_finrank_eq_two hδ hd_pcm
  let V : Fin (Fintype.card ι / (δ + 1)) →
      {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2} :=
    fun i ↦ ⟨blockSpan (u i) (v i), hdim i⟩
  have hm0 : Fin (δ - 1) := ⟨0, by omega⟩
  have hnot_i : ∀ {i j : Fin _}, i ≠ j → ∀ m, u i ∉ blockSpan (u j) (v j) ∧
      v i ∉ blockSpan (u j) (v j) ∧ (q_vec i m • u i + (-p i m) • v i) ∉ blockSpan (u j) (v j) :=
    fun {i j} hij m ↦ lemma4_not_mem_other_blockSpan hδ hd_pcm hij m
      (fun h0 ↦ hp i m (neg_eq_zero.mp (congrArg Prod.snd h0))) (by ring)
  have hinj : Function.Injective V := fun i j hij ↦ by
    by_contra hne
    have hmem : u i ∈ (V i).1 := by
      dsimp [V]; rw [blockSpan_def]; exact Submodule.subset_span (by simp)
    rw [hij] at hmem; exact (hnot_i hne hm0).1 hmem
  refine ⟨V, hinj, fun i ↦ ?_⟩
  have hli := linearIndependent_pair_iff_finrank.mpr (hdim i)
  let coeff : Fin 2 ⊕ Fin (δ - 1) → F × F := fun t ↦ match t with
    | Sum.inl 0 => (1, 0) | Sum.inl 1 => (0, 1) | Sum.inr m => (q_vec i m, -p i m)
  have hcoeff_ne : ∀ t, coeff t ≠ 0 := fun t ↦ match t with
    | Sum.inl 0 => by simp [coeff] | Sum.inl 1 => by simp [coeff]
    | Sum.inr m => fun h0 ↦ hp i m (neg_eq_zero.mp (Prod.ext_iff.mp h0).2)
  let pts : Fin 2 ⊕ Fin (δ - 1) → ℙ F (Fin 3 → F) := fun t ↦
    Projectivization.mk F ((coeff t).1 • u i + (coeff t).2 • v i)
      (pair_comb_ne_zero hli (hcoeff_ne t))
  have hpts_inj : Function.Injective pts := fun t₁ t₂ ht ↦ by
    rcases t₁ with a₁ | m₁ <;> rcases t₂ with a₂ | m₂
    · fin_cases a₁ <;> fin_cases a₂ <;> first | rfl |
        (have h0 := (mk_linear_comb_eq_iff hli _ _).mp ht; dsimp [coeff] at h0; norm_num at h0)
    · have h0 := (mk_linear_comb_eq_iff hli _ _).mp ht; dsimp [coeff] at h0
      fin_cases a₁ <;> [exact absurd (by simpa using h0) (hp i m₂);
        exact absurd (by simpa using h0.symm) (hq i m₂)]
    · have h0 := (mk_linear_comb_eq_iff hli _ _).mp ht; dsimp [coeff] at h0
      fin_cases a₂ <;> [exact absurd (by simpa using h0) (hp i m₁);
        exact absurd (by simpa using h0) (hq i m₁)]
    · by_contra hne; exact claim1_distinct_one_subspaces (hloc i).1 (hloc i).2 (hdim i)
        (fun h ↦ hne (congrArg Sum.inr h)) (hcoeff_ne (Sum.inr m₁)) (hcoeff_ne (Sum.inr m₂))
        (by ring) (by ring) ((span_singleton_eq_iff_mk_eq _ _).mpr ht)
  let U : Set (ℙ F (Fin 3 → F)) := ⋃ j ∈ ({j : Fin (Fintype.card ι / (δ + 1)) | j ≠ i} : Set _),
    ((V i).1.projectivization : Set (ℙ F (Fin 3 → F))) ∩
      ((V j).1.projectivization : Set (ℙ F (Fin 3 → F)))
  have hU_sub : U ⊆ ((V i).1.projectivization : Set (ℙ F (Fin 3 → F))) := fun _ hP ↦ by
    simp only [U, Set.mem_iUnion, Set.mem_inter_iff, exists_prop] at hP; exact hP.choose_spec.2.1
  have hpts_sub : Set.range pts ⊆ ((V i).1.projectivization : Set (ℙ F (Fin 3 → F))) := by
    rintro _ ⟨t, rfl⟩; rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
    exact mem_blockSpan_iff.mpr ⟨(coeff t).1, (coeff t).2, rfl⟩
  have hdisj_U : Disjoint U (Set.range pts) := by
    rw [Set.disjoint_left]; rintro _ hP ⟨t, rfl⟩
    simp only [U, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop,
      SetLike.mem_coe] at hP
    rcases hP with ⟨j, hji, -, hPj⟩
    dsimp only [pts] at hPj
    rw [Submodule.mk_mem_projectivization_iff] at hPj
    rcases t with a | m
    · fin_cases a <;> [exact (hnot_i hji.symm hm0).1 (by simpa [coeff] using hPj);
        exact (hnot_i hji.symm hm0).2.1 (by simpa [coeff] using hPj)]
    · exact (hnot_i hji.symm m).2.2 (by simpa [coeff] using hPj)
  have hsum_le : U.ncard + (Set.range pts).ncard ≤
      ((V i).1.projectivization : Set (ℙ F (Fin 3 → F))).ncard := by
    rw [← Set.ncard_union_eq hdisj_U (Set.toFinite U) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset hU_sub hpts_sub) (Set.toFinite _)
  have hpts_card : (Set.range pts).ncard = δ + 1 := by
    rw [Set.ncard_range_of_injective hpts_inj, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hVi_card : ((V i).1.projectivization : Set (ℙ F (Fin 3 → F))).ncard = Fintype.card F + 1 :=
    by rw [FiniteFieldIncidence.ncard_projectivization_of_finrank_two (hdim i),
      Nat.card_eq_fintype_card]
  rw [subspaceInterCount_def]; change U.ncard ≤ Fintype.card F - δ; omega

private lemma exists_noninter_points_of_subspace {F : Type*} [Field F] [Fintype F]
    {ℓ δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F)
    (V : Fin ℓ → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2})
    (hinter : ∀ i, subspaceInterCount V i ≤ Fintype.card F - δ) (i : Fin ℓ) :
    ∃ P : Fin 2 ⊕ Fin (δ - 1) → ℙ F (Fin 3 → F),
      Function.Injective P ∧ (∀ t, P t ∈ (V i).1.projectivization) ∧
      (∀ t, ∀ j ≠ i, P t ∉ (V j).1.projectivization) := by
  classical
  have _ : Finite (ℙ F (Fin 3 → F)) := finite_proj2 F
  let W := ((V i).1.projectivization : Set (ℙ F (Fin 3 → F)))
  let U : Set (ℙ F (Fin 3 → F)) := ⋃ j ∈ ({j : Fin ℓ | j ≠ i} : Set (Fin ℓ)),
    W ∩ ((V j).1.projectivization : Set (ℙ F (Fin 3 → F)))
  have hU_sub : U ⊆ W := fun _ hP ↦ by
    simp only [U, Set.mem_iUnion, Set.mem_inter_iff, exists_prop] at hP; exact hP.choose_spec.2.1
  have hU_le : U.ncard ≤ Fintype.card F - δ := by
    simpa [U, W, subspaceInterCount_def] using hinter i
  have hW_card : W.ncard = Fintype.card F + 1 := by
    rw [FiniteFieldIncidence.ncard_projectivization_of_finrank_two (V i).2,
      Nat.card_eq_fintype_card]
  have hS_ge : δ + 1 ≤ (W \ U).ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset hU_sub (Set.toFinite W); omega
  let Sfin := (Set.toFinite (W \ U)).toFinset
  have hSfin_card : δ + 1 ≤ Sfin.card := by
    rwa [← Set.ncard_coe_finset Sfin, Set.Finite.coe_toFinset]
  let eS := Sfin.equivFin.symm
  let eIdx : Fin 2 ⊕ Fin (δ - 1) ≃ Fin (δ + 1) :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (δ - 1) = δ + 1))
  refine ⟨fun t ↦ (eS (Fin.castLE hSfin_card (eIdx t))).1, fun t₁ t₂ ht ↦
      eIdx.injective (Fin.ext (by simpa using congrArg Fin.val (eS.injective (Subtype.ext ht)))),
    fun t ↦ ((Set.toFinite (W \ U)).mem_toFinset.mp (eS (Fin.castLE hSfin_card (eIdx t))).2).1,
    fun t j hji hPj ↦ ?_⟩
  have hm := (Set.toFinite (W \ U)).mem_toFinset.mp (eS (Fin.castLE hSfin_card (eIdx t))).2
  exact hm.2 (Set.mem_iUnion₂.mpr ⟨j, hji, hm.1, hPj⟩)

private lemma le_hammingMinDist_linearCode {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) {d : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) : d ≤ (C : Set (ι → F)).hammingMinDist := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup)
    fun h ↦ hv0 ((AddSubgroup.eq_bot_iff_forall _).mp h v hv)).mpr hd

private lemma card_inl_filter_add_two_le_hammingNorm {F : Type*} [DecidableEq F] [Zero F] {n : ℕ}
    (y : Fin n ⊕ Fin 2 → F) (h0 : y (Sum.inr 0) ≠ 0) (h1 : y (Sum.inr 1) ≠ 0) :
    (Finset.univ.filter fun m : Fin n ↦ y (Sum.inl m) ≠ 0).card + 2 ≤ hammingNorm y := by
  let N := Finset.univ.filter fun m : Fin n ↦ y (Sum.inl m) ≠ 0
  let S : Finset (Fin n ⊕ Fin 2) := insert (Sum.inr 0) (insert (Sum.inr 1) (N.image Sum.inl))
  have hcard : S.card = N.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inl_injective]
  refine hcard ▸ Finset.card_le_card fun s hs ↦ ?_
  rcases Finset.mem_insert.mp hs with rfl | hs'; · simpa using h0
  · rcases Finset.mem_insert.mp hs' with rfl | hs''; · simpa using h1
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs''; simpa using (Finset.mem_filter.mp hm).2

private lemma isMDS_localCheckBlock_of_pair {F : Type*} [Field F] [DecidableEq F] {δ : ℕ}
    (hδ : 2 ≤ δ) {p q : Fin (δ - 1) → F} (hp : ∀ m, p m ≠ 0) (hq : ∀ m, q m ≠ 0)
    (hdet : ∀ m m', m ≠ m' → p m * q m' ≠ p m' * q m) :
    let Q : Matrix (Fin (δ - 1)) (Fin 2) F := fun a b ↦ Fin.cases (p a) (fun _ ↦ q a) b
    TauCeti.IsMDS (localCheckBlock Q).checkedBy ∧
      Module.finrank F (localCheckBlock Q).checkedBy = 2 := by
  intro Q
  have hdim : Module.finrank F (localCheckBlock Q).checkedBy = 2 := by
    rw [Matrix.finrank_checkedBy, (linearIndependent_row_localCheckBlock Q).rank_matrix,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hne : (localCheckBlock Q).checkedBy ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim; omega
  have hdist : δ ≤ ((localCheckBlock Q).checkedBy :
      Set (Fin (δ - 1) ⊕ Fin 2 → F)).hammingMinDist := by
    refine le_hammingMinDist_linearCode hne fun y hy hy0 ↦ ?_
    by_contra hlt; push Not at hlt; rw [mem_checkedBy_localCheckBlock_iff] at hy
    let α := y (Sum.inr 0); let β := y (Sum.inr 1)
    have hy_inl : ∀ m, y (Sum.inl m) = -(α * p m + β * q m) := fun m ↦ by
      have h := hy m; rw [Fin.sum_univ_two] at h
      have h' : y (Sum.inl m) = -(p m * α + q m * β) := h; linear_combination h'
    have hab : α ≠ 0 ∨ β ≠ 0 := by
      by_contra h0; push Not at h0; apply hy0; ext s
      rcases s with m | b; · simp [hy_inl m, h0.1, h0.2]
      · fin_cases b <;> simp [α, β, h0]
    have hsingle : ∀ (b₀ : Fin 2), y (Sum.inr b₀) ≠ 0 → (∀ m, y (Sum.inl m) ≠ 0) → False :=
      fun b₀ hb₀ hnz ↦ by
        let S : Finset (Fin (δ - 1) ⊕ Fin 2) := insert (Sum.inr b₀) (Finset.univ.image Sum.inl)
        have hle : S.card ≤ hammingNorm y := Finset.card_le_card fun s hs ↦ by
          rcases Finset.mem_insert.mp hs with rfl | hs'; · simpa using hb₀
          · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hs'; simpa using hnz m
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_univ, Fintype.card_fin] at hle; omega
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := hab.resolve_left (not_not.mpr hα)
      exact hsingle 1 hβ fun m ↦ by
        rw [hy_inl m, hα, zero_mul, zero_add, neg_ne_zero]; exact mul_ne_zero hβ (hq m)
    · by_cases hβ : β = 0
      · exact hsingle 0 hα fun m ↦ by
          rw [hy_inl m, hβ, zero_mul, add_zero, neg_ne_zero]; exact mul_ne_zero hα (hp m)
      · have hN_le := card_inl_filter_add_two_le_hammingNorm y hα hβ
        have hZN : (Finset.univ.filter fun m : Fin (δ - 1) ↦ y (Sum.inl m) = 0).card +
            (Finset.univ.filter fun m : Fin (δ - 1) ↦ y (Sum.inl m) ≠ 0).card = δ - 1 := by
          simpa [ne_eq, Finset.card_univ, Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (fun m : Fin (δ - 1) ↦ y (Sum.inl m) = 0)
        obtain ⟨m, hmZ, m', hm'Z, hmm'⟩ := Finset.one_lt_card.mp (by omega :
          1 < (Finset.univ.filter fun m : Fin (δ - 1) ↦ y (Sum.inl m) = 0).card)
        have hm0 : α * p m + β * q m = 0 := by
          have := (Finset.mem_filter.mp hmZ).2; rwa [hy_inl m, neg_eq_zero] at this
        have hm'0 : α * p m' + β * q m' = 0 := by
          have := (Finset.mem_filter.mp hm'Z).2; rwa [hy_inl m', neg_eq_zero] at this
        have hzero : α * (p m * q m' - p m' * q m) = 0 := by
          linear_combination q m' * hm0 - q m * hm'0
        exact hdet m m' hmm' (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hα))
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim] at hsing
  refine ⟨(TauCeti.isMDS_iff_of_ne_bot hne).mpr ?_, hdim⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim]; omega

private lemma linearIndependent_row_specialPCM_of_sup_top {F : Type*} [Field F] {ℓ δ : ℕ}
    (hℓ : 2 ≤ ℓ) (p q_vec : Fin ℓ → Fin (δ - 1) → F) (u v : Fin ℓ → Fin 3 → F)
    (hdim : ∀ i, Module.finrank F (blockSpan (u i) (v i)) = 2)
    (hinj : Function.Injective fun i ↦ (⟨blockSpan (u i) (v i), hdim i⟩ :
      {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2})) :
    LinearIndependent F (specialPCM p q_vec u v).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc_inl : ∀ i a', c (Sum.inl (i, a')) = 0 := fun i a' ↦ by
    have h1 := congrFun hc (i, Sum.inl a')
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Matrix.row_apply, specialPCM_apply_inl_inl,
      specialPCM_apply_inr_inl, mul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx]) (fun hi ↦ absurd (Finset.mem_univ _) hi),
      Finset.sum_eq_single a' (fun _ _ hy ↦ by simp [hy]) (fun ha ↦ absurd (Finset.mem_univ _) ha)]
      at h1
    simpa using h1
  have hdot_uv : ∀ i (b : Fin 2), (fun m ↦ c (Sum.inr m)) ⬝ᵥ (if b = 0 then u i else v i) = 0 :=
    fun i b ↦ by
      have h1 := congrFun hc (i, Sum.inr b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, hc_inl,
        zero_mul, Finset.sum_const_zero, zero_add, Matrix.row_apply, specialPCM_apply_inr_inr,
        Pi.zero_apply] at h1
      fin_cases b <;> exact h1
  have hdot_blk : ∀ i, ∀ w ∈ blockSpan (u i) (v i), (fun m ↦ c (Sum.inr m)) ⬝ᵥ w = 0 :=
    fun i w hw ↦ by
      rcases mem_blockSpan_iff.mp hw with ⟨α, β, rfl⟩
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
        show (fun m ↦ c (Sum.inr m)) ⬝ᵥ u i = 0 by simpa using hdot_uv i 0,
        show (fun m ↦ c (Sum.inr m)) ⬝ᵥ v i = 0 by simpa using hdot_uv i 1]; simp
  have hsup := blockSpan_sup_eq_top_of_ne (hinj.ne
    (Fin.ne_of_val_ne Nat.zero_ne_one : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩))
  have hdot_all : ∀ w : Fin 3 → F, (fun m ↦ c (Sum.inr m)) ⬝ᵥ w = 0 := fun w ↦ by
    obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top :
      w ∈ blockSpan (u ⟨0, by omega⟩) (v ⟨0, by omega⟩) ⊔
        blockSpan (u ⟨1, by omega⟩) (v ⟨1, by omega⟩))
    rw [dotProduct_add, hdot_blk ⟨0, by omega⟩ w₀ hw₀, hdot_blk ⟨1, by omega⟩ w₁ hw₁, add_zero]
  rintro (⟨i, a'⟩ | m); exacts [hc_inl i a', by simpa using hdot_all (Pi.single m 1)]

private lemma puncture_specialPCM_eq_localCheckBlock {F : Type*} [Field F] {ℓ δ : ℕ}
    (hℓ : 3 ≤ ℓ) (p q_vec : Fin ℓ → Fin (δ - 1) → F) (u v : Fin ℓ → Fin 3 → F)
    (hdim : ∀ i, Module.finrank F (blockSpan (u i) (v i)) = 2)
    (hinj : Function.Injective fun i ↦ (⟨blockSpan (u i) (v i), hdim i⟩ :
      {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2})) (i : Fin ℓ) :
    let S : Finset (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2)) := Finset.univ.image (fun s ↦ (i, s))
    let e_i : ↥(S : Set (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2))) ≃ Fin (δ - 1) ⊕ Fin 2 :=
      { toFun := fun x ↦ x.1.2
        invFun := fun s ↦ ⟨(i, s), Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨s, Finset.mem_univ _, rfl⟩)⟩
        left_inv := fun ⟨⟨k, s⟩, hx⟩ ↦ by
          obtain ⟨_, -, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          obtain rfl : k = i := (Prod.ext_iff.mp h).1.symm; rfl
        right_inv := fun _ ↦ rfl }
    TauCeti.puncture (specialPCM p q_vec u v).checkedBy (S : Set _) =
      TauCeti.reindex (localCheckBlock (specialQ p q_vec i)).checkedBy e_i := by
  classical
  intro S e_i; ext z; rw [TauCeti.mem_puncture, TauCeti.mem_reindex]; constructor
  · rintro ⟨x, hxC, hxz⟩
    refine ⟨fun s ↦ x (i, s), (mem_checkedBy_localCheckBlock_iff _ _).mpr fun a' ↦ ?_, fun j ↦ ?_⟩
    · simpa [Fin.sum_univ_two, mul_comm] using
        ((mem_checkedBy_specialPCM_iff p q_vec u v x).mp hxC).1 i a'
    · obtain ⟨⟨k, s⟩, hj⟩ := j; obtain ⟨_, -, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
      have hk : k = i := (Prod.ext_iff.mp h).1.symm; simpa [e_i, hk] using hxz ⟨(k, s), hj⟩
  · rintro ⟨y, hy, hyz⟩
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega :
      1 < (Finset.univ.erase i).card)
    have hj₁i := (Finset.mem_erase.mp hj₁).1; have hj₂i := (Finset.mem_erase.mp hj₂).1
    let w := -(y (Sum.inr 0) • u i + y (Sum.inr 1) • v i)
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_sum⟩ := Submodule.mem_sup.mp
      (blockSpan_sup_eq_top_of_ne (hinj.ne hj₁₂) ▸ Submodule.mem_top :
        w ∈ blockSpan (u j₁) (v j₁) ⊔ blockSpan (u j₂) (v j₂))
    rcases mem_blockSpan_iff.mp hw₁ with ⟨γ₁, η₁, rfl⟩
    rcases mem_blockSpan_iff.mp hw₂ with ⟨γ₂, η₂, rfl⟩
    let x₀ : Fin ℓ × (Fin (δ - 1) ⊕ Fin 2) → F := fun q ↦ if q.1 = i then y q.2 else 0
    let x := x₀ + blockVec p q_vec j₁ γ₁ η₁ + blockVec p q_vec j₂ γ₂ η₂
    refine ⟨x, (mem_checkedBy_specialPCM_iff p q_vec u v x).mpr ⟨fun k a' ↦ ?_, ?_⟩, fun j ↦ ?_⟩
    · have hx₀ : x₀ (k, Sum.inl a') =
          -(x₀ (k, Sum.inr 0) * p k a' + x₀ (k, Sum.inr 1) * q_vec k a') := by
        by_cases hki : k = i
        · subst hki; simpa [x₀, Fin.sum_univ_two, mul_comm] using
            (mem_checkedBy_localCheckBlock_iff _ _).mp hy a'
        · simp [x₀, hki]
      have h1 := blockVec_local_check p q_vec j₁ γ₁ η₁ k a'
      have h2 := blockVec_local_check p q_vec j₂ γ₂ η₂ k a'
      simp only [x, Pi.add_apply]; linear_combination hx₀ + h1 + h2
    · have hsum_x : (∑ k, (x (k, Sum.inr 0) • u k + x (k, Sum.inr 1) • v k)) =
          (∑ k, (x₀ (k, Sum.inr 0) • u k + x₀ (k, Sum.inr 1) • v k)) +
          (∑ k, (blockVec p q_vec j₁ γ₁ η₁ (k, Sum.inr 0) • u k +
            blockVec p q_vec j₁ γ₁ η₁ (k, Sum.inr 1) • v k)) +
          (∑ k, (blockVec p q_vec j₂ γ₂ η₂ (k, Sum.inr 0) • u k +
            blockVec p q_vec j₂ γ₂ η₂ (k, Sum.inr 1) • v k)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [x, Pi.add_apply, add_smul]; abel
      have hx₀_sum : (∑ k, (x₀ (k, Sum.inr 0) • u k + x₀ (k, Sum.inr 1) • v k)) = -w := by
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [x₀, hk])
          (fun hi ↦ absurd (Finset.mem_univ _) hi)]; simp [x₀, w]
      rw [hsum_x, hx₀_sum, blockVec_sum, blockVec_sum, add_assoc, hw_sum, neg_add_cancel]
    · obtain ⟨_, -, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp j.2)
      have hj_eq := (Prod.ext_iff.mp h).1.symm
      simpa [x, x₀, blockVec, hj_eq, hj₁i.symm, hj₂i.symm, e_i] using hyz j

private lemma hammingMinDist_ge_of_specialPCM {F : Type*} [Field F] [DecidableEq F] {ℓ δ : ℕ}
    (hδ : 2 ≤ δ) {p q_vec : Fin ℓ → Fin (δ - 1) → F} {u v : Fin ℓ → Fin 3 → F}
    (hli : ∀ i, LinearIndependent F ![u i, v i])
    (hloc : ∀ i, TauCeti.IsMDS (localCheckBlock (specialQ p q_vec i)).checkedBy ∧
      Module.finrank F (localCheckBlock (specialQ p q_vec i)).checkedBy = 2)
    (hne : (specialPCM p q_vec u v).checkedBy ≠ ⊥)
    (havoid : ∀ i j, i ≠ j → ∀ α β : F, (α, β) ≠ 0 →
      (α = 0 ∨ β = 0 ∨ ∃ m : Fin (δ - 1), α * p i m + β * q_vec i m = 0) →
      α • u i + β • v i ∉ blockSpan (u j) (v j)) :
    2 * δ + 2 ≤ ((specialPCM p q_vec u v).checkedBy :
      Set (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2) → F)).hammingMinDist := by
  classical
  refine le_hammingMinDist_linearCode hne fun x hx hx0 ↦ ?_
  by_contra hlt; push Not at hlt
  have hnorm_sum : hammingNorm x =
      ∑ k : Fin ℓ, hammingNorm (fun s : Fin (δ - 1) ⊕ Fin 2 ↦ x (k, s)) := by
    simp only [hammingNorm, Finset.card_filter]; exact Fintype.sum_prod_type _
  let B := Finset.univ.filter fun k : Fin ℓ ↦ ∃ s : Fin (δ - 1) ⊕ Fin 2, x (k, s) ≠ 0
  have hblk_ge : ∀ k ∈ B, δ ≤ hammingNorm (fun s : Fin (δ - 1) ⊕ Fin 2 ↦ x (k, s)) := by
    intro k hk; obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hk).2
    have hy_mem : (fun s' ↦ x (k, s')) ∈ (localCheckBlock (specialQ p q_vec k)).checkedBy :=
      (mem_checkedBy_localCheckBlock_iff _ _).mpr fun a' ↦ by
        have h := ((mem_checkedBy_specialPCM_iff p q_vec u v x).mp hx).1 k a'
        rw [Fin.sum_univ_two, specialQ_apply_zero, specialQ_apply_one,
          mul_comm (p k a'), mul_comm (q_vec k a')]; exact h
    exact (hammingMinDist_localCheckBlock_eq (by omega) (hloc k).1 (hloc k).2).symm.trans_le
      (Set.hammingMinDist_le_hammingNorm (localCheckBlock (specialQ p q_vec k)).checkedBy.zero_mem
        hy_mem fun h0 ↦ hs (congrFun h0 s))
  have hB_mul : B.card * δ ≤ hammingNorm x := by
    simpa [Finset.sum_const, smul_eq_mul, ← hnorm_sum] using
      (Finset.sum_le_sum hblk_ge).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by omega)
  have hB_le2 : B.card ≤ 2 := by
    by_contra h3
    have h3d := (Nat.mul_le_mul_right δ (by omega : 3 ≤ B.card)).trans hB_mul; omega
  have hB_ne : B.Nonempty := by
    obtain ⟨⟨k, s⟩, hks⟩ := Function.ne_iff.mp hx0
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hks⟩⟩
  have hsum_V := ((mem_checkedBy_specialPCM_iff p q_vec u v x).mp hx).2
  have hzero_out : ∀ k ∉ B, ∀ s, x (k, s) = 0 := fun k hk s ↦ by
    by_contra hnz; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hnz⟩)
  have hpair_nz : ∀ i ∈ B, (x (i, Sum.inr 0), x (i, Sum.inr 1)) ≠ 0 := fun i hi h0 ↦ by
    have ha0 : x (i, Sum.inr 0) = 0 := (Prod.ext_iff.mp h0).1
    have hb0 : x (i, Sum.inr 1) = 0 := (Prod.ext_iff.mp h0).2
    obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hi).2
    rcases s with a' | b'
    · exact hs (by simp [((mem_checkedBy_specialPCM_iff p q_vec u v x).mp hx).1 i a', ha0, hb0])
    · fin_cases b' <;> exact hs (by first | exact ha0 | exact hb0)
  rcases Nat.lt_or_eq_of_le hB_le2 with hB1 | hB2
  · obtain ⟨i, hB_eq⟩ := Finset.card_eq_one.mp
      (by have := Finset.Nonempty.card_pos hB_ne; omega : B.card = 1)
    have hV_i : x (i, Sum.inr 0) • u i + x (i, Sum.inr 1) • v i = 0 := by
      rw [← hsum_V, Finset.sum_eq_single i (fun k _ hki ↦ by
        simp [hzero_out k (by rw [hB_eq]; simpa using hki)])
        (fun hi ↦ absurd (Finset.mem_univ _) hi)]
    obtain ⟨h0, h1⟩ := pair_comb_eq_zero (hli i) hV_i
    exact hpair_nz i (hB_eq ▸ Finset.mem_singleton_self i) (Prod.ext h0 h1)
  · obtain ⟨i₀, j₀, hij₀, hBij⟩ := Finset.card_eq_two.mp hB2
    have hsum_ij : hammingNorm (fun s ↦ x (i₀, s)) + hammingNorm (fun s ↦ x (j₀, s)) ≤
        hammingNorm x := by
      rw [hnorm_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨hij₀.symm, Finset.mem_univ j₀⟩)]; omega
    have hpair : ∃ i j : Fin ℓ, i ≠ j ∧ B = {i, j} ∧ hammingNorm (fun s ↦ x (i, s)) ≤ δ := by
      by_cases hi₀ : hammingNorm (fun s ↦ x (i₀, s)) ≤ δ
      · exact ⟨i₀, j₀, hij₀, hBij, hi₀⟩
      · exact ⟨j₀, i₀, hij₀.symm, by rw [hBij, Finset.pair_comm], by omega⟩
    rcases hpair with ⟨i, j, hij, hB_eq, hni_le⟩
    have hV_ij : (x (i, Sum.inr 0) • u i + x (i, Sum.inr 1) • v i) +
        (x (j, Sum.inr 0) • u j + x (j, Sum.inr 1) • v j) = 0 := by
      rw [← hsum_V, Finset.sum_eq_add i j hij (fun k _ ⟨hki, hkj⟩ ↦ by
        simp [hzero_out k (by rw [hB_eq]; simp [hki, hkj])])
        (fun hi ↦ absurd (Finset.mem_univ _) hi) (fun hj ↦ absurd (Finset.mem_univ _) hj)]
    let α := x (i, Sum.inr 0); let β := x (i, Sum.inr 1)
    have hcond : α = 0 ∨ β = 0 ∨ ∃ m : Fin (δ - 1), α * p i m + β * q_vec i m = 0 := by
      by_cases hα : α = 0; · exact Or.inl hα
      by_cases hβ : β = 0; · exact Or.inr (Or.inl hβ)
      right; right
      have hN_le := card_inl_filter_add_two_le_hammingNorm (fun s ↦ x (i, s)) hα hβ
      obtain ⟨m, -, hmN⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by rw [Finset.card_univ, Fintype.card_fin]; omega :
          (Finset.univ.filter fun m : Fin (δ - 1) ↦ x (i, Sum.inl m) ≠ 0).card <
            (Finset.univ : Finset (Fin (δ - 1))).card)
      have hm0 : x (i, Sum.inl m) = 0 := by
        by_contra hnz; exact hmN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      have hx_inl := ((mem_checkedBy_specialPCM_iff p q_vec u v x).mp hx).1 i m
      rw [hm0, eq_comm, neg_eq_zero] at hx_inl; exact ⟨m, hx_inl⟩
    exact havoid i j hij α β (hpair_nz i (by rw [hB_eq]; simp)) hcond (by
      rw [eq_neg_of_add_eq_zero_left hV_ij]
      exact Submodule.neg_mem _ (mem_blockSpan_iff.mpr ⟨_, _, rfl⟩))

/-- **Theorem 2 (, repaired sufficiency)**: for `3 ≤ ℓ`, `2 ≤ δ`, and
`δ + 1 ≤ q`, any `ℓ` distinct `2`-subspaces of `Fin 3 → F` with at most `q - δ` intersection
points per subspace yield a `q`-ary optimal `(ℓ(δ + 1), 2ℓ - 3, 2δ + 2; 2, δ)` LRC with disjoint
MDS repair groups. -/
theorem theorem2_sufficiency {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ℓ δ : ℕ} (hℓ : 3 ≤ ℓ) (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F)
    (V : Fin ℓ → {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2})
    (hinj : Function.Injective V)
    (hinter : ∀ i, subspaceInterCount V i ≤ Fintype.card F - δ) :
    ∃ C : TauCeti.LinearCode F (Fin (ℓ * (δ + 1))),
      C ≠ ⊥ ∧ Module.finrank F C = 2 * ℓ - 3 ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin (ℓ * (δ + 1)) → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound (ℓ * (δ + 1)) (Module.finrank F C) 2 δ := by
  classical
  choose P hP using fun i ↦ exists_noninter_points_of_subspace hδ hq V hinter i
  let u : Fin ℓ → Fin 3 → F := fun i ↦ (P i (Sum.inl 0)).rep
  let v : Fin ℓ → Fin 3 → F := fun i ↦ (P i (Sum.inl 1)).rep
  have hrep_mem : ∀ i t, (P i t).rep ∈ (V i).1 := fun i t ↦ by
    have h1 := (hP i).2.1 t; rwa [← (P i t).mk_rep, Submodule.mk_mem_projectivization_iff] at h1
  have hli : ∀ i, LinearIndependent F ![u i, v i] := fun i ↦
    linearIndependent_rep_pair_of_ne (F := F) (p₁ := P i (Sum.inl 0)) (p₂ := P i (Sum.inl 1))
      (fun h ↦ by simpa using (hP i).1 h)
  have hblk_eq : ∀ i, blockSpan (u i) (v i) = (V i).1 := fun i ↦
    Submodule.eq_of_le_of_finrank_eq
      (blockSpan_def (u i) (v i) ▸ Submodule.span_le.mpr (by
        rintro w (rfl | rfl); exacts [hrep_mem i (Sum.inl 0), hrep_mem i (Sum.inl 1)]))
      ((linearIndependent_pair_iff_finrank.mp (hli i)).trans (V i).2.symm)
  have hdim_blk : ∀ i, Module.finrank F (blockSpan (u i) (v i)) = 2 :=
    fun i ↦ by rw [hblk_eq i, (V i).2]
  have hinj_blk : Function.Injective fun i ↦ (⟨blockSpan (u i) (v i), hdim_blk i⟩ :
      {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2}) := fun i j hij ↦
    hinj (Subtype.ext (by
      have := congrArg Subtype.val hij; dsimp only at this; rwa [hblk_eq i, hblk_eq j] at this))
  choose a b hab_eq using fun i (m : Fin (δ - 1)) ↦
    mem_blockSpan_iff.mp (hblk_eq i ▸ hrep_mem i (Sum.inr m))
  have ha_ne : ∀ i m, a i m ≠ 0 := fun i m ha0 ↦ by
    have hmk : P i (Sum.inr m) = P i (Sum.inl 1) := by
      rw [← (P i (Sum.inr m)).mk_rep, ← (P i (Sum.inl 1)).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨b i m, by simpa [ha0, v] using hab_eq i m⟩
    exact absurd ((hP i).1 hmk) (by simp)
  have hb_ne : ∀ i m, b i m ≠ 0 := fun i m hb0 ↦ by
    have hmk : P i (Sum.inr m) = P i (Sum.inl 0) := by
      rw [← (P i (Sum.inr m)).mk_rep, ← (P i (Sum.inl 0)).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨a i m, by simpa [hb0, u] using hab_eq i m⟩
    exact absurd ((hP i).1 hmk) (by simp)
  let p : Fin ℓ → Fin (δ - 1) → F := fun i m ↦ b i m
  let q_vec : Fin ℓ → Fin (δ - 1) → F := fun i m ↦ -a i m
  have hdet : ∀ i m m', m ≠ m' → p i m * q_vec i m' ≠ p i m' * q_vec i m := fun i m m' hmm' h ↦ by
    have h1 : a i m • u i + b i m • v i ≠ 0 := (hab_eq i m).symm ▸ (P i (Sum.inr m)).rep_ne_zero
    have h2 : a i m' • u i + b i m' • v i ≠ 0 :=
      (hab_eq i m').symm ▸ (P i (Sum.inr m')).rep_ne_zero
    have hdet' : a i m * b i m' = a i m' * b i m := by
      dsimp [p, q_vec] at h; linear_combination h
    exact hmm' (Sum.inr.inj ((hP i).1 (by
      rw [← (P i (Sum.inr m)).mk_rep, ← (P i (Sum.inr m')).mk_rep]
      simpa only [hab_eq] using (mk_linear_comb_eq_iff (hli i) h1 h2).mpr hdet')))
  have hloc_mds : ∀ i, TauCeti.IsMDS (localCheckBlock (specialQ p q_vec i)).checkedBy ∧
      Module.finrank F (localCheckBlock (specialQ p q_vec i)).checkedBy = 2 := fun i ↦ by
    rw [congrFun (specialQ_def p q_vec) i]
    exact isMDS_localCheckBlock_of_pair hδ (hb_ne i) (fun m ↦ neg_ne_zero.mpr (ha_ne i m)) (hdet i)
  let C₀ := (specialPCM p q_vec u v).checkedBy
  have hC₀_li :=
    linearIndependent_row_specialPCM_of_sup_top (by omega) p q_vec u v hdim_blk hinj_blk
  have hcard : Fintype.card (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2)) = ℓ * (δ + 1) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [show δ - 1 + 2 = δ + 1 by omega]
  have hmul : ℓ * (δ + 1) = ℓ * (δ - 1) + 2 * ℓ := by
    rw [show δ + 1 = δ - 1 + 2 by omega, mul_add, mul_comm ℓ 2]
  have hC₀_dim : Module.finrank F C₀ = 2 * ℓ - 3 := by
    rw [Matrix.finrank_checkedBy, hC₀_li.rank_matrix, hcard, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
  have hC₀_ne : C₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hC₀_dim; omega
  have hC₀_disj : HasDisjointMdsRepairGroups C₀ 2 δ := by
    rw [hasDisjointMdsRepairGroups_iff]
    refine ⟨ℓ, fun i ↦ Finset.univ.image (fun s ↦ (i, s)), fun i ↦ ?_, fun i j hij ↦ ?_,
      fun x ↦ ⟨x.1, Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _, rfl⟩⟩, fun i ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
        Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    · rw [Finset.disjoint_left]; rintro ⟨k, s⟩ hki hkj
      obtain ⟨_, -, heq1⟩ := Finset.mem_image.mp hki
      obtain ⟨_, -, heq2⟩ := Finset.mem_image.mp hkj
      exact hij ((Prod.ext_iff.mp heq1).1.trans (Prod.ext_iff.mp heq2).1.symm)
    · rw [puncture_specialPCM_eq_localCheckBlock hℓ p q_vec u v hdim_blk hinj_blk i,
        TauCeti.isMDS_reindex_iff]
      refine ⟨(hloc_mds i).1, ?_⟩
      rw [(TauCeti.isPermutationEquivalent_reindex _ _).isMonomialEquivalent.finrank_eq]
      exact (hloc_mds i).2
  have hC₀_bound : TauCeti.localityBound (ℓ * (δ + 1)) (Module.finrank F C₀) 2 δ = 2 * δ + 2 := by
    rw [TauCeti.localityBound_eq_nat_div _ _ (by omega), hC₀_dim]
    have hdiv : (2 * ℓ - 3 + 2 - 1) / 2 = ℓ - 1 := by
      rw [show 2 * ℓ - 3 + 2 - 1 = 2 * (ℓ - 1) by omega, Nat.mul_div_right _ (by omega)]
    have hmul_id : (ℓ - 1 - 1) * (δ - 1) + 2 * (δ - 1) = ℓ * (δ - 1) := by
      rw [← add_mul, show ℓ - 1 - 1 + 2 = ℓ by omega]
    rw [hdiv]; omega
  have hC₀_d_le : (C₀ : Set (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2) → F)).hammingMinDist ≤ 2 * δ + 2 := by
    have h := (TauCeti.hammingMinDist_le_localityBound_of_hasInfoLocality hC₀_ne (by omega)
      (by omega) ((hC₀_disj.hasAllSymbolLocality (by omega)).hasInfoLocality)).2
    rwa [hcard, hC₀_bound] at h
  have havoid : ∀ i j, i ≠ j → ∀ α β : F, (α, β) ≠ 0 →
      (α = 0 ∨ β = 0 ∨ ∃ m : Fin (δ - 1), α * p i m + β * q_vec i m = 0) →
      α • u i + β • v i ∉ blockSpan (u j) (v j) := by
    intro i j hij α β hab hcond hmem
    have hcf_zero := pair_comb_ne_zero (hli i) hab
    have hmk : ∃ t, Projectivization.mk F (α • u i + β • v i) hcf_zero = P i t := by
      rcases hcond with rfl | rfl | ⟨m, hm⟩
      · refine ⟨Sum.inl 1, ?_⟩
        rw [← (P i (Sum.inl 1)).mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨β, by simp [v]⟩
      · refine ⟨Sum.inl 0, ?_⟩
        rw [← (P i (Sum.inl 0)).mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨α, by simp [u]⟩
      · have h1 : a i m • u i + b i m • v i ≠ 0 :=
          (hab_eq i m).symm ▸ (P i (Sum.inr m)).rep_ne_zero
        have hdet' : α * b i m = a i m * β := by dsimp [p, q_vec] at hm; linear_combination hm
        refine ⟨Sum.inr m, ?_⟩; rw [← (P i (Sum.inr m)).mk_rep]
        simpa only [hab_eq] using (mk_linear_comb_eq_iff (hli i) hcf_zero h1).mpr hdet'
    obtain ⟨t, ht⟩ := hmk
    exact (hP i).2.2 t j hij.symm
      (by rw [← ht, Submodule.mk_mem_projectivization_iff, ← hblk_eq j]; exact hmem)
  have hC₀_d : (C₀ : Set (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2) → F)).hammingMinDist = 2 * δ + 2 :=
    le_antisymm hC₀_d_le (hammingMinDist_ge_of_specialPCM hδ hli hloc_mds hC₀_ne havoid)
  let e : Fin (ℓ * (δ + 1)) ≃ (Fin ℓ × (Fin (δ - 1) ⊕ Fin 2)) :=
    Fintype.equivOfCardEq (by simpa using hcard.symm)
  let C : TauCeti.LinearCode F (Fin (ℓ * (δ + 1))) := TauCeti.reindex C₀ e
  refine ⟨C, fun hbot ↦ by
      have hdim := TauCeti.finrank_reindex C₀ e
      rw [show TauCeti.reindex C₀ e = C from rfl, hbot, finrank_bot] at hdim; omega,
    TauCeti.finrank_reindex C₀ e ▸ hC₀_dim, (hasDisjointMdsRepairGroups_reindex_iff e).mpr hC₀_disj,
    (TauCeti.hammingMinDist_reindex C₀ e).trans hC₀_d,
    by dsimp only [C]; rw [TauCeti.finrank_reindex]; exact hC₀_bound.symm⟩

/-- **Theorem 2 (, repaired characterization)**: for `2 ≤ δ`, `δ + 1 ≤ q`,
`(δ + 1) ∣ n`, and `3 * (δ + 1) ≤ n`, there exists a `q`-ary optimal `(n, k, 2δ + 2; 2, δ)`
LRC with disjoint MDS repair groups if and only if there exist `ℓ = n / (δ + 1)` distinct
`2`-subspaces of `Fin 3 → F`, each having at most `q - δ` intersection points with the others.
-/
theorem theorem2_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n δ : ℕ}
    (hδ : 2 ≤ δ) (hq : δ + 1 ≤ Fintype.card F) (hdvd : (δ + 1) ∣ n)
    (hn : 3 * (δ + 1) ≤ n) :
    (∃ C : TauCeti.LinearCode F (Fin n),
      C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin n → F)).hammingMinDist = 2 * δ + 2 ∧
      2 * δ + 2 = TauCeti.localityBound n (Module.finrank F C) 2 δ) ↔
    ∃ V : Fin (n / (δ + 1)) →
        {V : Submodule F (Fin 3 → F) // Module.finrank F V = 2},
      Function.Injective V ∧ ∀ i, subspaceInterCount V i ≤ Fintype.card F - δ := by
  constructor
  · rintro ⟨C, hC, hdisj, hd, hopt⟩
    have hnec := theorem2_necessity hδ hC hdisj hd (by simpa [Fintype.card_fin] using hopt)
    rwa [Fintype.card_fin] at hnec
  · rintro ⟨V, hinj, hinter⟩
    have hn_eq : (n / (δ + 1)) * (δ + 1) = n := Nat.div_mul_cancel hdvd
    have hℓ : 3 ≤ n / (δ + 1) := by
      rw [← hn_eq] at hn; exact Nat.le_of_mul_le_mul_right hn (by omega)
    obtain ⟨C₀, hne, -, hdisj, hd, hopt⟩ := theorem2_sufficiency hℓ hδ hq V hinj hinter
    let e : Fin n ≃ Fin ((n / (δ + 1)) * (δ + 1)) := finCongr hn_eq.symm
    let C := TauCeti.reindex C₀ e
    refine ⟨C, ?_, (hasDisjointMdsRepairGroups_reindex_iff e).mpr hdisj,
      by simpa [C] using (TauCeti.hammingMinDist_reindex C₀ e).trans hd,
      by simpa [C, TauCeti.finrank_reindex, hn_eq] using hopt⟩
    intro hbot; have hdim := TauCeti.finrank_reindex C₀ e
    rw [show TauCeti.reindex C₀ e = C from rfl, hbot, finrank_bot] at hdim
    have := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact (Nat.ne_of_gt Module.finrank_pos) hdim.symm

end Theorem2
end Papers.arxiv_2202_03301

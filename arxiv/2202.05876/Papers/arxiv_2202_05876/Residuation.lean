module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Greferath, Cornelia Roessing, "Group
   testing via residuation and partial geometries", arXiv:2202.05876 (v1),
   https://arxiv.org/abs/2202.05876. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.InvolutiveQuantale
public import Mathlib.Order.Closure
public import Papers.arxiv_2202_05876.BooleanAlgebra

/-!
# Residuation Theory and Matrix Conditions `d--Rev` and `d--Dis`

Formalizes Sections 2.2 ("Two conditions") and 2.3 ("Residuated Mappings") of Greferath–Rössing
(`arXiv:2202.05876v1`):

1. Matrix conditions `IsDRev` (`d--Rev`), `IsDDis` (`d--Dis`), and `IsDSeparable`
   (`d`-separability), linear independence of any `≤ d + 1` distinct rows under `IsDDis`,
   equivalence `IsDRev H d ↔ IsDDis H d`, and `Matrix.reindex` invariance.
2. Residuated pairs (`GaloisConnection`), `IsResiduated`, `IsResidual`, Facts 1–6 (uniqueness,
   monotone/bound characterization, closure/kernel operators and fixed-point images, order
   isomorphism between closed and kernel elements, `sSup`/`sInf` preservation, and canonical
   representing matrices `repMatrix`).
3. Explicit residual formula `g y = (yᶜ ᵥ* Hᵀ)ᶜ` (`galoisConnection_vecMul_compl_transpose`)
   and the 4-way TFAE characterization (`IsDRev`, `g (f x) = x` on `B_δ(0, d)`,
   `B_δ(0, d) ⊆ Set.range g`, and `B_δ(1, d) ⊆ colSpace H`).

## Main declarations

- `Papers.arxiv_2202_05876.IsDRev`, `Papers.arxiv_2202_05876.IsDDis`,
  `Papers.arxiv_2202_05876.IsDSeparable`: group-testing matrix conditions.
- `Papers.arxiv_2202_05876.isDRev_iff_isDDis`: equivalence of `d--Rev` and `d--Dis`.
- `Papers.arxiv_2202_05876.IsResiduated`, `Papers.arxiv_2202_05876.IsResidual`,
  `Papers.arxiv_2202_05876.residualFun`, `Papers.arxiv_2202_05876.repMatrix`: residuation
  predicates, canonical residual map, and canonical representing matrix.
- `Papers.arxiv_2202_05876.galoisConnection_vecMul_compl_transpose`: explicit residual map
  `y ↦ (yᶜ ᵥ* Hᵀ)ᶜ`.
- `Papers.arxiv_2202_05876.dRev_tfae_of_galoisConnection`: 4-way equivalence for `d--Rev`.

## Source correspondence

- `gref-roessing.tex` (`arXiv:2202.05876v1`):
  - Section 2.2, Definition `\label{sepanddis}`: `IsDRev`, `IsDDis`, `IsDSeparable`,
    `IsDDis.isBoolLinearIndep_fin`.
  - Section 2.2, Theorems 2.2 & 2.3: `IsDDis.isDRev`, `IsDRev.isDDis`, `isDRev_iff_isDDis`.
  - Section 2.3, Definition `\label{residuated}` and Facts 1–6: `IsResiduated`, `IsResidual`,
    `existsUnique_residual`, `existsUnique_residuated`,
    `galoisConnection_iff_monotone_and_bounds`, `galoisConnection_closed_eq_range`,
    `galoisConnection_kernel_eq_range`, `closedOrderIsoKernel`, `isResiduated_iff_map_sSup`,
    `isResidual_iff_map_sInf`, `repMatrix`, `vecMul_repMatrix_eq`.
  - Section 2.3, Theorem `\label{represidual}`: `galoisConnection_vecMul_compl_transpose`,
    `residual_vecMul_eq`.
  - Section 2.3, 4-way TFAE theorem (lines 231–239): `colSpace`,
    `vecMul_dRev_tfae`, `dRev_tfae_of_galoisConnection`, `dRev_tfae_of_isResiduated`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_05876

/-! ### Matrix Conditions `d--Rev`, `d--Dis`, and `d`-Separability -/

section MatrixConditions

variable {m k m' k' : Type*}

/-- Property **d--Rev** for a Boolean matrix `H`: whenever `x ∈ B_δ(0, d)` and `x ᵥ* H = y ᵥ* H`,
we have `x = y`. -/
def IsDRev [Fintype m] (H : Matrix m k BoolSemifield) (d : ℕ) : Prop :=
  ∀ x ∈ hammingBall (0 : m → BoolSemifield) d,
    ∀ y : m → BoolSemifield, x ᵥ* H = y ᵥ* H → x = y

/-- Definitional unfolding of `IsDRev`. -/
theorem isDRev_def [Fintype m] (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDRev H d ↔ ∀ x ∈ hammingBall (0 : m → BoolSemifield) d,
      ∀ y : m → BoolSemifield, x ᵥ* H = y ᵥ* H → x = y := Iff.rfl

/-- Property **d--Dis** (`d`-disjunctness) for a Boolean matrix `H`: no row index `i ∉ T` has
row `H.row i` bounded above by the Boolean sum of at most `d` other rows `∑ j ∈ T, H.row j`. -/
def IsDDis (H : Matrix m k BoolSemifield) (d : ℕ) : Prop :=
  ∀ T : Finset m, T.card ≤ d → ∀ i : m, i ∉ T → ¬ H.row i ≤ ∑ j ∈ T, H.row j

/-- Definitional unfolding of `IsDDis`. -/
theorem isDDis_def (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDDis H d ↔ ∀ T : Finset m, T.card ≤ d → ∀ i : m, i ∉ T → ¬ H.row i ≤ ∑ j ∈ T, H.row j :=
  Iff.rfl

/-- Property **`d`-separability** for a Boolean matrix `H`: `x ↦ x ᵥ* H` is injective on
`B_δ(0, d)`. -/
def IsDSeparable [Fintype m] (H : Matrix m k BoolSemifield) (d : ℕ) : Prop :=
  Set.InjOn (fun x : m → BoolSemifield ↦ x ᵥ* H)
    (hammingBall (0 : m → BoolSemifield) d)

/-- Definitional unfolding of `IsDSeparable`. -/
theorem isDSeparable_def [Fintype m] (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDSeparable H d ↔ Set.InjOn (fun x : m → BoolSemifield ↦ x ᵥ* H)
      (hammingBall (0 : m → BoolSemifield) d) := Iff.rfl

/-- `IsDRev` is strictly stronger than `d`-separability. -/
theorem IsDRev.isDSeparable [Fintype m] {H : Matrix m k BoolSemifield} {d : ℕ}
    (h : IsDRev H d) : IsDSeparable H d :=
  fun x hx y _ hxy ↦ h x hx y hxy

/-- Monotonicity of `IsDRev` in `d`: `d₁ ≤ d₂` and `IsDRev H d₂` imply `IsDRev H d₁`. -/
theorem IsDRev.mono [Fintype m] {H : Matrix m k BoolSemifield} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : IsDRev H d₂) : IsDRev H d₁ :=
  fun x hx y hxy ↦ h x (hammingBall_mono hd hx) y hxy

/-- Monotonicity of `IsDDis` in `d`: `d₁ ≤ d₂` and `IsDDis H d₂` imply `IsDDis H d₁`. -/
theorem IsDDis.mono {H : Matrix m k BoolSemifield} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : IsDDis H d₂) : IsDDis H d₁ :=
  fun T hT i hi ↦ h T (hT.trans hd) i hi

/-- Monotonicity of `IsDSeparable` in `d`. -/
theorem IsDSeparable.mono [Fintype m] {H : Matrix m k BoolSemifield} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : IsDSeparable H d₂) : IsDSeparable H d₁ :=
  Set.InjOn.mono (hammingBall_mono hd) h

/-- Under `IsDDis H d`, every row of `H` is nonzero. -/
theorem IsDDis.ne_zero {H : Matrix m k BoolSemifield} {d : ℕ} (h : IsDDis H d) (i : m) :
    H.row i ≠ 0 := by
  intro h0
  apply h ∅ (by simp) i (Finset.notMem_empty i)
  rw [h0, Finset.sum_empty]

/-- Under `IsDDis H d` with `1 ≤ d`, distinct indices yield distinct rows of `H`. -/
theorem IsDDis.injective_rows {H : Matrix m k BoolSemifield} {d : ℕ} (hd : 1 ≤ d)
    (h : IsDDis H d) : Function.Injective H.row := by
  intro i j hij
  by_contra hne
  apply h {j} (by simpa using hd) i (Finset.notMem_singleton.mpr hne)
  rw [Finset.sum_singleton, hij]

/-- Vector-set formulation of `IsDDis` coincides with index-based `IsDDis` when the rows of `H`
are pairwise distinct (`Function.Injective H.row`). -/
theorem isDDis_iff_rowSet_of_injective {H : Matrix m k BoolSemifield}
    (hinj : Function.Injective H.row) (d : ℕ) :
    IsDDis H d ↔ ∀ S : Finset (k → BoolSemifield), S.card ≤ d →
      (∀ y ∈ S, ∃ j : m, H.row j = y) → ∀ i : m, H.row i ∉ S → ¬ H.row i ≤ ∑ y ∈ S, y := by
  classical
  constructor
  · intro hdis S hS hrows i hiS
    choose idx hidx using fun (y : k → BoolSemifield) (hy : y ∈ S) ↦ hrows y hy
    let f : {y : k → BoolSemifield // y ∈ S} → m := fun y ↦ idx y.1 y.2
    let T : Finset m := S.attach.image f
    have hTcard : T.card ≤ d := by
      refine (Finset.card_image_le (f := f)).trans ?_
      simpa using hS
    have hiT : i ∉ T := by
      intro hi
      dsimp only [T] at hi
      rw [Finset.mem_image] at hi
      rcases hi with ⟨⟨y, hy⟩, _, hyeq⟩
      have : H.row i = y := by
        calc H.row i = H.row (f ⟨y, hy⟩) := by rw [hyeq]
          _ = y := hidx y hy
      exact hiS (this ▸ hy)
    have hsum : ∑ j ∈ T, H.row j = ∑ y ∈ S, y := by
      rw [← Finset.sum_attach S (fun y ↦ y)]
      dsimp only [T]
      rw [Finset.sum_image']
      intro ⟨y, hy⟩ _
      have hunq : ∀ z ∈ S.attach, f z = f ⟨y, hy⟩ → z = ⟨y, hy⟩ := by
        rintro ⟨z, hz⟩ _ hzeq
        apply Subtype.ext
        exact (hidx z hz).symm.trans (by
          calc H.row (f ⟨z, hz⟩) = H.row (f ⟨y, hy⟩) := by rw [hzeq]
            _ = y := hidx y hy)
      rw [Finset.sum_filter, Finset.sum_eq_single ⟨y, hy⟩]
      · simp [f, hidx y hy]
      · intro z hz hne
        rw [ite_eq_right]
        intro hzeq
        exact absurd (hunq z hz hzeq) hne
      · intro hnot
        exact absurd (Finset.mem_attach S ⟨y, hy⟩) hnot
    simpa only [hsum] using hdis T hTcard i hiT
  · intro hset T hT i hi
    let S : Finset (k → BoolSemifield) := T.image H.row
    have hScard : S.card ≤ d := Finset.card_image_le.trans hT
    have hrows : ∀ y ∈ S, ∃ j : m, H.row j = y := fun y hy ↦ by
      dsimp only [S] at hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
    have hiS : H.row i ∉ S := fun hi' ↦ by
      dsimp only [S] at hi'
      rcases Finset.mem_image.mp hi' with ⟨j, hjT, hj⟩
      exact hi ((hinj hj) ▸ hjT)
    have hsum : ∑ y ∈ S, y = ∑ j ∈ T, H.row j :=
      Finset.sum_image fun a _ b _ hab ↦ hinj hab
    simpa only [hsum] using hset S hScard hrows i hiS

/-- Under `IsDDis H d`, any family of at most `d + 1` distinct rows of `H` is linearly
independent over `BoolSemifield`. -/
theorem IsDDis.isBoolLinearIndep_fin {H : Matrix m k BoolSemifield} {d l : ℕ}
    (h : IsDDis H d) (hl : l ≤ d + 1) {r : Fin l → m} (hr : Function.Injective r) :
    IsBoolLinearIndep (fun a : Fin l ↦ H.row (r a)) := by
  classical
  rw [isBoolLinearIndep_iff]
  intro a
  let T : Finset m := (Finset.univ.erase a).image r
  have hTcard : T.card ≤ d := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  have haT : r a ∉ T := by
    intro hmem
    dsimp only [T] at hmem
    rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
    exact (Finset.mem_erase.mp hb).1 (hr hba)
  have hsum : ∑ j ∈ T, H.row j = ∑ b ∈ Finset.univ.erase a, H.row (r b) :=
    Finset.sum_image fun b₁ _ b₂ _ hb ↦ hr hb
  simpa only [hsum] using h T hTcard (r a) haT

private lemma le_of_vecMul_eq_of_isDDis [Fintype m] {H : Matrix m k BoolSemifield} {d : ℕ}
    (hdis : IsDDis H d) {u v : m → BoolSemifield}
    (hu : u ∈ hammingBall (0 : m → BoolSemifield) d)
    (huv : u ᵥ* H = v ᵥ* H) : v ≤ u := by
  classical
  intro i
  by_contra hlt
  have hvi1 : v i = 1 := by
    rcases BoolSemifield.eq_zero_or_eq_one (v i) with hv0 | hv1
    · exact absurd (hv0 ▸ zero_le) hlt
    · exact hv1
  have hui0 : u i = 0 := by
    rcases BoolSemifield.eq_zero_or_eq_one (u i) with hu0 | hu1
    · exact hu0
    · exact absurd (hu1 ▸ boolSemifield_le_one (v i)) hlt
  let T : Finset m := Finset.univ.filter (fun j ↦ u j ≠ 0)
  have hTcard : T.card ≤ d := by
    rw [mem_hammingBall_zero_iff, hammingNorm] at hu
    exact hu
  have hiT : i ∉ T := by
    simp [T, hui0]
  have hnot : ¬ H.row i ≤ ∑ j ∈ T, H.row j := hdis T hTcard i hiT
  apply hnot
  have hsum_eq : (∑ j ∈ T, H.row j) = u ᵥ* H := by
    rw [vecMul_eq_sum_filter u H]
    rfl
  rw [hsum_eq, huv]
  exact row_le_vecMul_of_ne_zero H (by simp [hvi1])

/-- Every `d`-disjunct matrix satisfies `d--Rev`. -/
theorem IsDDis.isDRev [Fintype m] {H : Matrix m k BoolSemifield} {d : ℕ}
    (hdis : IsDDis H d) : IsDRev H d := by
  intro x hx y hxy
  have hyx : y ≤ x := le_of_vecMul_eq_of_isDDis hdis hx hxy
  have hy : y ∈ hammingBall (0 : m → BoolSemifield) d := mem_hammingBall_zero_of_le hx hyx
  have hxy_le : x ≤ y := le_of_vecMul_eq_of_isDDis hdis hy hxy.symm
  exact le_antisymm hxy_le hyx

/-- Every `d--Rev` matrix is `d`-disjunct. -/
theorem IsDRev.isDDis [Fintype m] {H : Matrix m k BoolSemifield} {d : ℕ}
    (hrev : IsDRev H d) : IsDDis H d := by
  classical
  intro T hT i hi hle
  let x : m → BoolSemifield := fun j ↦ if j ∈ T then 1 else 0
  let y : m → BoolSemifield := fun j ↦ if j ∈ insert i T then 1 else 0
  have hx : x ∈ hammingBall (0 : m → BoolSemifield) d := by
    rw [mem_hammingBall_zero_iff, hammingNorm_indicator]
    exact hT
  have hx_filter : Finset.univ.filter (fun j : m ↦ x j ≠ 0) = T := by
    ext j
    by_cases hj : j ∈ T <;> simp [x, hj]
  have hy_filter : Finset.univ.filter (fun j : m ↦ y j ≠ 0) = insert i T := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
    split_ifs with hj <;> simp [hj]
  have hvec : x ᵥ* H = y ᵥ* H := by
    rw [vecMul_eq_sum_filter, vecMul_eq_sum_filter, hx_filter, hy_filter]
    change ∑ j ∈ T, H.row j = ∑ j ∈ insert i T, H.row j
    rw [Finset.sum_insert hi]
    exact (pi_le_iff_add_eq (H.row i) (∑ j ∈ T, H.row j)).mp hle
  have hxy : x = y := hrev x hx y hvec
  have hxi := congrFun hxy i
  simp [x, y, hi] at hxi

/-- Equivalence of `d--Rev` (`IsDRev`) and `d`-disjunctness (`IsDDis`). -/
theorem isDRev_iff_isDDis [Fintype m] (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDRev H d ↔ IsDDis H d :=
  ⟨IsDRev.isDDis, IsDDis.isDRev⟩

/-- `IsDDis` is invariant under row and column reindexing `Matrix.reindex e₁ e₂`. -/
theorem isDDis_reindex_iff (e₁ : m ≃ m') (e₂ : k ≃ k')
    (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDDis (Matrix.reindex e₁ e₂ H) d ↔ IsDDis H d := by
  classical
  constructor
  · intro h T hT i hi hle
    apply h (T.map e₁.toEmbedding) (by simpa using hT) (e₁ i) (by simpa using hi)
    intro j'
    have hr : (Matrix.reindex e₁ e₂ H).row (e₁ i) j' = H.row i (e₂.symm j') := by
      simp [Matrix.row]
    have hs : (∑ j ∈ T.map e₁.toEmbedding, (Matrix.reindex e₁ e₂ H).row j) j' =
        (∑ j ∈ T, H.row j) (e₂.symm j') := by
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_map]
      simp [Matrix.row]
    rw [hr, hs]
    exact hle (e₂.symm j')
  · intro h T' hT' i' hi' hle
    apply h (T'.map e₁.symm.toEmbedding) (by simpa using hT') (e₁.symm i') (by simpa using hi')
    intro j
    have hr : H.row (e₁.symm i') j = (Matrix.reindex e₁ e₂ H).row i' (e₂ j) := by
      simp [Matrix.row]
    have hs : (∑ x ∈ T'.map e₁.symm.toEmbedding, H.row x) j =
        (∑ x ∈ T', (Matrix.reindex e₁ e₂ H).row x) (e₂ j) := by
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_map]
      simp [Matrix.row]
    rw [hr, hs]
    exact hle (e₂ j)

/-- `IsDDis` is invariant under row and column reindexing via `Matrix.submatrix`. -/
@[simp]
theorem isDDis_submatrix_iff (e₁ : m' ≃ m) (e₂ : k' ≃ k)
    (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDDis (H.submatrix e₁ e₂) d ↔ IsDDis H d := by
  have heq : H.submatrix e₁ e₂ = Matrix.reindex e₁.symm e₂.symm H := by
    simp [Matrix.reindex_apply]
  rw [heq, isDDis_reindex_iff]

/-- `IsDRev` is invariant under row and column reindexing `Matrix.reindex e₁ e₂`. -/
theorem isDRev_reindex_iff [Fintype m] [Fintype m'] (e₁ : m ≃ m') (e₂ : k ≃ k')
    (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDRev (Matrix.reindex e₁ e₂ H) d ↔ IsDRev H d := by
  rw [isDRev_iff_isDDis, isDDis_reindex_iff, ← isDRev_iff_isDDis]

/-- `IsDRev` is invariant under row and column reindexing via `Matrix.submatrix`. -/
@[simp]
theorem isDRev_submatrix_iff [Fintype m] [Fintype m'] (e₁ : m' ≃ m) (e₂ : k' ≃ k)
    (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDRev (H.submatrix e₁ e₂) d ↔ IsDRev H d := by
  have heq : H.submatrix e₁ e₂ = Matrix.reindex e₁.symm e₂.symm H := by
    simp [Matrix.reindex_apply]
  rw [heq, isDRev_reindex_iff]

/-- `IsDSeparable` is invariant under row and column reindexing `Matrix.reindex e₁ e₂`. -/
theorem isDSeparable_reindex_iff [Fintype m] [Fintype m'] (e₁ : m ≃ m') (e₂ : k ≃ k')
    (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDSeparable (Matrix.reindex e₁ e₂ H) d ↔ IsDSeparable H d := by
  have hnorm : ∀ x : m → BoolSemifield, hammingNorm (x ∘ e₁.symm) = hammingNorm x := fun x ↦ by
    classical
    simp only [hammingNorm]
    refine Finset.card_bij (fun i _ ↦ e₁.symm i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ e₁.symm.injective h) (fun j hj ↦ ⟨e₁ j, by simp_all, by simp⟩)
    simp_all
  have hvec : ∀ (x : m → BoolSemifield) (j' : k'),
      ((x ∘ e₁.symm) ᵥ* Matrix.reindex e₁ e₂ H) j' = (x ᵥ* H) (e₂.symm j') := fun x j' ↦ by
    simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e₁.symm (fun r ↦ x r * H r (e₂.symm j')))
  constructor
  · intro h x hx y hy hxy
    have hx' : x ∘ e₁.symm ∈ hammingBall (0 : m' → BoolSemifield) d := by
      rw [mem_hammingBall_zero_iff, hnorm]
      exact mem_hammingBall_zero_iff.mp hx
    have hy' : y ∘ e₁.symm ∈ hammingBall (0 : m' → BoolSemifield) d := by
      rw [mem_hammingBall_zero_iff, hnorm]
      exact mem_hammingBall_zero_iff.mp hy
    have hxy' : (x ∘ e₁.symm) ᵥ* Matrix.reindex e₁ e₂ H =
        (y ∘ e₁.symm) ᵥ* Matrix.reindex e₁ e₂ H := by
      funext j'
      rw [hvec, hvec]
      exact congrFun hxy (e₂.symm j')
    have hcomp := h hx' hy' hxy'
    funext i
    simpa using congrFun hcomp (e₁ i)
  · intro h x hx y hy hxy
    have hx' : x ∘ e₁ ∈ hammingBall (0 : m → BoolSemifield) d := by
      rw [mem_hammingBall_zero_iff]
      have h' := hnorm (x ∘ e₁)
      have hcomp : (x ∘ e₁) ∘ e₁.symm = x := funext fun i ↦ by simp
      rw [hcomp] at h'
      rw [← h']
      exact mem_hammingBall_zero_iff.mp hx
    have hy' : y ∘ e₁ ∈ hammingBall (0 : m → BoolSemifield) d := by
      rw [mem_hammingBall_zero_iff]
      have h' := hnorm (y ∘ e₁)
      have hcomp : (y ∘ e₁) ∘ e₁.symm = y := funext fun i ↦ by simp
      rw [hcomp] at h'
      rw [← h']
      exact mem_hammingBall_zero_iff.mp hy
    have hxy' : (x ∘ e₁) ᵥ* H = (y ∘ e₁) ᵥ* H := by
      funext j
      have hvx := hvec (x ∘ e₁) (e₂ j)
      have hvy := hvec (y ∘ e₁) (e₂ j)
      have hcomp_x : (x ∘ e₁) ∘ e₁.symm = x := funext fun i ↦ by simp
      have hcomp_y : (y ∘ e₁) ∘ e₁.symm = y := funext fun i ↦ by simp
      rw [hcomp_x, Equiv.symm_apply_apply] at hvx
      rw [hcomp_y, Equiv.symm_apply_apply] at hvy
      rw [← hvx, ← hvy]
      exact congrFun hxy (e₂ j)
    have hcomp := h hx' hy' hxy'
    funext i'
    simpa using congrFun hcomp (e₁.symm i')

/-- `IsDSeparable` is invariant under row and column reindexing via `Matrix.submatrix`. -/
@[simp]
theorem isDSeparable_submatrix_iff [Fintype m] [Fintype m'] (e₁ : m' ≃ m) (e₂ : k' ≃ k)
    (H : Matrix m k BoolSemifield) (d : ℕ) :
    IsDSeparable (H.submatrix e₁ e₂) d ↔ IsDSeparable H d := by
  have heq : H.submatrix e₁ e₂ = Matrix.reindex e₁.symm e₂.symm H := by
    simp [Matrix.reindex_apply]
  rw [heq, isDSeparable_reindex_iff]

end MatrixConditions

/-! ### Residuated Mappings, Facts 1–6, and Matrix Representation -/

section ResiduationTheory

variable {A B : Type*}

/-- A map `f : A → B` between preorders is *residuated* if it admits an upper adjoint (residual)
`g : B → A` forming a Galois connection `(f, g)`. -/
def IsResiduated [Preorder A] [Preorder B] (f : A → B) : Prop :=
  ∃ g : B → A, GaloisConnection f g

/-- Characterization of `IsResiduated`. -/
@[simp, grind =]
theorem isResiduated_iff [Preorder A] [Preorder B] (f : A → B) :
    IsResiduated f ↔ ∃ g : B → A, GaloisConnection f g := Iff.rfl

/-- A map `g : B → A` between preorders is a *residual* mapping if it admits a lower adjoint
`f : A → B` forming a Galois connection `(f, g)`. -/
def IsResidual [Preorder A] [Preorder B] (g : B → A) : Prop :=
  ∃ f : A → B, GaloisConnection f g

/-- Characterization of `IsResidual`. -/
@[simp, grind =]
theorem isResidual_iff [Preorder A] [Preorder B] (g : B → A) :
    IsResidual g ↔ ∃ f : A → B, GaloisConnection f g := Iff.rfl

/-- Canonical residual (upper adjoint) extracted from `hf : IsResiduated f`. -/
noncomputable def residualFun [Preorder A] [Preorder B] {f : A → B} (hf : IsResiduated f) :
    B → A :=
  Classical.choose hf

/-- Specification of `residualFun`: `(f, residualFun hf)` is a residuated pair. -/
theorem residualFun_spec [Preorder A] [Preorder B] {f : A → B} (hf : IsResiduated f) :
    GaloisConnection f (residualFun hf) :=
  Classical.choose_spec hf

/-- On partial orders, a residuated mapping `f` uniquely determines its residual `g`. -/
theorem existsUnique_residual [PartialOrder A] [Preorder B] {f : A → B} (hf : IsResiduated f) :
    ∃! g : B → A, GaloisConnection f g := by
  refine ⟨residualFun hf, residualFun_spec hf, fun g hg ↦ funext fun y ↦ ?_⟩
  exact hg.u_unique (residualFun_spec hf) fun _ ↦ rfl

/-- Uniqueness equation for `residualFun` when `GaloisConnection f g` holds. -/
theorem residualFun_eq [PartialOrder A] [Preorder B] {f : A → B} {g : B → A}
    (hf : IsResiduated f) (hgc : GaloisConnection f g) :
    residualFun hf = g :=
  ((existsUnique_residual hf).unique (residualFun_spec hf) hgc)

/-- On partial orders, a residual mapping `g` uniquely determines its residuated partner `f`. -/
theorem existsUnique_residuated [Preorder A] [PartialOrder B] {g : B → A} (hg : IsResidual g) :
    ∃! f : A → B, GaloisConnection f g := by
  rcases hg with ⟨f, hgc⟩
  refine ⟨f, hgc, fun f' hf' ↦ funext fun x ↦ ?_⟩
  exact hf'.l_unique hgc fun _ ↦ rfl

/-- `(f, g)` is a residuated pair iff `f` and `g` are monotone with `id ≤ g ∘ f` and `f ∘ g ≤ id`.
-/
theorem galoisConnection_iff_monotone_and_bounds [Preorder A] [Preorder B]
    (f : A → B) (g : B → A) :
    GaloisConnection f g ↔
      Monotone f ∧ Monotone g ∧ (∀ x : A, x ≤ g (f x)) ∧ (∀ y : B, f (g y) ≤ y) :=
  ⟨fun h ↦ ⟨h.monotone_l, h.monotone_u, h.le_u_l, h.l_u_le⟩,
    fun ⟨hf, hg, hgf, hfg⟩ ↦ GaloisConnection.monotone_intro hg hf hgf hfg⟩

/-- On a partial order, `g ∘ f` is a bundled `ClosureOperator A` for a residuated pair `(f, g)`.
-/
def galoisClosureOperator [PartialOrder A] [Preorder B] {f : A → B} {g : B → A}
    (gc : GaloisConnection f g) : ClosureOperator A :=
  gc.closureOperator

/-- Evaluation of `galoisClosureOperator gc` at `x` is `g (f x)`. -/
@[simp, grind =]
theorem galoisClosureOperator_apply [PartialOrder A] [Preorder B] {f : A → B} {g : B → A}
    (gc : GaloisConnection f g) (x : A) :
    galoisClosureOperator gc x = g (f x) := rfl

/-- The closed elements `{x | g (f x) = x}` coincide with `Set.range g` on partial orders. -/
theorem galoisConnection_closed_eq_range [PartialOrder A] [Preorder B] {f : A → B} {g : B → A}
    (gc : GaloisConnection f g) :
    {x : A | g (f x) = x} = Set.range g := by
  ext x
  exact ⟨fun hx ↦ ⟨f x, hx⟩, fun ⟨y, hy⟩ ↦ hy ▸ gc.u_l_u_eq_u y⟩

/-- The kernel elements `{y | f (g y) = y}` coincide with `Set.range f` on partial orders. -/
theorem galoisConnection_kernel_eq_range [Preorder A] [PartialOrder B] {f : A → B} {g : B → A}
    (gc : GaloisConnection f g) :
    {y : B | f (g y) = y} = Set.range f := by
  ext y
  exact ⟨fun hy ↦ ⟨g y, hy⟩, fun ⟨x, hx⟩ ↦ hx ▸ gc.l_u_l_eq_l x⟩

/-- `f` and `g` restrict to an order isomorphism between the closed elements
`{x : A // g (f x) = x}` and the kernel elements `{y : B // f (g y) = y}`. -/
def closedOrderIsoKernel [PartialOrder A] [PartialOrder B] {f : A → B} {g : B → A}
    (gc : GaloisConnection f g) :
    {x : A // g (f x) = x} ≃o {y : B // f (g y) = y} where
  toFun x := ⟨f x.1, gc.l_u_l_eq_l x.1⟩
  invFun y := ⟨g y.1, gc.u_l_u_eq_u y.1⟩
  left_inv x := Subtype.ext x.2
  right_inv y := Subtype.ext y.2
  map_rel_iff' {x₁ x₂} := by
    change f x₁.1 ≤ f x₂.1 ↔ x₁.1 ≤ x₂.1
    constructor
    · intro h
      have h' := gc.monotone_u h
      rwa [x₁.2, x₂.2] at h'
    · exact fun h ↦ gc.monotone_l h

@[simp, grind =]
theorem closedOrderIsoKernel_apply [PartialOrder A] [PartialOrder B] {f : A → B} {g : B → A}
    (gc : GaloisConnection f g) (x : {x : A // g (f x) = x}) :
    (closedOrderIsoKernel gc x).1 = f x.1 := rfl

@[simp, grind =]
theorem closedOrderIsoKernel_symm_apply [PartialOrder A] [PartialOrder B] {f : A → B}
    {g : B → A} (gc : GaloisConnection f g) (y : {y : B // f (g y) = y}) :
    ((closedOrderIsoKernel gc).symm y).1 = g y.1 := rfl

/-- Between complete lattices, `f` is residuated iff it preserves all suprema (`sSup`). -/
theorem isResiduated_iff_map_sSup [CompleteLattice A] [CompleteLattice B] (f : A → B) :
    IsResiduated f ↔ ∀ S : Set A, f (sSup S) = sSup (f '' S) :=
  (map_sSup_iff_exists_galoisConnection (f := f)).symm

/-- Between complete lattices, `g` is residual iff it preserves all infima (`sInf`). -/
theorem isResidual_iff_map_sInf [CompleteLattice A] [CompleteLattice B] (g : B → A) :
    IsResidual g ↔ ∀ T : Set B, g (sInf T) = sInf (g '' T) := by
  constructor
  · rintro ⟨f, hgc⟩ T
    exact hgc.u_sInf_eq_sInf_image
  · intro hg
    let g' : Bᵒᵈ → Aᵒᵈ := OrderDual.toDual ∘ g ∘ OrderDual.ofDual
    have hg' : ∀ T : Set Bᵒᵈ, g' (sSup T) = sSup (g' '' T) := fun T ↦ by
      apply OrderDual.ofDual.injective
      dsimp only [g', Function.comp_apply]
      rw [OrderDual.ofDual_toDual, _root_.ofDual_sSup, _root_.ofDual_sSup]
      have hpre : (OrderDual.toDual ⁻¹'
          ((OrderDual.toDual ∘ g ∘ OrderDual.ofDual) '' T)) =
          g '' (OrderDual.toDual ⁻¹' T) := by
        ext x
        simp
      rw [hpre]
      exact hg (OrderDual.toDual ⁻¹' T)
    obtain ⟨f', hf'⟩ := (map_sSup_iff_exists_galoisConnection (f := g')).mp hg'
    refine ⟨OrderDual.ofDual ∘ f' ∘ OrderDual.toDual, fun a b ↦ ?_⟩
    exact (hf' (OrderDual.toDual b) (OrderDual.toDual a)).symm

end ResiduationTheory

section BooleanMatrixResiduation

variable {m k : Type*}

/-- Canonical representing matrix of `f : (m → BoolSemifield) → (k → BoolSemifield)`: entry
`(i, j)` is `(f (Pi.single i 1)) j`. -/
def repMatrix [DecidableEq m] (f : (m → BoolSemifield) → (k → BoolSemifield)) :
    Matrix m k BoolSemifield :=
  Matrix.of fun i j ↦ f (Pi.single i (1 : BoolSemifield)) j

/-- Evaluation of `repMatrix f` at `(i, j)`. -/
@[simp, grind =]
theorem repMatrix_apply [DecidableEq m] (f : (m → BoolSemifield) → (k → BoolSemifield))
    (i : m) (j : k) : repMatrix f i j = f (Pi.single i (1 : BoolSemifield)) j := rfl

private theorem res_map_zero {A B : Type*} [CompleteLattice A] [CompleteLattice B]
    {f : A → B} (hf : IsResiduated f) : f ⊥ = ⊥ := by
  have h := (isResiduated_iff_map_sSup f).mp hf ∅
  simpa using h

private theorem res_map_sup {A B : Type*} [CompleteLattice A] [CompleteLattice B]
    {f : A → B} (hf : IsResiduated f) (a b : A) : f (a ⊔ b) = f a ⊔ f b := by
  have h := (isResiduated_iff_map_sSup f).mp hf {a, b}
  simpa [sSup_pair, Set.image_pair] using h

private theorem res_map_add {f : (m → BoolSemifield) → (k → BoolSemifield)}
    (hf : IsResiduated f) (x y : m → BoolSemifield) : f (x + y) = f x + f y := by
  rw [pi_add_eq_sup, pi_add_eq_sup, res_map_sup hf]

private theorem res_map_sum {κ : Type*} {f : (m → BoolSemifield) → (k → BoolSemifield)}
    (hf : IsResiduated f) (s : Finset κ) (c : κ → m → BoolSemifield) :
    f (∑ i ∈ s, c i) = ∑ i ∈ s, f (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [pi_bot_eq_zero] using res_map_zero hf
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, res_map_add hf, ih, Finset.sum_insert ha]

private theorem res_map_smul {f : (m → BoolSemifield) → (k → BoolSemifield)}
    (hf : IsResiduated f) (a : BoolSemifield) (x : m → BoolSemifield) :
    f (a • x) = a • f x := by
  rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl
  · simpa [zero_smul, pi_bot_eq_zero] using res_map_zero hf
  · simp

/-- Matrix representation: every residuated map `(m → BoolSemifield) → (k → BoolSemifield)` over
`[Fintype m] [DecidableEq m]` satisfies `x ᵥ* repMatrix f = f x`. -/
theorem vecMul_repMatrix_eq [Fintype m] [DecidableEq m]
    {f : (m → BoolSemifield) → (k → BoolSemifield)} (hf : IsResiduated f)
    (x : m → BoolSemifield) :
    x ᵥ* repMatrix f = f x := by
  nth_rw 2 [pi_eq_sum_single x]
  rw [res_map_sum hf, Matrix.vecMul_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [res_map_smul hf]
  rfl

/-- Uniqueness of the representing matrix: if `∀ x, x ᵥ* H = f x`, then `H = repMatrix f`. -/
theorem repMatrix_unique [Fintype m] [DecidableEq m]
    {f : (m → BoolSemifield) → (k → BoolSemifield)} {H : Matrix m k BoolSemifield}
    (hrep : ∀ x, x ᵥ* H = f x) : H = repMatrix f := by
  refine Matrix.ext fun i j ↦ ?_
  have hi := congrFun (hrep (Pi.single i (1 : BoolSemifield))) j
  simpa [repMatrix_apply] using hi

private lemma boolSemifield_mul_le_iff_le_compl_add (a b c : BoolSemifield) :
    a * b ≤ c ↔ a ≤ bᶜ + c := by
  cases a with | mk a => cases b with | mk b => cases c with | mk c =>
  cases a <;> cases b <;> cases c <;> decide

private lemma boolSemifield_le_compl_add_iff (a b c : BoolSemifield) :
    a ≤ bᶜ + c ↔ cᶜ * b ≤ aᶜ := by
  cases a with | mk a => cases b with | mk b => cases c with | mk c =>
  cases a <;> cases b <;> cases c <;> decide

/-- For any matrix `H : Matrix m k BoolSemifield` over `[Fintype m] [Fintype k]`,
`(x ↦ x ᵥ* H, y ↦ (yᶜ ᵥ* Hᵀ)ᶜ)` is a residuated pair (`GaloisConnection`). -/
theorem galoisConnection_vecMul_compl_transpose [Fintype m] [Fintype k]
    (H : Matrix m k BoolSemifield) :
    GaloisConnection (fun x : m → BoolSemifield ↦ x ᵥ* H)
      (fun y : k → BoolSemifield ↦ (yᶜ ᵥ* Hᵀ)ᶜ) := by
  intro x y
  calc x ᵥ* H ≤ y
      ↔ ∀ j : k, (∑ i : m, x i * H i j) ≤ y j := by
        simp [Pi.le_def, Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ ↔ ∀ j : k, ∀ i : m, x i * H i j ≤ y j := by
        refine forall_congr' fun j ↦ ?_
        rw [boolSemifield_sum_eq_sup, Finset.sup_le_iff]
        simp
    _ ↔ ∀ i : m, ∀ j : k, x i ≤ (H i j)ᶜ + y j := by
        rw [forall_comm]
        refine forall₂_congr fun i j ↦ boolSemifield_mul_le_iff_le_compl_add _ _ _
    _ ↔ ∀ i : m, ∀ j : k, yᶜ j * Hᵀ j i ≤ (x i)ᶜ := by
        refine forall₂_congr fun i j ↦ ?_
        rw [Matrix.transpose_apply, Pi.compl_apply]
        exact boolSemifield_le_compl_add_iff (x i) (H i j) (y j)
    _ ↔ ∀ i : m, (∑ j : k, yᶜ j * Hᵀ j i) ≤ (x i)ᶜ := by
        rw [forall_comm]
        simp_rw [boolSemifield_sum_eq_sup, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
        exact forall_comm
    _ ↔ yᶜ ᵥ* Hᵀ ≤ xᶜ := by
        simp [Pi.le_def, Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ ↔ x ≤ (yᶜ ᵥ* Hᵀ)ᶜ := le_compl_iff_le_compl

/-- Every matrix left-multiplication map `x ↦ x ᵥ* H` over `[Fintype m] [Finite k]` is
residuated. -/
theorem isResiduated_vecMul [Fintype m] [Finite k] (H : Matrix m k BoolSemifield) :
    IsResiduated (fun x : m → BoolSemifield ↦ x ᵥ* H) := by
  cases nonempty_fintype k
  exact ⟨_, galoisConnection_vecMul_compl_transpose H⟩

/-- Uniqueness of the residual of `x ↦ x ᵥ* H`: any residual `g` satisfies
`g y = (yᶜ ᵥ* Hᵀ)ᶜ`. -/
theorem residual_vecMul_eq [Fintype m] [Fintype k] {H : Matrix m k BoolSemifield}
    {g : (k → BoolSemifield) → (m → BoolSemifield)}
    (hgc : GaloisConnection (fun x : m → BoolSemifield ↦ x ᵥ* H) g)
    (y : k → BoolSemifield) :
    g y = (yᶜ ᵥ* Hᵀ)ᶜ := by
  have heq : g = fun z ↦ (zᶜ ᵥ* Hᵀ)ᶜ :=
    funext fun z ↦ hgc.u_unique (galoisConnection_vecMul_compl_transpose H) fun _ ↦ rfl
  exact congrFun heq y

/-- Explicit residual formula for an abstract residuated pair `(f, g)`: if `f` is represented by `H`
(`∀ x, f x = x ᵥ* H`), then `g y = (yᶜ ᵥ* Hᵀ)ᶜ`. -/
theorem residual_eq_of_vecMul [Fintype m] [Fintype k]
    {f : (m → BoolSemifield) → (k → BoolSemifield)}
    {g : (k → BoolSemifield) → (m → BoolSemifield)}
    (H : Matrix m k BoolSemifield) (hrep : ∀ x, f x = x ᵥ* H)
    (hgc : GaloisConnection f g) (y : k → BoolSemifield) :
    g y = (yᶜ ᵥ* Hᵀ)ᶜ := by
  have hgc' : GaloisConnection (fun x : m → BoolSemifield ↦ x ᵥ* H) g := fun x z ↦ by
    dsimp only
    rw [← hrep x]
    exact hgc x z
  exact residual_vecMul_eq hgc' y

/-- Column space of `H : Matrix m k BoolSemifield` as `Set.range (H *ᵥ ·)`
(`BoolSemifield`-linear combinations of columns of `H`). -/
def colSpace [Fintype k] (H : Matrix m k BoolSemifield) : Set (m → BoolSemifield) :=
  Set.range (H *ᵥ ·)

/-- Definitional unfolding of `colSpace`. -/
theorem colSpace_def [Fintype k] (H : Matrix m k BoolSemifield) :
    colSpace H = Set.range (H *ᵥ ·) := rfl

/-- Membership characterization for `colSpace`. -/
@[simp, grind =]
theorem mem_colSpace_iff [Fintype k] {H : Matrix m k BoolSemifield} {z : m → BoolSemifield} :
    z ∈ colSpace H ↔ ∃ w : k → BoolSemifield, H *ᵥ w = z := Iff.rfl

/-- Column space `colSpace H` coincides with all finite Boolean sums of columns of `H`. -/
theorem mem_colSpace_iff_exists_finset_sum [Fintype k] (H : Matrix m k BoolSemifield)
    (z : m → BoolSemifield) :
    z ∈ colSpace H ↔ ∃ S : Finset k, ∑ j ∈ S, H.col j = z := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨Finset.univ.filter (fun j ↦ w j ≠ 0), ?_⟩
    funext i
    dsimp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ w j ≠ 0)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ w j ≠ 0), H i j * w j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, not_not] at hj
      rw [hj.2, mul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter, BoolSemifield.ne_zero_iff_eq_one] at hj
    rw [hj.2, mul_one]
    rfl
  · rintro ⟨S, rfl⟩
    refine ⟨fun j ↦ if j ∈ S then 1 else 0, ?_⟩
    funext i
    dsimp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_apply]
    simp only [Matrix.col_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter]

/-- Four-way equivalence for a residuated pair `(f, g)` where `f` is represented by `H`:
`IsDRev H d`, exact decoding `g (f x) = x` on `B_δ(0, d)`, `B_δ(0, d) ⊆ Set.range g`, and
`B_δ(1, d) ⊆ colSpace H` are mutually equivalent. -/
theorem dRev_tfae_of_galoisConnection [Fintype m] [Fintype k]
    {f : (m → BoolSemifield) → (k → BoolSemifield)}
    {g : (k → BoolSemifield) → (m → BoolSemifield)}
    (H : Matrix m k BoolSemifield) (hrep : ∀ x, f x = x ᵥ* H)
    (hgc : GaloisConnection f g) (d : ℕ) :
    List.TFAE
      [ IsDRev H d,
        ∀ x ∈ hammingBall (0 : m → BoolSemifield) d, g (f x) = x,
        hammingBall (0 : m → BoolSemifield) d ⊆ Set.range g,
        hammingBall (1 : m → BoolSemifield) d ⊆ colSpace H ] := by
  have hg_eq : ∀ y, g y = (yᶜ ᵥ* Hᵀ)ᶜ := residual_eq_of_vecMul H hrep hgc
  tfae_have 1 → 2 := by
    intro hrev x hx
    have hfx : x ᵥ* H = (g (f x)) ᵥ* H := by
      rw [← hrep x, ← hrep (g (f x)), hgc.l_u_l_eq_l x]
    exact (hrev x hx (g (f x)) hfx).symm
  tfae_have 2 → 1 := by
    intro hgf x hx y hxy
    have hfeq : f x = f y := by rw [hrep x, hrep y, hxy]
    have hyx : y ≤ x := by
      calc y ≤ g (f y) := hgc.le_u_l y
        _ = g (f x) := by rw [hfeq]
        _ = x := hgf x hx
    have hy : y ∈ hammingBall (0 : m → BoolSemifield) d := mem_hammingBall_zero_of_le hx hyx
    have hxy_le : x ≤ y := by
      rw [← hgf x hx, ← hgf y hy, hfeq]
    exact le_antisymm hxy_le hyx
  tfae_have 2 → 3 := fun h x hx ↦ ⟨f x, h x hx⟩
  tfae_have 3 → 2 := by
    intro hsub x hx
    obtain ⟨y, hy⟩ := hsub hx
    rw [← hy, hgc.u_l_u_eq_u y]
  tfae_have 3 ↔ 4 := by
    constructor
    · intro hsub z hz
      have hzc : zᶜ ∈ hammingBall (0 : m → BoolSemifield) d := by
        rw [mem_hammingBall_zero_iff]
        exact mem_hammingBall_one_iff.mp hz
      obtain ⟨y, hy⟩ := hsub hzc
      refine ⟨yᶜ, ?_⟩
      have hcomp := congrArg Compl.compl hy
      rw [compl_compl, hg_eq y, compl_compl, Matrix.vecMul_transpose] at hcomp
      exact hcomp
    · intro hsub x hx
      have hxc : xᶜ ∈ hammingBall (1 : m → BoolSemifield) d :=
        compl_mem_hammingBall_one_iff.mpr hx
      obtain ⟨w, hw⟩ := hsub hxc
      refine ⟨wᶜ, ?_⟩
      dsimp only at hw
      rw [hg_eq wᶜ, compl_compl, Matrix.vecMul_transpose, hw, compl_compl]
  tfae_finish

/-- Canonical specialization of the 4-way TFAE theorem to `H` and its explicit residual
`y ↦ (yᶜ ᵥ* Hᵀ)ᶜ`. -/
theorem vecMul_dRev_tfae [Fintype m] [Fintype k]
    (H : Matrix m k BoolSemifield) (d : ℕ) :
    List.TFAE
      [ IsDRev H d,
        ∀ x ∈ hammingBall (0 : m → BoolSemifield) d,
          ((x ᵥ* H)ᶜ ᵥ* Hᵀ)ᶜ = x,
        hammingBall (0 : m → BoolSemifield) d ⊆
          Set.range (fun y : k → BoolSemifield ↦ (yᶜ ᵥ* Hᵀ)ᶜ),
        hammingBall (1 : m → BoolSemifield) d ⊆ colSpace H ] :=
  dRev_tfae_of_galoisConnection H (fun _ ↦ rfl) (galoisConnection_vecMul_compl_transpose H) d

/-- Residuated-mapping version of the 4-way TFAE theorem using `repMatrix f` and
`residualFun hf`. -/
theorem dRev_tfae_of_isResiduated [Fintype m] [DecidableEq m] [Fintype k]
    {f : (m → BoolSemifield) → (k → BoolSemifield)} (hf : IsResiduated f) (d : ℕ) :
    List.TFAE
      [ IsDRev (repMatrix f) d,
        ∀ x ∈ hammingBall (0 : m → BoolSemifield) d, residualFun hf (f x) = x,
        hammingBall (0 : m → BoolSemifield) d ⊆ Set.range (residualFun hf),
        hammingBall (1 : m → BoolSemifield) d ⊆ colSpace (repMatrix f) ] :=
  dRev_tfae_of_galoisConnection (repMatrix f)
    (fun x ↦ (vecMul_repMatrix_eq hf x).symm) (residualFun_spec hf) d

end BooleanMatrixResiduation

end Papers.arxiv_2202_05876

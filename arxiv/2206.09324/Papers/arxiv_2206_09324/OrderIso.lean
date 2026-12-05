module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Choi matrices revisited",
   arXiv:2206.09324 (v1), https://arxiv.org/abs/2206.09324, DOI:
   https://doi.org/10.1063/5.0107646. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09324.MapDuality

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Complete Order Isomorphisms, Cone Duality, and Inner Conjugation Maps

Equivalence between the generalized Choi correspondence of $C_\sigma \in M_n(M_n(\mathbb{C}))$,
cone-preservation identities for $\mathbb{CP}[M_n, M_m]$ and $\mathbb{CP}[M_m, M_n]$ under
precomposition and postcomposition, complete order isomorphisms of $M_n(\mathbb{C})$, and
conjugation maps $\mathrm{Ad}_s(x) = s^* x s$ for nonsingular $s \in M_n(\mathbb{C})$, together
with vector-Choi nonsingularity and linear bijectivity of $C^\Sigma_\varphi$:
1. Transport of the Choi correspondence from `Fin m` to arbitrary nonempty `Fintype` codomains,
   cone-duality `List.TFAE` characterizations of $\varphi \circ \sigma \in \mathbb{CP}$, and
   equivalences between Choi correspondence of $C_\sigma$, cone-image equalities, and
   `IsCompleteOrderIso σ`.
2. Characterization of bijectivity of $\mathrm{Ad}_s$ by invertibility of $s$, and Kraus-sum /
   rank-one quadratic-form proof that every complete order isomorphism of $M_n(\mathbb{C})$ has the
   form $\mathrm{Ad}_s$ for a unit $s \in M_n(\mathbb{C})^\times$.
3. Nonsingularity characterization of vector-induced Choi matrices $C^s_\varphi$ and linear
   bijectivity of $\varphi \mapsto C^S_\varphi$ whenever $S$ satisfies the Choi correspondence.

## Main declarations

- `Papers.«arxiv-2206.09324».satisfiesChoiCorrespondence_choiMatrix_iff`,
  `Papers.«arxiv-2206.09324».satisfiesChoiCorrespondence_iff_forall_fintype`: reformulation of the
  Choi correspondence for $C_\sigma$ and arbitrary nonempty finite codomains.
- `Papers.«arxiv-2206.09324».isCompletelyPositive_comp_tfae`,
  `Papers.«arxiv-2206.09324».forall_isCompletelyPositive_iff_comp_iff_isCompleteOrderIso`,
  `Papers.«arxiv-2206.09324».forall_cpCone_eq_image_comp_iff_isCompleteOrderIso`,
  `Papers.«arxiv-2206.09324».forall_cpCone_eq_image_comp_transposeDual_iff_isCompleteOrderIso`:
  cone-duality equivalences characterizing `IsCompleteOrderIso σ`.
- `Papers.«arxiv-2206.09324».bijective_adMap_iff_isUnit`,
  `Papers.«arxiv-2206.09324».isCompleteOrderIso_iff_exists_isUnit_adMap`,
  `Papers.«arxiv-2206.09324».satisfiesChoiCorrespondence_choiMatrix_iff_exists_isUnit_adMap`:
  invertibility of $\mathrm{Ad}_s$ and classification of complete order isomorphisms as
  $\mathrm{Ad}_s$ for nonsingular $s$.
- `Papers.«arxiv-2206.09324».satisfiesChoiCorrespondence_tildeVec_iff_isUnit`,
  `Papers.«arxiv-2206.09324».vecChoi_choi_correspondence_iff_isUnit`,
  `Papers.«arxiv-2206.09324».bijective_genChoi_choiMatrix_iff_bijective_comp`,
  `Papers.«arxiv-2206.09324».bijective_comp_right_iff_bijective`,
  `Papers.«arxiv-2206.09324».SatisfiesChoiCorrespondence.bijective_genChoi`: vector-Choi
  nonsingularity and bijectivity of generalized Choi maps.

## Source correspondence

Cites `main.tex`:
- `\label{c1}`, `\label{c2}` (lines 197–234): `satisfiesChoiCorrespondence_choiMatrix_iff`,
  `satisfiesChoiCorrespondence_iff_forall_fintype`, `isCompletelyPositive_comp_tfae`,
  `forall_isCompletelyPositive_iff_comp_iff_isCompleteOrderIso`,
  `forall_cpCone_eq_image_comp_iff_isCompleteOrderIso`,
  `forall_cpCone_eq_image_comp_transposeDual_iff_isCompleteOrderIso`.
- `(iv) ↔ (v)` and `(i) ↔ (v)` (lines 238–250, 270–283, 293–294):
  `bijective_adMap_iff_isUnit`, `isCompleteOrderIso_iff_exists_isUnit_adMap`,
  `satisfiesChoiCorrespondence_choiMatrix_iff_exists_isUnit_adMap`.
- `\label{kkk}`, `\label{kk}`, `\label{rel}` (lines 175–177, 263–265, 291–296):
  `satisfiesChoiCorrespondence_tildeVec_iff_isUnit`, `vecChoi_choi_correspondence_iff_isUnit`,
  `bijective_genChoi_choiMatrix_iff_bijective_comp`, `bijective_comp_right_iff_bijective`,
  `SatisfiesChoiCorrespondence.bijective_genChoi`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix
open CStarMatrix

namespace Papers.arxiv_2206_09324

/-! ### Private transport and linear-algebra helpers -/

section Helpers

private lemma genChoi_comp_reindexₗ_nonneg_iff {n m m' : Type*} [Fintype n] [Fintype m]
    [Fintype m'] (e : m ≃ m') (S : CStarMatrix n n (CStarMatrix n n ℂ))
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    0 ≤ genChoi S ((reindexₗ ℂ ℂ e e).toLinearMap.comp φ) ↔ 0 ≤ genChoi S φ := by
  let α : CStarMatrix m m ℂ ≃⋆ₐ[ℂ] CStarMatrix m' m' ℂ := reindexₐ ℂ ℂ e
  let β : CStarMatrix n n (CStarMatrix m m ℂ) →⋆ₙₐ[ℂ] CStarMatrix n n (CStarMatrix m' m' ℂ) :=
    mapₙₐ α.toNonUnitalStarAlgHom
  have hβ_inj : Function.Injective β := map_injective α.injective
  have heq : genChoi S ((reindexₗ ℂ ℂ e e).toLinearMap.comp φ) = β (genChoi S φ) := by
    ext i j a b; simp [genChoi_apply, β, α]
  rw [heq]
  simpa using NonUnitalStarAlgHom.map_le_map_iff β hβ_inj (x := 0) (y := genChoi S φ)

private lemma isCompletelyPositive_comp_reindexₗ_iff {n m m' : Type*} [Fintype n] [Fintype m]
    [Fintype m'] (e : m ≃ m') (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    IsCompletelyPositive ((reindexₗ ℂ ℂ e e).toLinearMap.comp φ) ↔ IsCompletelyPositive φ := by
  classical
  rw [isCompletelyPositive_iff_choiMatrix_nonneg, isCompletelyPositive_iff_choiMatrix_nonneg,
    ← genChoi_universalChoi, ← genChoi_universalChoi]
  exact genChoi_comp_reindexₗ_nonneg_iff e (universalChoi n) φ

private lemma isCompletelyPositive_reindexₗ {n m : Type*} [Fintype n] [Fintype m] (e : n ≃ m) :
    IsCompletelyPositive ((reindexₗ ℂ ℂ e e).toLinearMap :
      CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) := by
  have heq : ((reindexₗ ℂ ℂ e e).toLinearMap : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) =
      (reindexₗ ℂ ℂ e e).toLinearMap.comp LinearMap.id := by ext x i j; rfl
  rw [heq, isCompletelyPositive_comp_reindexₗ_iff]
  exact isCompletelyPositive_id

private lemma exists_ne_zero_comp_eq_zero_of_not_surjective
    {n m : Type*} [Nonempty m]
    {σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ} (hnsurj : ¬Function.Surjective σ) :
    ∃ φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ, φ ≠ 0 ∧ φ.comp σ = 0 := by
  have hlt : LinearMap.range σ < ⊤ := lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hnsurj)
  obtain ⟨ℓ, hℓ_ne, hℓ_ker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range σ) hlt
  obtain ⟨j₀⟩ := ‹Nonempty m›
  let oneAll : CStarMatrix m m ℂ := ofMatrix fun _ _ ↦ 1
  let φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ := LinearMap.smulRight ℓ oneAll
  refine ⟨φ, ?_, ?_⟩
  · intro hφ
    apply hℓ_ne
    ext x
    have hx := congrArg (fun M : CStarMatrix m m ℂ ↦ M j₀ j₀) (DFunLike.congr_fun hφ x)
    change ℓ x • (1 : ℂ) = 0 at hx
    simpa using hx
  · ext x a b
    have hmem : σ x ∈ LinearMap.ker ℓ := hℓ_ker (LinearMap.mem_range_self σ x)
    have hzero : ℓ (σ x) = 0 := LinearMap.mem_ker.mp hmem
    simp [φ, hzero]

private lemma bijective_of_surjective {n : Type*} [Finite n]
    {σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ} (hsurj : Function.Surjective σ) :
    Function.Bijective σ := by
  let _ := Fintype.ofFinite n
  have : FiniteDimensional ℂ (CStarMatrix n n ℂ) := Module.Finite.of_basis (stdUnitsBasis n)
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma ketBra_sum_eq_ketBra_imp_mul_eq
    {ι α : Type*} [Fintype ι] [Finite α]
    {v : ι → α → ℂ} {w : α → ℂ}
    (h : ∑ p : ι, ketBra (v p) (v p) = ketBra w w) (p : ι) (a b : α) :
    v p a * w b = v p b * w a := by
  classical
  let _ := Fintype.ofFinite α
  let u : α → ℂ :=
    star (w b) • Pi.single (M := fun _ : α ↦ ℂ) a 1 -
      star (w a) • Pi.single (M := fun _ : α ↦ ℂ) b 1
  have hinner (ξ : α → ℂ) :
      (∑ q : α, star (ξ q) * u q) = star (ξ a * w b - ξ b * w a) := by
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hsingle (c : α) (z : ℂ) :
        (∑ q : α, star (ξ q) * (z * Pi.single (M := fun _ : α ↦ ℂ) c (1 : ℂ) q)) =
          star (ξ c) * z := by
      rw [Fintype.sum_eq_single c fun q hq ↦ by simp [Pi.single_eq_of_ne hq]]
      simp
    rw [hsingle a (star (w b)), hsingle b (star (w a)), star_sub, star_mul, star_mul]
    ring
  have hquad (ξ : α → ℂ) :
      (∑ q : α, ∑ r : α, star (u q) * ketBra ξ ξ q r * u r) =
        (ξ a * w b - ξ b * w a) * star (ξ a * w b - ξ b * w a) := by
    have hfact : (∑ q : α, ∑ r : α, star (u q) * ketBra ξ ξ q r * u r) =
        star (∑ q : α, star (ξ q) * u q) * (∑ r : α, star (ξ r) * u r) := by
      simp only [ketBra_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hfact, hinner, star_star]
  have hsum : (∑ q : α, ∑ r : α, star (u q) * (∑ p' : ι, ketBra (v p') (v p')) q r * u r) =
      ∑ p' : ι, (v p' a * w b - v p' b * w a) * star (v p' a * w b - v p' b * w a) := by
    simp_rw [CStarMatrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine ((Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm).trans ?_).trans
      (Finset.sum_congr rfl fun p' _ ↦ hquad (v p'))
    rw [Finset.sum_comm]
  have hrhs : (∑ q : α, ∑ r : α, star (u q) * ketBra w w q r * u r) = 0 := by
    rw [hquad w]
    ring
  have hzero_c :
      (∑ p' : ι, (v p' a * w b - v p' b * w a) * star (v p' a * w b - v p' b * w a)) = 0 := by
    rw [← hsum, h, hrhs]
  have hnormSq (z : ℂ) : (z * star z).re = Complex.normSq z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hzero_r : ∑ p' : ι, Complex.normSq (v p' a * w b - v p' b * w a) = 0 := by
    have hre := congrArg Complex.re hzero_c
    rw [Complex.re_sum, Complex.zero_re] at hre
    exact (Finset.sum_congr rfl fun p' _ ↦ hnormSq _).symm.trans hre
  have hp0 : Complex.normSq (v p a * w b - v p b * w a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦ Complex.normSq_nonneg _).mp hzero_r p
      (Finset.mem_univ p)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hp0)

end Helpers

/-! ### 1. Choi correspondence & cone-duality equivalences -/

section ChoiAndConeDuality

/-- For any $\mathbb{C}$-linear map $\sigma : M_n(\mathbb{C}) \to M_n(\mathbb{C})$, its Choi matrix
$C_\sigma$ satisfies the Choi correspondence if and only if precomposition with $\sigma$ preserves
and reflects complete positivity into $M_m(\mathbb{C})$ for every $m \ge 1$. -/
theorem satisfiesChoiCorrespondence_choiMatrix_iff {n : Type*} [Fintype n] [DecidableEq n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    SatisfiesChoiCorrespondence (choiMatrix σ) ↔
      ∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
        IsCompletelyPositive φ ↔ IsCompletelyPositive (φ.comp σ) := by
  simp_rw [satisfiesChoiCorrespondence_iff, genChoi_choiMatrix,
    ← isCompletelyPositive_iff_choiMatrix_nonneg]

/-- A matrix $S \in M_n(M_n(\mathbb{C}))$ satisfies the Choi correspondence if and only if for
every nonempty finite type $m$ and every linear map $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$,
$\varphi$ is completely positive iff $0 \le C^S_\varphi$. -/
theorem satisfiesChoiCorrespondence_iff_forall_fintype {n : Type*} [Fintype n]
    (S : CStarMatrix n n (CStarMatrix n n ℂ)) :
    SatisfiesChoiCorrespondence S ↔
      ∀ (m : Type) [Fintype m] [Nonempty m]
        (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ),
        IsCompletelyPositive φ ↔ 0 ≤ genChoi S φ := by
  rw [satisfiesChoiCorrespondence_iff]
  constructor
  · intro h m _ _ φ
    let k : ℕ := Fintype.card m
    have : NeZero k := ⟨Fintype.card_ne_zero⟩
    let e : m ≃ Fin k := Fintype.equivFin m
    rw [← isCompletelyPositive_comp_reindexₗ_iff e φ, ← genChoi_comp_reindexₗ_nonneg_iff e S φ]
    exact h k ((reindexₗ ℂ ℂ e e).toLinearMap.comp φ)
  · intro h m _ φ
    exact h (Fin m) φ

/-- Fourfold equivalence characterizing complete positivity of $\varphi \circ \sigma$ via
`mapPairing`, the transpose-dual map $\sigma^*$, and the dual cone of
$\mathbb{CP} \circ \{\sigma^*\}$. -/
theorem isCompletelyPositive_comp_tfae {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    List.TFAE
      [ IsCompletelyPositive (φ.comp σ),
        ∀ τ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ,
          IsCompletelyPositive τ → 0 ≤ mapPairing (φ.comp σ) τ,
        ∀ τ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ,
          IsCompletelyPositive τ → 0 ≤ mapPairing φ (τ.comp (transposeDual σ)),
        φ ∈ dualCone ((fun τ ↦ τ.comp (transposeDual σ)) '' {τ | IsCompletelyPositive τ}) ] := by
  tfae_have 1 ↔ 2 := by
    have hmem : φ.comp σ ∈ {ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ |
        IsCompletelyPositive ψ} ↔
        φ.comp σ ∈ dualCone {ψ | IsCompletelyPositive ψ} := by
      rw [dualCone_completelyPositive]
    simpa [mem_dualCone_iff] using hmem
  tfae_have 2 ↔ 3 := by simp_rw [mapPairing_comp_eq]
  tfae_have 3 ↔ 4 := by simp [mem_dualCone_iff]
  tfae_finish

/-- Precomposition with $\sigma : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ preserves and reflects
complete positivity into $M_m(\mathbb{C})$ for every $m \ge 1$ if and only if $\sigma$ is a
complete order isomorphism. -/
theorem forall_isCompletelyPositive_iff_comp_iff_isCompleteOrderIso
    {n : Type*} [Fintype n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    (∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
      IsCompletelyPositive φ ↔ IsCompletelyPositive (φ.comp σ)) ↔
      IsCompleteOrderIso σ := by
  classical
  constructor
  · intro h
    by_cases hne : Nonempty n
    · have hsurj : Function.Surjective σ := by
        by_contra hnsurj
        obtain ⟨φ, hφ_ne, hφσ⟩ :=
          exists_ne_zero_comp_eq_zero_of_not_surjective (m := Fin 1) hnsurj
        have hcp_pos : IsCompletelyPositive φ :=
          (h 1 φ).mpr (hφσ.symm ▸ isCompletelyPositive_zero)
        have hnegσ : (-φ).comp σ = 0 := by rw [LinearMap.neg_comp, hφσ, neg_zero]
        have hcp_neg : IsCompletelyPositive (-φ) :=
          (h 1 (-φ)).mpr (hnegσ.symm ▸ isCompletelyPositive_zero)
        have hpos : 0 ≤ choiMatrix φ := (isCompletelyPositive_iff_choiMatrix_nonneg φ).mp hcp_pos
        have hneg : 0 ≤ choiMatrix (-φ) :=
          (isCompletelyPositive_iff_choiMatrix_nonneg (-φ)).mp hcp_neg
        have hneg_eq : choiMatrix (-φ) = -choiMatrix φ := by
          simpa only [choiEquiv_apply] using map_neg choiEquiv φ
        rw [hneg_eq, neg_nonneg] at hneg
        have hchoi_zero : choiEquiv φ = 0 := by
          rw [choiEquiv_apply]
          exact le_antisymm hneg hpos
        exact hφ_ne (choiEquiv.injective (hchoi_zero.trans (map_zero choiEquiv).symm))
      have hbij : Function.Bijective σ := bijective_of_surjective hsurj
      let e : CStarMatrix n n ℂ ≃ₗ[ℂ] CStarMatrix n n ℂ := LinearEquiv.ofBijective σ hbij
      let k : ℕ := Fintype.card n
      have : NeZero k := ⟨Fintype.card_ne_zero⟩
      let ev : n ≃ Fin k := Fintype.equivFin n
      let α : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
        (reindexₗ ℂ ℂ ev ev).toLinearMap
      have hα : IsCompletelyPositive α := isCompletelyPositive_reindexₗ ev
      have hcp_σ : IsCompletelyPositive e.toLinearMap := by
        have hcomp : IsCompletelyPositive (α.comp σ) := (h k α).mp hα
        exact (isCompletelyPositive_comp_reindexₗ_iff ev σ).mp hcomp
      have hcp_inv : IsCompletelyPositive e.symm.toLinearMap := by
        have hcomp_eq : (α.comp e.symm.toLinearMap).comp σ = α := by
          ext x i j
          change α (e.symm (e x)) i j = α x i j
          rw [LinearEquiv.symm_apply_apply]
        have hcomp : IsCompletelyPositive (α.comp e.symm.toLinearMap) :=
          (h k (α.comp e.symm.toLinearMap)).mpr (hcomp_eq.symm ▸ hα)
        exact (isCompletelyPositive_comp_reindexₗ_iff ev e.symm.toLinearMap).mp hcomp
      exact (isCompleteOrderIso_iff σ).mpr ⟨e, rfl, hcp_σ, hcp_inv⟩
    · have : IsEmpty n := not_nonempty_iff.mp hne
      refine (isCompleteOrderIso_iff σ).mpr
        ⟨LinearEquiv.refl ℂ (CStarMatrix n n ℂ), ?_, isCompletelyPositive_id,
          isCompletelyPositive_id⟩
      ext x i
      exact (IsEmpty.false i).elim
  · intro hσ m _ φ
    obtain ⟨hcp_σ, τ, hcp_τ, hστ, _⟩ := (isCompleteOrderIso_iff_exists_inv σ).mp hσ
    refine ⟨fun hφ ↦ hφ.comp hcp_σ, fun hφσ ↦ ?_⟩
    have heq : (φ.comp σ).comp τ = φ := by rw [LinearMap.comp_assoc, hστ, LinearMap.comp_id]
    exact heq ▸ hφσ.comp hcp_τ

/-- The completely positive cone $\mathbb{CP}[M_m, M_n]$ equals $\{\sigma\} \circ
\mathbb{CP}[M_m, M_n]$ for every $m \ge 1$ if and only if $\sigma$ is a complete order
isomorphism. -/
theorem forall_cpCone_eq_image_comp_iff_isCompleteOrderIso
    {n : Type*} [Fintype n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    (∀ (m : ℕ) [NeZero m],
      {ψ : CStarMatrix (Fin m) (Fin m) ℂ →ₗ[ℂ] CStarMatrix n n ℂ | IsCompletelyPositive ψ} =
        (fun ψ ↦ σ.comp ψ) '' {ψ | IsCompletelyPositive ψ}) ↔
      IsCompleteOrderIso σ := by
  constructor
  · intro h
    by_cases hne : Nonempty n
    · let k : ℕ := Fintype.card n
      have : NeZero k := ⟨Fintype.card_ne_zero⟩
      let ev : n ≃ Fin k := Fintype.equivFin n
      let α : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
        (reindexₗ ℂ ℂ ev ev).toLinearMap
      let β : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
        (reindexₗ ℂ ℂ ev.symm ev.symm).toLinearMap
      have hα : IsCompletelyPositive α := isCompletelyPositive_reindexₗ ev
      have hβ : IsCompletelyPositive β := isCompletelyPositive_reindexₗ ev.symm
      have hβα : ∀ x, β (α x) = x := fun x ↦ by
        ext i j
        change x (ev.symm (ev i)) (ev.symm (ev j)) = x i j
        simp
      have hcp_σ : IsCompletelyPositive σ := by
        have hmem : σ.comp β ∈
            {ψ : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] CStarMatrix n n ℂ |
              IsCompletelyPositive ψ} := by
          rw [h k]
          exact ⟨β, hβ, rfl⟩
        have hcomp : ((σ.comp β).comp α) = σ := by
          ext x i j
          change σ (β (α x)) i j = σ x i j
          rw [hβα]
        exact hcomp ▸ hmem.comp hα
      have hβ_mem : β ∈ (fun ψ ↦ σ.comp ψ) ''
          {ψ : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] CStarMatrix n n ℂ |
            IsCompletelyPositive ψ} := by
        rw [← h k]
        exact hβ
      obtain ⟨ψ₀, hψ₀, hσψ₀⟩ := hβ_mem
      let τ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ := ψ₀.comp α
      have hcp_τ : IsCompletelyPositive τ := hψ₀.comp hα
      have hστ : σ.comp τ = LinearMap.id := by
        ext x : 1
        exact (DFunLike.congr_fun hσψ₀ (α x)).trans (hβα x)
      have hsurj : Function.Surjective σ := fun x ↦ ⟨τ x, DFunLike.congr_fun hστ x⟩
      have hinj : Function.Injective σ := (bijective_of_surjective hsurj).1
      have hτσ : τ.comp σ = LinearMap.id := by
        ext x : 1
        apply hinj
        exact DFunLike.congr_fun hστ (σ x)
      exact (isCompleteOrderIso_iff_exists_inv σ).mpr ⟨hcp_σ, τ, hcp_τ, hστ, hτσ⟩
    · have : IsEmpty n := not_nonempty_iff.mp hne
      refine (isCompleteOrderIso_iff σ).mpr
        ⟨LinearEquiv.refl ℂ (CStarMatrix n n ℂ), ?_, isCompletelyPositive_id,
          isCompletelyPositive_id⟩
      ext x i
      exact (IsEmpty.false i).elim
  · intro hσ m _
    obtain ⟨hcp_σ, τ, hcp_τ, hστ, _⟩ := (isCompleteOrderIso_iff_exists_inv σ).mp hσ
    ext ψ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun hψ ↦ ⟨τ.comp ψ, hcp_τ.comp hψ, ?_⟩, ?_⟩
    · rw [← LinearMap.comp_assoc, hστ, LinearMap.id_comp]
    · rintro ⟨ψ', hψ', rfl⟩
      exact hcp_σ.comp hψ'

/-- The completely positive cone $\mathbb{CP}[M_n, M_m]$ equals
$\mathbb{CP}[M_n, M_m] \circ \{\sigma^*\}$ for every $m \ge 1$ if and only if $\sigma$ is a
complete order isomorphism. -/
theorem forall_cpCone_eq_image_comp_transposeDual_iff_isCompleteOrderIso
    {n : Type*} [Fintype n] [DecidableEq n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    (∀ (m : ℕ) [NeZero m],
      {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ | IsCompletelyPositive φ} =
        (fun τ ↦ τ.comp (transposeDual σ)) '' {τ | IsCompletelyPositive τ}) ↔
      IsCompleteOrderIso σ := by
  rw [← forall_cpCone_eq_image_comp_iff_isCompleteOrderIso]
  refine forall_congr' fun m ↦ forall_congr' fun _ ↦ ?_
  constructor
  · intro h
    ext ψ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hψ
      have hmem : transposeDual ψ ∈
          (fun τ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ ↦
            τ.comp (transposeDual σ)) '' {τ | IsCompletelyPositive τ} := by
        rw [← h]
        exact (isCompletelyPositive_transposeDual_iff ψ).mpr hψ
      obtain ⟨τ, hτ, hτ_eq⟩ := hmem
      refine ⟨transposeDual τ, (isCompletelyPositive_transposeDual_iff τ).mpr hτ, ?_⟩
      have hdual := congrArg transposeDual hτ_eq
      rwa [transposeDual_comp, transposeDual_transposeDual, transposeDual_transposeDual] at hdual
    · rintro ⟨ψ', hψ', rfl⟩
      have hmem : (transposeDual ψ').comp (transposeDual σ) ∈
          {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ |
            IsCompletelyPositive φ} := by
        rw [h]
        exact ⟨transposeDual ψ', (isCompletelyPositive_transposeDual_iff ψ').mpr hψ', rfl⟩
      have hcomp : transposeDual (σ.comp ψ') = (transposeDual ψ').comp (transposeDual σ) :=
        transposeDual_comp σ ψ'
      exact (isCompletelyPositive_transposeDual_iff (σ.comp ψ')).mp (hcomp.symm ▸ hmem)
  · intro h
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hφ
      have hmem : transposeDual φ ∈
          (fun ψ : CStarMatrix (Fin m) (Fin m) ℂ →ₗ[ℂ] CStarMatrix n n ℂ ↦ σ.comp ψ) ''
            {ψ | IsCompletelyPositive ψ} := by
        rw [← h]
        exact (isCompletelyPositive_transposeDual_iff φ).mpr hφ
      obtain ⟨ψ, hψ, hψ_eq⟩ := hmem
      refine ⟨transposeDual ψ, (isCompletelyPositive_transposeDual_iff ψ).mpr hψ, ?_⟩
      have hdual := congrArg transposeDual hψ_eq
      rwa [transposeDual_comp, transposeDual_transposeDual] at hdual
    · rintro ⟨τ, hτ, rfl⟩
      have hmem : σ.comp (transposeDual τ) ∈
          {ψ : CStarMatrix (Fin m) (Fin m) ℂ →ₗ[ℂ] CStarMatrix n n ℂ |
            IsCompletelyPositive ψ} := by
        rw [h]
        exact ⟨transposeDual τ, (isCompletelyPositive_transposeDual_iff τ).mpr hτ, rfl⟩
      have hcomp : transposeDual (τ.comp (transposeDual σ)) = σ.comp (transposeDual τ) := by
        rw [transposeDual_comp, transposeDual_transposeDual]
      exact (isCompletelyPositive_transposeDual_iff (τ.comp (transposeDual σ))).mp
        (hcomp.symm ▸ hmem)

end ChoiAndConeDuality

/-! ### 2. Invertibility of `adMap` and Kraus extreme-ray classification -/

section AdMapAndKraus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The conjugation map $\mathrm{Ad}_s : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is bijective if and
only if $s$ is invertible in $M_n(\mathbb{C})$. -/
theorem bijective_adMap_iff_isUnit (s : CStarMatrix n n ℂ) :
    Function.Bijective (adMap s) ↔ IsUnit s := by
  constructor
  · intro hbij
    obtain ⟨x, hx⟩ := hbij.2 1
    rw [adMap_apply] at hx
    have hmat : ofMatrixRingEquiv.symm (star s * x * s) = ofMatrixRingEquiv.symm 1 :=
      congrArg ofMatrixRingEquiv.symm hx
    rw [map_mul, map_mul, map_one] at hmat
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hdet
    have hs_det : (ofMatrix.symm s).det ≠ 0 := by
      intro h0
      have hzero : ((ofMatrixRingEquiv.symm (star s)).det *
          (ofMatrixRingEquiv.symm x).det) * (ofMatrixRingEquiv.symm s).det = 0 := by
        change _ * (ofMatrix.symm s).det = 0
        rw [h0, mul_zero]
      exact one_ne_zero (hdet.symm.trans hzero)
    exact (isUnit_iff_det_ne_zero s).mpr hs_det
  · rintro ⟨u, rfl⟩
    exact adMapUnitEquiv_def u ▸ (adMapUnitEquiv u).bijective

/-- A $\mathbb{C}$-linear map $\sigma : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is a complete order
isomorphism if and only if $\sigma = \mathrm{Ad}_s$ for some invertible matrix
$s \in M_n(\mathbb{C})^\times$. -/
theorem isCompleteOrderIso_iff_exists_isUnit_adMap
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    IsCompleteOrderIso σ ↔ ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ σ = adMap s := by
  refine ⟨?_, fun ⟨s, hs, hσ⟩ ↦ hσ ▸ isCompleteOrderIso_adMap_of_isUnit hs⟩
  intro hσ
  by_cases hne : Nonempty n
  · obtain ⟨i₀⟩ := hne
    obtain ⟨hcp_σ, τ, hcp_τ, hστ, _⟩ := (isCompleteOrderIso_iff_exists_inv σ).mp hσ
    obtain ⟨K, hK⟩ := (isCompletelyPositive_iff_exists_kraus σ).mp hcp_σ
    obtain ⟨L, hL⟩ := (isCompletelyPositive_iff_exists_kraus τ).mp hcp_τ
    have hσ_eq : σ = ∑ i : n × n, adMap (K i) := by
      ext X a b
      simp [hK X, adMap_apply, star_eq_conjTranspose]
    have hτ_eq : τ = ∑ j : n × n, adMap (L j) := by
      ext X a b
      simp [hL X, adMap_apply, star_eq_conjTranspose]
    have hcomp_sum : (∑ p : (n × n) × (n × n), adMap (L p.2 * K p.1)) = LinearMap.id := by
      rw [← hστ, hσ_eq, hτ_eq, Fintype.sum_prod_type]
      ext X a b
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, CStarMatrix.sum_apply,
        ← adMap_comp_adMap]
      exact Finset.sum_comm
    let v : (n × n) × (n × n) → n × n → ℂ :=
      fun p ↦ bipartiteCoordEquiv n (tildeVec (L p.2 * K p.1))
    let w : n × n → ℂ := bipartiteCoordEquiv n (omegaVec n)
    have hket : (∑ p : (n × n) × (n × n), ketBra (v p) (v p)) = ketBra w w := by
      have hchoi := congrArg (fun φ ↦ blockNonUnitalStarAlgEquiv (choiEquiv φ)) hcomp_sum
      simp only [map_sum, choiEquiv_apply, choiMatrix_adMap, choiMatrix_id,
        ← bipartiteKetBra_omegaVec, blockNonUnitalStarAlgEquiv_bipartiteKetBra] at hchoi
      exact hchoi
    have hw_diag : w (i₀, i₀) = 1 := by simp [w]
    let c : n × n → n × n → ℂ := fun i j ↦ (L j * K i) i₀ i₀
    have hLK (i j : n × n) : L j * K i = c i j • (1 : CStarMatrix n n ℂ) := by
      ext k l
      have hprop := ketBra_sum_eq_ketBra_imp_mul_eq hket (i, j) (k, l) (i₀, i₀)
      rw [hw_diag, mul_one] at hprop
      have hprop' : star ((L j * K i) k l) =
          star (c i j) * (if k = l then (1 : ℂ) else 0) := by
        simpa [v, w, c] using hprop
      have hst := congrArg star hprop'
      simp only [star_star, star_mul] at hst
      have hite : star (if k = l then (1 : ℂ) else 0) = if k = l then 1 else 0 := by
        by_cases hkl : k = l <;> simp [hkl]
      rw [hite, mul_comm] at hst
      simpa [CStarMatrix.one_apply, CStarMatrix.smul_apply, smul_eq_mul] using hst
    have hex_ne : ∃ p : (n × n) × (n × n), c p.1 p.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hentry := congrArg (fun M ↦ M (i₀, i₀) (i₀, i₀)) hket
      simp only [CStarMatrix.sum_apply, ketBra_apply, hw_diag, star_one, mul_one] at hentry
      have hlhs : (∑ p : (n × n) × (n × n), v p (i₀, i₀) * star (v p (i₀, i₀))) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [v, c, hall p]
      exact one_ne_zero (hentry.symm.trans hlhs)
    obtain ⟨⟨i₁, j₁⟩, hc₁⟩ := hex_ne
    let M : CStarMatrix n n ℂ := (c i₁ j₁)⁻¹ • L j₁
    have hMK₁ : M * K i₁ = 1 := by
      rw [smul_mul, hLK i₁ j₁, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
    have hK₁M : K i₁ * M = 1 := by
      apply ofMatrixRingEquiv.symm.injective
      rw [map_mul, map_one]
      have hm : ofMatrixRingEquiv.symm M * ofMatrixRingEquiv.symm (K i₁) = 1 := by
        rw [← map_mul, hMK₁, map_one]
      exact mul_eq_one_comm.mp hm
    have hunit_K₁ : IsUnit (K i₁) := ⟨⟨K i₁, M, hK₁M, hMK₁⟩, rfl⟩
    let μ : n × n → ℂ := fun i ↦ (c i₁ j₁)⁻¹ * c i j₁
    have hKi (i : n × n) : K i = μ i • K i₁ := by
      have hMKi : M * K i = μ i • (1 : CStarMatrix n n ℂ) := by
        rw [smul_mul, hLK i j₁, smul_smul]
      calc
        K i = 1 * K i := (one_mul _).symm
        _ = (K i₁ * M) * K i := by rw [hK₁M]
        _ = K i₁ * (M * K i) := mul_assoc _ _ _
        _ = K i₁ * (μ i • 1) := by rw [hMKi]
        _ = μ i • (K i₁ * 1) := CStarMatrix.mul_smul _ _ _
        _ = μ i • K i₁ := by rw [mul_one]
    have hμ₁ : μ i₁ = 1 := inv_mul_cancel₀ hc₁
    let S : ℝ := ∑ i : n × n, Complex.normSq (μ i)
    have hS_pos : 0 < S := by
      have hle : Complex.normSq (μ i₁) ≤ S :=
        Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (μ i)) (Finset.mem_univ i₁)
      rw [hμ₁, map_one] at hle
      exact lt_of_lt_of_le one_pos hle
    let r : ℝ := Real.sqrt S
    have hr_pos : 0 < r := Real.sqrt_pos_of_pos hS_pos
    have hr_sq : r * r = S := Real.mul_self_sqrt hS_pos.le
    let s : CStarMatrix n n ℂ := (r : ℂ) • K i₁
    have hs_unit : IsUnit s := by
      have hr_unit : IsUnit (r : ℂ) := Ne.isUnit (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      rw [show s = algebraMap ℂ (CStarMatrix n n ℂ) (r : ℂ) * K i₁ from Algebra.smul_def _ _]
      exact (hr_unit.map (algebraMap ℂ (CStarMatrix n n ℂ))).mul hunit_K₁
    refine ⟨s, hs_unit, ?_⟩
    rw [hσ_eq]
    have had_smul (z : ℂ) (X : CStarMatrix n n ℂ) :
        adMap (z • K i₁) X = (Complex.normSq z : ℂ) • adMap (K i₁) X := by
      rw [adMap_apply, adMap_apply, star_smul, smul_mul, smul_mul, CStarMatrix.mul_smul, smul_smul,
        mul_comm (star z) z, Complex.star_def, Complex.mul_conj]
    ext X : 1
    rw [LinearMap.sum_apply, show adMap s X = (S : ℂ) • adMap (K i₁) X by
      rw [had_smul (r : ℂ) X, Complex.normSq_ofReal, hr_sq],
      Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hKi i, had_smul]
  · have : IsEmpty n := not_nonempty_iff.mp hne
    refine ⟨1, isUnit_one, ?_⟩
    ext x i
    exact (IsEmpty.false i).elim

/-- The Choi matrix $C_\sigma$ of $\sigma : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ satisfies the Choi
correspondence if and only if $\sigma = \mathrm{Ad}_s$ for some invertible matrix
$s \in M_n(\mathbb{C})^\times$. -/
theorem satisfiesChoiCorrespondence_choiMatrix_iff_exists_isUnit_adMap
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    SatisfiesChoiCorrespondence (choiMatrix σ) ↔
      ∃ s : CStarMatrix n n ℂ, IsUnit s ∧ σ = adMap s :=
  (satisfiesChoiCorrespondence_choiMatrix_iff σ).trans
    ((forall_isCompletelyPositive_iff_comp_iff_isCompleteOrderIso σ).trans
      (isCompleteOrderIso_iff_exists_isUnit_adMap σ))

end AdMapAndKraus

/-! ### 3. Vector-Choi nonsingularity & bijectivity of `genChoi` -/

section VecChoiAndBijectivity

/-- The rank-one bipartite matrix $|\tilde{s}\rangle\langle\tilde{s}| \in M_n(M_n(\mathbb{C}))$
satisfies the Choi correspondence if and only if $s \in M_n(\mathbb{C})$ is invertible. -/
theorem satisfiesChoiCorrespondence_tildeVec_iff_isUnit
    {n : Type*} [Fintype n] [DecidableEq n] (s : CStarMatrix n n ℂ) :
    SatisfiesChoiCorrespondence (bipartiteKetBra (tildeVec s) (tildeVec s)) ↔ IsUnit s := by
  rw [← choiMatrix_adMap, satisfiesChoiCorrespondence_choiMatrix_iff,
    forall_isCompletelyPositive_iff_comp_iff_isCompleteOrderIso]
  exact ⟨fun h ↦ (bijective_adMap_iff_isUnit s).mp
      ((isCompleteOrderIso_iff_bijective (adMap s)).mp h).1,
    isCompleteOrderIso_adMap_of_isUnit⟩

/-- Complete positivity of $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ is equivalent to
positivity of the vector-induced Choi matrix $C^s_\varphi$ for every $m \ge 1$ if and only if
$s \in M_n(\mathbb{C})$ is invertible. -/
theorem vecChoi_choi_correspondence_iff_isUnit
    {n : Type*} [Fintype n] [DecidableEq n] (s : CStarMatrix n n ℂ) :
    (∀ (m : ℕ) [NeZero m] (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ),
      IsCompletelyPositive φ ↔ 0 ≤ vecChoi s φ) ↔ IsUnit s := by
  simp_rw [vecChoi_def, ← satisfiesChoiCorrespondence_iff]
  exact satisfiesChoiCorrespondence_tildeVec_iff_isUnit s

/-- For any finite type $n$ and $\sigma : M_n(\mathbb{C}) \to M_n(\mathbb{C})$, the generalized Choi
assignment $\varphi \mapsto C^{C_\sigma}_\varphi$ on $\mathrm{Hom}_{\mathbb{C}}(M_n(\mathbb{C}),
M_m(\mathbb{C}))$ is bijective if and only if precomposition $\varphi \mapsto \varphi \circ \sigma$
is bijective. -/
theorem bijective_genChoi_choiMatrix_iff_bijective_comp
    {n m : Type*} [Finite n] [DecidableEq n]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    Function.Bijective
        (genChoi (choiMatrix σ) : (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) → _) ↔
      Function.Bijective
        (fun φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ ↦ φ.comp σ) := by
  let _ := Fintype.ofFinite n
  have heq : (genChoi (choiMatrix σ) : (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) → _) =
      ⇑(choiEquiv (n := n) (A := CStarMatrix m m ℂ)) ∘ (fun φ ↦ φ.comp σ) := by
    ext φ i j a b
    simp
  rw [heq]
  exact (choiEquiv (n := n) (A := CStarMatrix m m ℂ)).toEquiv.comp_bijective _

/-- For any finite type $n$ and nonempty type $m$, precomposition $\varphi \mapsto \varphi \circ
\sigma$ on $\mathrm{Hom}_{\mathbb{C}}(M_n(\mathbb{C}), M_m(\mathbb{C}))$ is bijective if and only if
$\sigma : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is bijective. -/
theorem bijective_comp_right_iff_bijective
    {n m : Type*} [Finite n] [Nonempty m]
    (σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    Function.Bijective
        (fun φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ ↦ φ.comp σ) ↔
      Function.Bijective σ := by
  constructor
  · intro hbij
    have hsurj : Function.Surjective σ := by
      by_contra hnsurj
      obtain ⟨φ, hφ_ne, hφσ⟩ := exists_ne_zero_comp_eq_zero_of_not_surjective (m := m) hnsurj
      have hzero : (0 : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ).comp σ = 0 :=
        LinearMap.zero_comp σ
      exact hφ_ne (hbij.1 (hφσ.trans hzero.symm))
    exact bijective_of_surjective hsurj
  · intro hσ
    let e : CStarMatrix n n ℂ ≃ₗ[ℂ] CStarMatrix n n ℂ := LinearEquiv.ofBijective σ hσ
    let E : (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) ≃
        (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :=
      { toFun := fun φ ↦ φ.comp e.toLinearMap
        invFun := fun ψ ↦ ψ.comp e.symm.toLinearMap
        left_inv := fun φ ↦ by ext x : 1; simp
        right_inv := fun ψ ↦ by ext x : 1; simp }
    exact E.bijective

/-- Every matrix $S \in M_n(M_n(\mathbb{C}))$ satisfying the Choi correspondence induces a
bijective generalized Choi map $\varphi \mapsto C^S_\varphi$ on
$\mathrm{Hom}_{\mathbb{C}}(M_n(\mathbb{C}), M_m(\mathbb{C}))$. -/
theorem SatisfiesChoiCorrespondence.bijective_genChoi
    {n m : Type*} [Fintype n]
    {S : CStarMatrix n n (CStarMatrix n n ℂ)} (hS : SatisfiesChoiCorrespondence S) :
    Function.Bijective (genChoi S : (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) → _) := by
  classical
  let σ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ := choiEquiv.symm S
  have hchoi : choiMatrix σ = S := by
    simpa only [choiEquiv_apply] using choiEquiv.apply_symm_apply S
  rw [← hchoi] at hS ⊢
  have hcoi : IsCompleteOrderIso σ :=
    (forall_isCompletelyPositive_iff_comp_iff_isCompleteOrderIso σ).mp
      ((satisfiesChoiCorrespondence_choiMatrix_iff σ).mp hS)
  obtain ⟨e, he, _, _⟩ := (isCompleteOrderIso_iff σ).mp hcoi
  rw [bijective_genChoi_choiMatrix_iff_bijective_comp, ← he]
  let E : (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) ≃
      (CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :=
    { toFun := fun φ ↦ φ.comp e.toLinearMap
      invFun := fun ψ ↦ ψ.comp e.symm.toLinearMap
      left_inv := fun φ ↦ by ext x : 1; simp
      right_inv := fun ψ ↦ by ext x : 1; simp }
  exact E.bijective

end VecChoiAndBijectivity

end Papers.arxiv_2206_09324

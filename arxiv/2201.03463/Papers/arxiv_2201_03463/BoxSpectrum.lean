module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463 (v1), https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03463.SegmentSpectrum

/-!
# High-Dimensional Box Networks, Kronecker-Sum Tensorization, and Spectral Statistics

Formalizes the lattice box geometries, Kronecker-sum Laplace tensorization (`\label{tensor}`), and
exact `(λ, ψ)` spectral formulas of Section 1.3 (`\label{sec:ex}`, Corollary 9 `\label{co:ex}`,
lines 352–361, 380–385) and Section 3.3 (`lines 757–763`) of Justin Salez, *Universality of cutoff
for exclusion with reservoirs* (`arXiv:2201.03463v1`, `draft.tex`):

1. **Indexed Cartesian products of reservoir networks (`productBoxNetwork`)**:
   - `productBoxNetwork` on `∀ k : Fin d, V k`, splitting equivalence `finPiSplitEquiv`, and
     Kronecker-sum Laplace decomposition `laplaceMatrix_productBoxNetwork_succ` (`\label{tensor}`).
   - Preservation of `IsLoopless`, `IsConnected`, and `HasNonemptyBoundary`, additivity of
     `spectralParam`, and coordinatewise product formulas for `perronVec` and `perronVec ⬝ᵥ 1`.
2. **Ambient lattice graphs and induced-box bridges (`\label{sec:ex}`)**:
   - Cartesian-product simple graphs `boxGraph`, the integer lattice `intLatticeGraph d` on
     `Fin d → ℤ`, and the positive-integer orthant lattice `posNatLatticeGraph d` on `Fin d → ℕ+`.
   - `openBoxNetwork`, `semiOpenBoxNetwork`, `lowerSemiOpenBoxNetwork`, and `hybridBoxNetwork`,
     together with exact bridges `openBoxNetwork_eq_comapEquiv_induced` and
     `semiOpenBoxNetwork_eq_comapEquiv_induced` to `inducedReservoirNetwork`.
3. **Exact `(λ, ψ)` formulas and universal Perron balance (`\label{co:ex}`)**:
   - `spectralParam_hybridBoxNetwork`, `spectralParam_openBoxNetwork`, `perronVec_openBoxNetwork`,
     `spectralParam_semiOpenBoxNetwork`, `perronVec_semiOpenBoxNetwork`, and
     `perronVec_lowerSemiOpenBoxNetwork`.
   - `four_div_pi_sq_pow_mul_card_le_sq`: universal balance `(4 / π²) ^ d * |V| ≤ ⟨ψ, 1⟩²`.

## Main declarations

- `productBoxNetwork`, `laplaceMatrix_productBoxNetwork_succ`, `spectralParam_productBoxNetwork`,
  `perronVec_productBoxNetwork`, `perronVec_productBoxNetwork_dotProduct_one`.
- `boxGraph`, `intLatticeGraph`, `posNatLatticeGraph`, `openBoxNetwork`, `semiOpenBoxNetwork`,
  `lowerSemiOpenBoxNetwork`, `hybridBoxNetwork`, `openBoxNetwork_eq_comapEquiv_induced`,
  `semiOpenBoxNetwork_eq_comapEquiv_induced`.
- `spectralParam_openBoxNetwork`, `perronVec_openBoxNetwork`, `spectralParam_semiOpenBoxNetwork`,
  `perronVec_semiOpenBoxNetwork`, `perronVec_lowerSemiOpenBoxNetwork`,
  `four_div_pi_sq_pow_mul_card_le_sq`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463v1`):
  - Section 1.3 (`lines 352–361, 380–385`, `\label{sec:ex}`, Corollary 9 `\label{co:ex}`):
    `intLatticeGraph`, `posNatLatticeGraph`, `openBoxNetwork`, `semiOpenBoxNetwork`,
    `hybridBoxNetwork`, `openBoxNetwork_eq_comapEquiv_induced`,
    `semiOpenBoxNetwork_eq_comapEquiv_induced`, `spectralParam_openBoxNetwork`,
    `perronVec_openBoxNetwork`, `spectralParam_semiOpenBoxNetwork`,
    `perronVec_semiOpenBoxNetwork`.
  - Section 3.3 (`lines 757–763`, `\label{tensor}`): `productBoxNetwork`,
    `laplaceMatrix_productBoxNetwork_succ`, `spectralParam_productBoxNetwork`,
    `perronVec_productBoxNetwork`, `four_div_pi_sq_pow_mul_card_le_sq`.

## Formalization notes

- `draft.tex` (`arXiv:2201.03463v1`, Section 1.3, `line 360`,
  Corollary 9 `\label{co:ex}`): on the semi-open box `[n_1] × ⋯ × [n_d]` induced inside
  `{1, 2, ...}^d`, the external reservoir along coordinate `k` lies at the upper face `i_k = n_k`
  (`(x k).1 = dims k - 1`) while `i_k = 1` (`(x k).1 = 0`) is reflecting. Consequently, each
  coordinate factor of `ψ` has the reversed sine profile
  `sin(π (dims k - (x k).1) / (2 dims k + 1))` (`perronVec_semiOpenBoxNetwork`, matching
  `i_k ↦ n_k + 1 - i_k`), whereas the unreversed formula `sin(π ((x k).1 + 1) / (2 dims k + 1))` on
  `line 360` is the Perron eigenvector of `lowerSemiOpenBoxNetwork` with reservoirs at `i_k = 1`
  (`perronVec_lowerSemiOpenBoxNetwork`) and fails the eigenvalue equation on `semiOpenSegment1D 2`
  (`neg_laplaceMatrix_semiOpenSegment1D_two_mulVec_unreversed_ne`). Both orientations have identical
  `spectralParam` and `⟨ψ, 1⟩²`.
-/

public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix
open Finset SimpleGraph

/-! ### 1. Indexed Cartesian products of reservoir networks (`\label{tensor}`) -/

section ProductBoxNetwork

/-- Coordinate splitting bijection `(∀ k : Fin (d + 1), V k) ≃ V 0 × (∀ i : Fin d, V i.succ)`. -/
def finPiSplitEquiv {d : ℕ} (V : Fin (d + 1) → Type*) :
    (∀ k : Fin (d + 1), V k) ≃ V 0 × (∀ i : Fin d, V i.succ) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext (Fin.cons_zero p.1 p.2) (Fin.tail_cons p.1 p.2)

/-- Definitional expansion of `finPiSplitEquiv`. -/
theorem finPiSplitEquiv_def {d : ℕ} (V : Fin (d + 1) → Type*) :
    finPiSplitEquiv V =
      ⟨fun x ↦ (x 0, Fin.tail x), fun p ↦ Fin.cons p.1 p.2,
        fun x ↦ Fin.cons_self_tail x,
        fun p ↦ Prod.ext (Fin.cons_zero p.1 p.2) (Fin.tail_cons p.1 p.2)⟩ := by rfl

/-- Evaluation formula for `finPiSplitEquiv`. -/
@[simp, grind =]
theorem finPiSplitEquiv_apply {d : ℕ} {V : Fin (d + 1) → Type*} (x : ∀ k : Fin (d + 1), V k) :
    finPiSplitEquiv V x = (x 0, Fin.tail x) := by rfl

private lemma ite_congr_cond {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = if Q then a else b := by
  by_cases hp : P
  · have hq := h.mp hp; simp only [hp, hq, ↓reduceIte]
  · have hq := mt h.mpr hp; simp only [hp, hq, ↓reduceIte]

/-- Finite indexed Cartesian product of conductance networks with reservoirs `G k` on
`∀ k : Fin d, V k`, with axis-parallel conductances and additive external reservoir rates. -/
def productBoxNetwork {d : ℕ} {V : Fin d → Type*} [∀ k, DecidableEq (V k)]
    (G : ∀ k : Fin d, ReservoirNetwork (V k)) : ReservoirNetwork (∀ k : Fin d, V k) where
  c x y := ∑ k : Fin d, if (∀ j : Fin d, j ≠ k → x j = y j) then (G k).c (x k) (y k) else 0
  κ x := ∑ k : Fin d, (G k).κ (x k)
  c_symm x y := Finset.sum_congr rfl fun k _ ↦ by
    rw [(G k).c_symm (x k) (y k)]
    exact ite_congr_cond ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩ _ _
  c_nonneg x y := Finset.sum_nonneg fun k _ ↦ by
    split_ifs; exacts [(G k).c_nonneg (x k) (y k), le_rfl]
  κ_nonneg x := Finset.sum_nonneg fun k _ ↦ (G k).κ_nonneg (x k)

/-- Definitional expansion of `productBoxNetwork`. -/
theorem productBoxNetwork_def {d : ℕ} {V : Fin d → Type*} [∀ k, DecidableEq (V k)]
    (G : ∀ k : Fin d, ReservoirNetwork (V k)) :
    productBoxNetwork G =
      { c := fun x y ↦
          ∑ k : Fin d, if (∀ j : Fin d, j ≠ k → x j = y j) then (G k).c (x k) (y k) else 0
        κ := fun x ↦ ∑ k : Fin d, (G k).κ (x k)
        c_symm := fun x y ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [(G k).c_symm (x k) (y k)]
          exact ite_congr_cond ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩ _ _
        c_nonneg := fun x y ↦ Finset.sum_nonneg fun k _ ↦ by
          split_ifs; exacts [(G k).c_nonneg (x k) (y k), le_rfl]
        κ_nonneg := fun x ↦ Finset.sum_nonneg fun k _ ↦ (G k).κ_nonneg (x k) } := by rfl

/-- Conductance evaluation formula for `productBoxNetwork G`. -/
@[simp, grind =]
theorem productBoxNetwork_c {d : ℕ} {V : Fin d → Type*} [∀ k, DecidableEq (V k)]
    (G : ∀ k : Fin d, ReservoirNetwork (V k)) (x y : ∀ k : Fin d, V k) :
    (productBoxNetwork G).c x y =
      ∑ k : Fin d, if (∀ j : Fin d, j ≠ k → x j = y j) then (G k).c (x k) (y k) else 0 := by rfl

/-- External reservoir rate evaluation formula for `productBoxNetwork G`. -/
@[simp, grind =]
theorem productBoxNetwork_κ {d : ℕ} {V : Fin d → Type*} [∀ k, DecidableEq (V k)]
    (G : ∀ k : Fin d, ReservoirNetwork (V k)) (x : ∀ k : Fin d, V k) :
    (productBoxNetwork G).κ x = ∑ k : Fin d, (G k).κ (x k) := by rfl

/-- Coordinatewise reindexing compatibility for `productBoxNetwork`. -/
theorem productBoxNetwork_comapEquiv {d : ℕ} {V₁ V₂ : Fin d → Type*}
    [∀ k, DecidableEq (V₁ k)] [∀ k, DecidableEq (V₂ k)]
    (e : ∀ k : Fin d, V₁ k ≃ V₂ k) (G : ∀ k : Fin d, ReservoirNetwork (V₂ k)) :
    productBoxNetwork (fun k ↦ (G k).comapEquiv (e k)) =
      (productBoxNetwork G).comapEquiv (Equiv.piCongrRight e) := by
  ext x y
  · simp only [productBoxNetwork_c, ReservoirNetwork.comapEquiv_c, Equiv.piCongrRight_apply,
      Pi.map_apply]
    refine Finset.sum_congr rfl fun k _ ↦
      ite_congr_cond (forall_congr' fun j ↦ imp_congr_right fun _ ↦ ((e j).injective.eq_iff).symm)
        _ _
  · simp only [productBoxNetwork_κ, ReservoirNetwork.comapEquiv_κ, Equiv.piCongrRight_apply,
      Pi.map_apply]

/-- Recursive Cartesian-product decomposition of `productBoxNetwork` on `Fin (d + 1)`. -/
theorem productBoxNetwork_succ_eq_comapEquiv_prod {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ k, DecidableEq (V k)] (G : ∀ k : Fin (d + 1), ReservoirNetwork (V k)) :
    productBoxNetwork G =
      ((G 0).prod (productBoxNetwork (Fin.tail G))).comapEquiv (finPiSplitEquiv V) := by
  ext x y
  · rw [productBoxNetwork_c, Fin.sum_univ_succ, ReservoirNetwork.comapEquiv_c,
      ReservoirNetwork.prod_c, finPiSplitEquiv_apply, finPiSplitEquiv_apply, productBoxNetwork_c]
    have h0_iff : (∀ j : Fin (d + 1), j ≠ 0 → x j = y j) ↔ Fin.tail x = Fin.tail y := by
      refine ⟨fun h ↦ funext fun i ↦ h i.succ (Fin.succ_ne_zero i), fun h j hj ↦ ?_⟩
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ i => exact congrFun h i
    congr 1
    · exact ite_congr_cond h0_iff _ _
    · by_cases hx0 : x 0 = y 0
      · simp only [hx0, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_iff : (∀ j : Fin (d + 1), j ≠ i.succ → x j = y j) ↔
            (∀ j' : Fin d, j' ≠ i → Fin.tail x j' = Fin.tail y j') := by
          refine ⟨fun h j' hj' ↦ h j'.succ (fun heq ↦ hj' (Fin.succ_inj.mp heq)),
            fun h j hj ↦ ?_⟩
          cases j using Fin.cases with
          | zero => exact hx0
          | succ j' => exact h j' fun heq ↦ hj (congrArg Fin.succ heq)
        exact ite_congr_cond hi_iff _ _
      · simp only [hx0, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hall
        · exact (hx0 (hall 0 (Fin.succ_ne_zero i).symm)).elim
        · rfl
  · rw [productBoxNetwork_κ, Fin.sum_univ_succ, ReservoirNetwork.comapEquiv_κ,
      ReservoirNetwork.prod_κ, finPiSplitEquiv_apply, productBoxNetwork_κ]
    rfl

/-- **Kronecker-sum Laplace decomposition (`\label{tensor}`)** for `productBoxNetwork` on
`Fin (d + 1)`. -/
theorem laplaceMatrix_productBoxNetwork_succ {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (G : ∀ k : Fin (d + 1), ReservoirNetwork (V k)) :
    (productBoxNetwork G).laplaceMatrix =
      (Matrix.kroneckerSum (G 0).laplaceMatrix
        (productBoxNetwork (Fin.tail G)).laplaceMatrix).submatrix
        (finPiSplitEquiv V) (finPiSplitEquiv V) := by
  rw [productBoxNetwork_succ_eq_comapEquiv_prod, ReservoirNetwork.laplaceMatrix_comapEquiv,
    ReservoirNetwork.laplaceMatrix_prod]

/-- `productBoxNetwork G` is loopless whenever every factor `G k` is loopless. -/
theorem isLoopless_productBoxNetwork {d : ℕ} {V : Fin d → Type*} [∀ k, DecidableEq (V k)]
    {G : ∀ k : Fin d, ReservoirNetwork (V k)} (hG : ∀ k, (G k).IsLoopless) :
    (productBoxNetwork G).IsLoopless := fun x ↦ by
  simp [productBoxNetwork_c, fun k ↦ hG k (x k)]

/-- Adjacency in `productBoxNetwork G`: two vertices are adjacent iff they are adjacent in one
coordinate and equal in all other coordinates. -/
theorem productBoxNetwork_adj_iff {d : ℕ} {V : Fin d → Type*} [∀ k, DecidableEq (V k)]
    (G : ∀ k : Fin d, ReservoirNetwork (V k)) (x y : ∀ k : Fin d, V k) :
    (productBoxNetwork G).Adj x y ↔
      ∃ k : Fin d, (G k).Adj (x k) (y k) ∧ ∀ j : Fin d, j ≠ k → x j = y j := by
  rw [ReservoirNetwork.adj_iff, productBoxNetwork_c]
  refine ⟨fun ⟨hne, hpos⟩ ↦ ?_, fun ⟨k₀, hadj, heq⟩ ↦ ?_⟩
  · by_contra hall
    push Not at hall
    have hzero : (∑ k : Fin d,
        if (∀ j : Fin d, j ≠ k → x j = y j) then (G k).c (x k) (y k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · have hxk : x k ≠ y k := fun hxeq ↦ hne (funext fun j ↦
          if hj : j = k then hj ▸ hxeq else hk j hj)
        have hnadj : ¬ (G k).Adj (x k) (y k) := fun ha ↦ by
          obtain ⟨j, hj, hxj⟩ := hall k ha
          exact hxj (hk j hj)
        exact le_antisymm (le_of_not_gt fun hc ↦ hnadj ⟨hxk, hc⟩) ((G k).c_nonneg _ _)
      · rfl
    linarith
  · refine ⟨fun hxy ↦ hadj.ne (congrFun hxy k₀), ?_⟩
    have hterm : (if ∀ j : Fin d, j ≠ k₀ → x j = y j then (G k₀).c (x k₀) (y k₀) else 0) =
        (G k₀).c (x k₀) (y k₀) := by split_ifs; rfl
    refine lt_of_lt_of_le (hterm ▸ hadj.c_pos) ?_
    exact Finset.single_le_sum
      (f := fun k ↦ if ∀ j : Fin d, j ≠ k → x j = y j then (G k).c (x k) (y k) else 0)
      (fun k _ ↦ by split_ifs; exacts [(G k).c_nonneg _ _, le_rfl]) (Finset.mem_univ k₀)

/-- `productBoxNetwork G` is connected whenever every factor `G k` is connected. -/
theorem isConnected_productBoxNetwork {d : ℕ} {V : Fin d → Type*} [∀ k, DecidableEq (V k)]
    {G : ∀ k : Fin d, ReservoirNetwork (V k)} (hconn : ∀ k, (G k).IsConnected) :
    (productBoxNetwork G).IsConnected := by
  induction d with
  | zero => exact ⟨⟨fun k ↦ k.elim0⟩, fun x y ↦ Subsingleton.elim x y ▸ .refl⟩
  | succ d ih =>
    rw [productBoxNetwork_succ_eq_comapEquiv_prod, ReservoirNetwork.isConnected_comapEquiv_iff]
    exact (hconn 0).prod (ih fun i ↦ hconn i.succ)

/-- `productBoxNetwork G` has nonempty boundary whenever every coordinate type is nonempty and at
least one factor has nonempty boundary. -/
theorem hasNonemptyBoundary_productBoxNetwork {d : ℕ} {V : Fin d → Type*}
    [∀ k, DecidableEq (V k)] {G : ∀ k : Fin d, ReservoirNetwork (V k)}
    (hne : ∀ k, Nonempty (V k)) (hbdy : ∃ k, (G k).HasNonemptyBoundary) :
    (productBoxNetwork G).HasNonemptyBoundary := by
  obtain ⟨k₀, v₀, hv₀⟩ := hbdy
  let x : ∀ k : Fin d, V k := Function.update (fun k ↦ Classical.choice (hne k)) k₀ v₀
  refine ⟨x, ?_⟩
  rw [productBoxNetwork_κ]
  have hx₀ : (G k₀).κ (x k₀) = (G k₀).κ v₀ := by simp [x]
  refine lt_of_lt_of_le (hx₀.symm ▸ hv₀) ?_
  exact Finset.single_le_sum (f := fun k ↦ (G k).κ (x k))
    (fun k _ ↦ (G k).κ_nonneg (x k)) (Finset.mem_univ k₀)

/-- **Additivity of `spectralParam` on `productBoxNetwork`** of connected networks. -/
theorem spectralParam_productBoxNetwork {d : ℕ} {V : Fin d → Type*}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    {G : ∀ k : Fin d, ReservoirNetwork (V k)} (hconn : ∀ k, (G k).IsConnected) :
    (productBoxNetwork G).spectralParam = ∑ k : Fin d, (G k).spectralParam := by
  induction d with
  | zero =>
    let w : (∀ k : Fin 0, V k) → ℝ := fun _ ↦ 1
    have hw_ne : w ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (fun k ↦ k.elim0))
    have hnn : ∀ x, 0 ≤ w x := fun _ ↦ zero_le_one
    have heig : (-(productBoxNetwork G).laplaceMatrix) *ᵥ w = (0 : ℝ) • w := by
      ext x
      rw [Matrix.neg_mulVec, Pi.neg_apply, (productBoxNetwork G).laplaceMatrix_mulVec_apply]
      simp [w]
    simpa using ((productBoxNetwork G).eq_spectralParam_of_neg_laplaceMatrix_mulVec
      (isConnected_productBoxNetwork hconn) hw_ne (Or.inl hnn) heig).symm
  | succ d ih =>
    have htail : (productBoxNetwork (Fin.tail G)).IsConnected :=
      isConnected_productBoxNetwork fun i ↦ hconn i.succ
    rw [productBoxNetwork_succ_eq_comapEquiv_prod,
      ReservoirNetwork.spectralParam_comapEquiv _ ((hconn 0).prod htail),
      ReservoirNetwork.spectralParam_prod (hconn 0) htail,
      ih (G := Fin.tail G) (fun i ↦ hconn i.succ), Fin.sum_univ_succ]
    rfl

/-- **Multiplicativity of `perronVec` on `productBoxNetwork`** of connected networks. -/
theorem perronVec_productBoxNetwork {d : ℕ} {V : Fin d → Type*}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    {G : ∀ k : Fin d, ReservoirNetwork (V k)} (hconn : ∀ k, (G k).IsConnected)
    (x : ∀ k : Fin d, V k) :
    (productBoxNetwork G).perronVec x = ∏ k : Fin d, (G k).perronVec (x k) := by
  induction d with
  | zero =>
    let w : (∀ k : Fin 0, V k) → ℝ := fun _ ↦ 1
    have hnn : ∀ y, 0 ≤ w y := fun _ ↦ zero_le_one
    have hnorm : w ⬝ᵥ w = 1 := by simp [w, dotProduct]
    have heig : (-(productBoxNetwork G).laplaceMatrix) *ᵥ w = (0 : ℝ) • w := by
      ext y
      rw [Matrix.neg_mulVec, Pi.neg_apply, (productBoxNetwork G).laplaceMatrix_mulVec_apply]
      simp [w]
    have hvec := ((productBoxNetwork G).eq_perronVec_of_neg_laplaceMatrix_mulVec
      (isConnected_productBoxNetwork hconn) hnn hnorm heig).symm
    simpa [w] using congrFun hvec x
  | succ d ih =>
    have htail : (productBoxNetwork (Fin.tail G)).IsConnected :=
      isConnected_productBoxNetwork fun i ↦ hconn i.succ
    rw [productBoxNetwork_succ_eq_comapEquiv_prod,
      ReservoirNetwork.perronVec_comapEquiv_apply _ ((hconn 0).prod htail),
      ReservoirNetwork.perronVec_prod (hconn 0) htail, Fin.prod_univ_succ, finPiSplitEquiv_apply,
      ih (G := Fin.tail G) (fun i ↦ hconn i.succ)]
    rfl

/-- Multiplicativity of `perronVec ⬝ᵥ 1` on `productBoxNetwork` of connected networks. -/
theorem perronVec_productBoxNetwork_dotProduct_one {d : ℕ} {V : Fin d → Type*}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    {G : ∀ k : Fin d, ReservoirNetwork (V k)} (hconn : ∀ k, (G k).IsConnected) :
    (productBoxNetwork G).perronVec ⬝ᵥ (1 : (∀ k : Fin d, V k) → ℝ) =
      ∏ k : Fin d, ((G k).perronVec ⬝ᵥ (1 : V k → ℝ)) := by
  simp only [dotProduct, Pi.one_apply, mul_one, perronVec_productBoxNetwork hconn]
  exact (Fintype.prod_sum fun k i ↦ (G k).perronVec i).symm

end ProductBoxNetwork

/-! ### 2. Ambient lattice graphs and induced-box bridges (`\label{sec:ex}`) -/

section LatticeBoxes

/-- Finite indexed Cartesian box product of simple graphs `Γ k` on `∀ k : Fin d, W k`. -/
def boxGraph {d : ℕ} {W : Fin d → Type*}
    (Γ : ∀ k : Fin d, SimpleGraph (W k)) : SimpleGraph (∀ k : Fin d, W k) where
  Adj x y := ∃ k : Fin d, (Γ k).Adj (x k) (y k) ∧ ∀ j : Fin d, j ≠ k → x j = y j
  symm := ⟨fun _ _ ⟨k, hadj, heq⟩ ↦ ⟨k, hadj.symm, fun j hj ↦ (heq j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨k, hadj, _⟩ ↦ (Γ k).loopless.irrefl _ hadj⟩

/-- Adjacency characterization for `boxGraph Γ`. -/
@[simp, grind =]
theorem boxGraph_adj_iff {d : ℕ} {W : Fin d → Type*}
    (Γ : ∀ k : Fin d, SimpleGraph (W k)) (x y : ∀ k : Fin d, W k) :
    (boxGraph Γ).Adj x y ↔
      ∃ k : Fin d, (Γ k).Adj (x k) (y k) ∧ ∀ j : Fin d, j ≠ k → x j = y j := Iff.rfl

/-- Decidable adjacency instance for `boxGraph Γ`. -/
instance instDecidableRelBoxGraphAdj {d : ℕ} {W : Fin d → Type*} [∀ k, DecidableEq (W k)]
    (Γ : ∀ k : Fin d, SimpleGraph (W k)) [∀ k, DecidableRel (Γ k).Adj] :
    DecidableRel (boxGraph Γ).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (∃ k : Fin d, (Γ k).Adj (x k) (y k) ∧ ∀ j : Fin d, j ≠ k → x j = y j))

/-- Explicit neighbor finset of `x` in `boxGraph Γ`. -/
def boxGraphNeighbors {d : ℕ} {W : Fin d → Type*} [∀ k, DecidableEq (W k)]
    (Γ : ∀ k : Fin d, SimpleGraph (W k)) [∀ k (w : W k), Fintype ((Γ k).neighborSet w)]
    (x : ∀ k : Fin d, W k) : Finset (∀ k : Fin d, W k) :=
  Finset.univ.biUnion fun k : Fin d ↦ ((Γ k).neighborFinset (x k)).image (Function.update x k)

/-- Definitional expansion of `boxGraphNeighbors`. -/
theorem boxGraphNeighbors_def {d : ℕ} {W : Fin d → Type*} [∀ k, DecidableEq (W k)]
    (Γ : ∀ k : Fin d, SimpleGraph (W k)) [∀ k (w : W k), Fintype ((Γ k).neighborSet w)]
    (x : ∀ k : Fin d, W k) :
    boxGraphNeighbors Γ x =
      Finset.univ.biUnion fun k : Fin d ↦
        ((Γ k).neighborFinset (x k)).image (Function.update x k) := by rfl

private lemma mem_boxGraphNeighbors_iff {d : ℕ} {W : Fin d → Type*} [∀ k, DecidableEq (W k)]
    (Γ : ∀ k : Fin d, SimpleGraph (W k)) [∀ k (w : W k), Fintype ((Γ k).neighborSet w)]
    (x y : ∀ k : Fin d, W k) :
    y ∈ boxGraphNeighbors Γ x ↔ (boxGraph Γ).Adj x y := by
  rw [boxGraphNeighbors_def, Finset.mem_biUnion]
  refine ⟨fun ⟨k, _, hy⟩ ↦ ?_, fun ⟨k, hadj, heq⟩ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    rw [SimpleGraph.mem_neighborFinset] at hu
    refine ⟨k, by simpa using hu, fun j hj ↦ ?_⟩
    rw [Function.update_of_ne hj]
  · refine ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨y k,
      by rwa [SimpleGraph.mem_neighborFinset], ?_⟩⟩
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · rw [Function.update_of_ne hj, heq j hj]

/-- Local finiteness instance for `boxGraph Γ`. -/
instance instFintypeBoxGraphNeighborSet {d : ℕ} {W : Fin d → Type*} [∀ k, DecidableEq (W k)]
    (Γ : ∀ k : Fin d, SimpleGraph (W k)) [∀ k (w : W k), Fintype ((Γ k).neighborSet w)]
    (x : ∀ k : Fin d, W k) : Fintype ((boxGraph Γ).neighborSet x) :=
  Fintype.ofFinset (boxGraphNeighbors Γ x) fun y ↦ by
    rw [SimpleGraph.mem_neighborSet, ← mem_boxGraphNeighbors_iff]

/-- Characterization of `(boxGraph Γ).neighborFinset x`. -/
@[simp, grind =]
theorem neighborFinset_boxGraph {d : ℕ} {W : Fin d → Type*} [∀ k, DecidableEq (W k)]
    (Γ : ∀ k : Fin d, SimpleGraph (W k)) [∀ k (w : W k), Fintype ((Γ k).neighborSet w)]
    (x : ∀ k : Fin d, W k) :
    (boxGraph Γ).neighborFinset x = boxGraphNeighbors Γ x := by
  ext y; rw [SimpleGraph.mem_neighborFinset, ← mem_boxGraphNeighbors_iff]

/-- Canonical bijection between `∀ k : Fin d, S k` and `Fintype.piFinset S`. -/
def piSubtypeEquiv {d : ℕ} {W : Fin d → Type*}
    (S : ∀ k : Fin d, Finset (W k)) :
    (∀ k : Fin d, S k) ≃ Fintype.piFinset S where
  toFun x := ⟨fun k ↦ (x k).1, Fintype.mem_piFinset.mpr fun k ↦ (x k).2⟩
  invFun y := fun k ↦ ⟨y.1 k, Fintype.mem_piFinset.mp y.2 k⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- Definitional expansion of `piSubtypeEquiv`. -/
theorem piSubtypeEquiv_def {d : ℕ} {W : Fin d → Type*}
    (S : ∀ k : Fin d, Finset (W k)) :
    piSubtypeEquiv S =
      ⟨fun x ↦ ⟨fun k ↦ (x k).1, Fintype.mem_piFinset.mpr fun k ↦ (x k).2⟩,
        fun y k ↦ ⟨y.1 k, Fintype.mem_piFinset.mp y.2 k⟩,
        fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩ := by rfl

/-- Underlying coordinate evaluation of `piSubtypeEquiv S x`. -/
@[simp, grind =]
theorem coe_piSubtypeEquiv {d : ℕ} {W : Fin d → Type*}
    (S : ∀ k : Fin d, Finset (W k)) (x : ∀ k : Fin d, S k) (k : Fin d) :
    ((piSubtypeEquiv S x : Fintype.piFinset S) : ∀ j : Fin d, W j) k = (x k).1 := by rfl

/-- **Product induced-network theorem**: the network induced by `Fintype.piFinset S` inside
`boxGraph Γ` coincides (via `piSubtypeEquiv S`) with `productBoxNetwork` of the coordinatewise
induced networks `inducedReservoirNetwork (Γ k) (S k)`. -/
theorem inducedReservoirNetwork_boxGraph_eq {d : ℕ} {W : Fin d → Type*} [∀ k, DecidableEq (W k)]
    (Γ : ∀ k : Fin d, SimpleGraph (W k))
    [∀ k (w : W k), Fintype ((Γ k).neighborSet w)] (S : ∀ k : Fin d, Finset (W k)) :
    (inducedReservoirNetwork (boxGraph Γ) (Fintype.piFinset S)).comapEquiv (piSubtypeEquiv S) =
      productBoxNetwork (fun k ↦ inducedReservoirNetwork (Γ k) (S k)) := by
  classical
  let _ : ∀ k, DecidableRel (Γ k).Adj := fun _ _ _ ↦ Classical.propDecidable _
  ext x y
  · simp only [ReservoirNetwork.comapEquiv_c, inducedReservoirNetwork_c, productBoxNetwork_c,
      boxGraph_adj_iff, coe_piSubtypeEquiv]
    by_cases hadj : ∃ k : Fin d, (Γ k).Adj (x k).1 (y k).1 ∧ ∀ j : Fin d, j ≠ k → (x j).1 = (y j).1
    · simp only [hadj, ↓reduceIte]
      obtain ⟨k₀, hk₀, heq⟩ := hadj
      have hne₀ : x k₀ ≠ y k₀ := fun h ↦ (Γ k₀).ne_of_adj hk₀ (congrArg Subtype.val h)
      have heq_sub : ∀ j : Fin d, j ≠ k₀ → x j = y j := fun j hj ↦ Subtype.ext (heq j hj)
      rw [Finset.sum_eq_single k₀]
      · split_ifs; rfl
      · intro k _ hk_ne
        have hnot : ¬ ∀ j : Fin d, j ≠ k → x j = y j := fun hall ↦ hne₀ (hall k₀ hk_ne.symm)
        split_ifs; rfl
      · exact fun h ↦ (h (Finset.mem_univ k₀)).elim
    · simp only [hadj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with heq hk
      · exact (hadj ⟨k, hk, fun j hj ↦ congrArg Subtype.val (heq j hj)⟩).elim
      · rfl
      · rfl
  · simp only [ReservoirNetwork.comapEquiv_κ, inducedReservoirNetwork_κ, productBoxNetwork_κ,
      neighborFinset_boxGraph, boxGraphNeighbors_def]
    set x₀ : ∀ k : Fin d, W k := (piSubtypeEquiv S x).1
    have hx₀_mem (j : Fin d) : x₀ j ∈ S j := (x j).2
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [Finset.filter_image,
        Finset.card_image_of_injective _ (Function.update_injective x₀ k)]
      congr 1; ext u
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine and_congr_right fun _ ↦ ⟨fun hnot huS ↦ hnot fun j ↦ ?_, fun huS hall ↦ huS ?_⟩
      · by_cases hj : j = k
        · subst hj; simpa using huS
        · rw [Function.update_of_ne hj]; exact hx₀_mem j
      · simpa using hall k
    · intro k₁ _ k₂ _ hk_ne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_filter _ hw₁)
      obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_filter _ hw₂)
      rw [SimpleGraph.mem_neighborFinset] at hu₁
      have hval := congrFun heq k₁
      rw [Function.update_of_ne hk_ne, Function.update_self] at hval
      exact (Γ k₁).ne_of_adj hu₁ hval

/-- Nearest-neighbor integer lattice graph `ℤ^d` on `Fin d → ℤ`. -/
@[expose] def intLatticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) :=
  boxGraph fun _ : Fin d ↦ intLineGraph

/-- Definitional expansion of `intLatticeGraph`. -/
theorem intLatticeGraph_def (d : ℕ) :
    intLatticeGraph d = boxGraph fun _ : Fin d ↦ intLineGraph := by rfl

/-- Nearest-neighbor positive-integer orthant graph `ℕ+^d` (`{1, 2, ...}^d`) on `Fin d → ℕ+`. -/
@[expose] def posNatLatticeGraph (d : ℕ) : SimpleGraph (Fin d → ℕ+) :=
  boxGraph fun _ : Fin d ↦ posNatLineGraph

/-- Definitional expansion of `posNatLatticeGraph`. -/
theorem posNatLatticeGraph_def (d : ℕ) :
    posNatLatticeGraph d = boxGraph fun _ : Fin d ↦ posNatLineGraph := by rfl

/-- Decidable adjacency instance for `intLatticeGraph d`. -/
instance instDecidableRelIntLatticeGraphAdj (d : ℕ) : DecidableRel (intLatticeGraph d).Adj :=
  inferInstanceAs (DecidableRel (boxGraph fun _ : Fin d ↦ intLineGraph).Adj)

/-- Local finiteness instance for `intLatticeGraph d`. -/
instance instFintypeIntLatticeGraphNeighborSet (d : ℕ) (x : Fin d → ℤ) :
    Fintype ((intLatticeGraph d).neighborSet x) :=
  inferInstanceAs (Fintype ((boxGraph fun _ : Fin d ↦ intLineGraph).neighborSet x))

/-- Decidable adjacency instance for `posNatLatticeGraph d`. -/
instance instDecidableRelPosNatLatticeGraphAdj (d : ℕ) : DecidableRel (posNatLatticeGraph d).Adj :=
  inferInstanceAs (DecidableRel (boxGraph fun _ : Fin d ↦ posNatLineGraph).Adj)

/-- Local finiteness instance for `posNatLatticeGraph d`. -/
instance instFintypePosNatLatticeGraphNeighborSet (d : ℕ) (x : Fin d → ℕ+) :
    Fintype ((posNatLatticeGraph d).neighborSet x) :=
  inferInstanceAs (Fintype ((boxGraph fun _ : Fin d ↦ posNatLineGraph).neighborSet x))

private lemma sum_eq_one_nat_iff {d : ℕ} (a : Fin d → ℕ) :
    (∑ k : Fin d, a k) = 1 ↔ ∃ k : Fin d, a k = 1 ∧ ∀ j : Fin d, j ≠ k → a j = 0 := by
  refine ⟨fun hsum ↦ ?_, fun ⟨k, hk, hall⟩ ↦ ?_⟩
  · have hex : ∃ k : Fin d, a k ≠ 0 := by
      by_contra h0; push Not at h0
      have := Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ h0 k
      omega
    obtain ⟨k₀, hk₀⟩ := hex
    have herase : ∑ j ∈ Finset.univ.erase k₀, a j = 0 := by
      have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ k₀)
      omega
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp herase
    have hk1 : a k₀ = 1 := by
      have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ k₀)
      omega
    exact ⟨k₀, hk1, fun j hj ↦ hall0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ hall j hj) (fun h ↦ (h (Finset.mem_univ k)).elim), hk]

/-- `ℓ¹`-distance characterization of adjacency in `intLatticeGraph d`:
`(intLatticeGraph d).Adj x y ↔ ∑ k, (x k - y k).natAbs = 1`. -/
theorem intLatticeGraph_adj_iff_sum_natAbs (d : ℕ) (x y : Fin d → ℤ) :
    (intLatticeGraph d).Adj x y ↔ (∑ k : Fin d, (x k - y k).natAbs) = 1 := by
  rw [intLatticeGraph_def, boxGraph_adj_iff, sum_eq_one_nat_iff]
  exact exists_congr fun k ↦ and_congr (intLineGraph_adj_iff (x k) (y k))
    (forall_congr' fun j ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by simp [h], fun h ↦ sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)⟩)

/-- `ℓ¹`-distance characterization of adjacency in `posNatLatticeGraph d`:
`(posNatLatticeGraph d).Adj x y ↔ ∑ k, ((x k : ℤ) - (y k : ℤ)).natAbs = 1`. -/
theorem posNatLatticeGraph_adj_iff_sum_natAbs (d : ℕ) (x y : Fin d → ℕ+) :
    (posNatLatticeGraph d).Adj x y ↔ (∑ k : Fin d, ((x k : ℤ) - (y k : ℤ)).natAbs) = 1 := by
  rw [posNatLatticeGraph_def, boxGraph_adj_iff, sum_eq_one_nat_iff]
  exact exists_congr fun k ↦ and_congr (posNatLineGraph_adj_iff (x k) (y k))
    (forall_congr' fun j ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by simp [h],
        fun h ↦ PNat.coe_inj.mp (Int.ofNat.inj (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h)))⟩)

/-- Hybrid `d`-dimensional discrete box network of side lengths `dims : Fin d → ℕ`, with open
boundaries in directions `k` satisfying `openAxis k = true` and semi-open boundaries (reservoir at
the upper face) in directions satisfying `openAxis k = false`. -/
def hybridBoxNetwork {d : ℕ} (openAxis : Fin d → Bool) (dims : Fin d → ℕ) :
    ReservoirNetwork (∀ k : Fin d, Fin (dims k)) :=
  productBoxNetwork fun k ↦
    if openAxis k then openSegment1D (dims k) else semiOpenSegment1D (dims k)

/-- Definitional expansion of `hybridBoxNetwork`. -/
theorem hybridBoxNetwork_def {d : ℕ} (openAxis : Fin d → Bool) (dims : Fin d → ℕ) :
    hybridBoxNetwork openAxis dims =
      productBoxNetwork fun k ↦
        if openAxis k then openSegment1D (dims k) else semiOpenSegment1D (dims k) := by rfl

/-- Open `d`-dimensional discrete box `[n_1] × ⋯ × [n_d]` with unit conductances and open
boundaries on all `2 d` faces. -/
def openBoxNetwork {d : ℕ} (dims : Fin d → ℕ) :
    ReservoirNetwork (∀ k : Fin d, Fin (dims k)) :=
  productBoxNetwork fun k ↦ openSegment1D (dims k)

/-- Definitional expansion of `openBoxNetwork`. -/
theorem openBoxNetwork_def {d : ℕ} (dims : Fin d → ℕ) :
    openBoxNetwork dims = productBoxNetwork fun k ↦ openSegment1D (dims k) := by rfl

/-- `openBoxNetwork dims` is the all-`true` specialization of `hybridBoxNetwork`. -/
theorem openBoxNetwork_eq_hybridBoxNetwork {d : ℕ} (dims : Fin d → ℕ) :
    openBoxNetwork dims = hybridBoxNetwork (fun _ ↦ true) dims := by rfl

/-- Semi-open `d`-dimensional discrete box `[n_1] × ⋯ × [n_d]` (induced inside `{1, 2, ...}^d`),
reflecting on the lower faces `(x k).1 = 0` and open to reservoirs on the upper faces
`(x k).1 + 1 = dims k`. -/
def semiOpenBoxNetwork {d : ℕ} (dims : Fin d → ℕ) :
    ReservoirNetwork (∀ k : Fin d, Fin (dims k)) :=
  productBoxNetwork fun k ↦ semiOpenSegment1D (dims k)

/-- Definitional expansion of `semiOpenBoxNetwork`. -/
theorem semiOpenBoxNetwork_def {d : ℕ} (dims : Fin d → ℕ) :
    semiOpenBoxNetwork dims = productBoxNetwork fun k ↦ semiOpenSegment1D (dims k) := by rfl

/-- `semiOpenBoxNetwork dims` is the all-`false` specialization of `hybridBoxNetwork`. -/
theorem semiOpenBoxNetwork_eq_hybridBoxNetwork {d : ℕ} (dims : Fin d → ℕ) :
    semiOpenBoxNetwork dims = hybridBoxNetwork (fun _ ↦ false) dims := by rfl

/-- Lower-semi-open `d`-dimensional box with reservoirs at `(x k).1 = 0` and reflecting upper
faces `(x k).1 + 1 = dims k`. -/
def lowerSemiOpenBoxNetwork {d : ℕ} (dims : Fin d → ℕ) :
    ReservoirNetwork (∀ k : Fin d, Fin (dims k)) :=
  productBoxNetwork fun k ↦ lowerSemiOpenSegment1D (dims k)

/-- Definitional expansion of `lowerSemiOpenBoxNetwork`. -/
theorem lowerSemiOpenBoxNetwork_def {d : ℕ} (dims : Fin d → ℕ) :
    lowerSemiOpenBoxNetwork dims =
      productBoxNetwork fun k ↦ lowerSemiOpenSegment1D (dims k) := by rfl

private lemma comapEquiv_comapEquiv {V₁ V₂ V₃ : Type*} (e₁ : V₁ ≃ V₂) (e₂ : V₂ ≃ V₃)
    (G : ReservoirNetwork V₃) :
    (G.comapEquiv e₂).comapEquiv e₁ = G.comapEquiv (e₁.trans e₂) := by
  ext i j <;> simp [ReservoirNetwork.comapEquiv_c, ReservoirNetwork.comapEquiv_κ]

/-- Box finset `∏_{k=1}^d {1, ..., dims k}` in `ℤ^d`. -/
@[expose] def openBoxFinset {d : ℕ} (dims : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k ↦ Finset.Icc (1 : ℤ) (dims k)

/-- Definitional expansion of `openBoxFinset`. -/
theorem openBoxFinset_def {d : ℕ} (dims : Fin d → ℕ) :
    openBoxFinset dims = Fintype.piFinset fun k ↦ Finset.Icc (1 : ℤ) (dims k) := by rfl

/-- Coordinate bijection `(∀ k, Fin (dims k)) ≃ openBoxFinset dims` (`x k ↦ (x k).1 + 1`). -/
@[expose] def openBoxIccEquiv {d : ℕ} (dims : Fin d → ℕ) :
    (∀ k : Fin d, Fin (dims k)) ≃ openBoxFinset dims :=
  (Equiv.piCongrRight fun k ↦ openSegmentIccEquiv (dims k)).trans
    (piSubtypeEquiv fun k ↦ Finset.Icc (1 : ℤ) (dims k))

/-- Definitional expansion of `openBoxIccEquiv`. -/
theorem openBoxIccEquiv_def {d : ℕ} (dims : Fin d → ℕ) :
    openBoxIccEquiv dims =
      (Equiv.piCongrRight fun k ↦ openSegmentIccEquiv (dims k)).trans
        (piSubtypeEquiv fun k ↦ Finset.Icc (1 : ℤ) (dims k)) := by rfl

/-- **Induced-lattice bridge for `openBoxNetwork`**: `openBoxNetwork dims` coincides with the
network induced by `[n_1] × ⋯ × [n_d]` inside `intLatticeGraph d` (`ℤ^d`). -/
theorem openBoxNetwork_eq_comapEquiv_induced {d : ℕ} (dims : Fin d → ℕ) :
    openBoxNetwork dims =
      (inducedReservoirNetwork (intLatticeGraph d) (openBoxFinset dims)).comapEquiv
        (openBoxIccEquiv dims) := by
  have h1 : openBoxNetwork dims =
      productBoxNetwork fun k ↦
        (inducedReservoirNetwork intLineGraph (Finset.Icc (1 : ℤ) (dims k))).comapEquiv
          (openSegmentIccEquiv (dims k)) := by
    rw [openBoxNetwork_def]
    exact congrArg productBoxNetwork (funext fun k ↦ openSegment1D_eq_comapEquiv_induced (dims k))
  rw [h1, productBoxNetwork_comapEquiv, ← inducedReservoirNetwork_boxGraph_eq,
    comapEquiv_comapEquiv]
  rfl

/-- Box finset `∏_{k=1}^d {1, ..., dims k}` in `ℕ+^d`. -/
@[expose] def semiOpenBoxFinset {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    Finset (Fin d → ℕ+) :=
  Fintype.piFinset fun k ↦ Finset.Icc (1 : ℕ+) ⟨dims k, hdims k⟩

/-- Definitional expansion of `semiOpenBoxFinset`. -/
theorem semiOpenBoxFinset_def {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    semiOpenBoxFinset hdims =
      Fintype.piFinset fun k ↦ Finset.Icc (1 : ℕ+) ⟨dims k, hdims k⟩ := by rfl

/-- Coordinate bijection `(∀ k, Fin (dims k)) ≃ semiOpenBoxFinset hdims` (`x k ↦ (x k).1 + 1`). -/
@[expose] def semiOpenBoxIccEquiv {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    (∀ k : Fin d, Fin (dims k)) ≃ semiOpenBoxFinset hdims :=
  (Equiv.piCongrRight fun k ↦ semiOpenSegmentIccEquiv (hdims k)).trans
    (piSubtypeEquiv fun k ↦ Finset.Icc (1 : ℕ+) ⟨dims k, hdims k⟩)

/-- Definitional expansion of `semiOpenBoxIccEquiv`. -/
theorem semiOpenBoxIccEquiv_def {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    semiOpenBoxIccEquiv hdims =
      (Equiv.piCongrRight fun k ↦ semiOpenSegmentIccEquiv (hdims k)).trans
        (piSubtypeEquiv fun k ↦ Finset.Icc (1 : ℕ+) ⟨dims k, hdims k⟩) := by rfl

/-- **Induced-lattice bridge for `semiOpenBoxNetwork`**: when `∀ k, 0 < dims k`,
`semiOpenBoxNetwork dims` coincides with the network induced by `[n_1] × ⋯ × [n_d]` inside
`posNatLatticeGraph d` (`{1, 2, ...}^d`). -/
theorem semiOpenBoxNetwork_eq_comapEquiv_induced {d : ℕ} {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) :
    semiOpenBoxNetwork dims =
      (inducedReservoirNetwork (posNatLatticeGraph d) (semiOpenBoxFinset hdims)).comapEquiv
        (semiOpenBoxIccEquiv hdims) := by
  have h1 : semiOpenBoxNetwork dims =
      productBoxNetwork fun k ↦
        (inducedReservoirNetwork posNatLineGraph
          (Finset.Icc (1 : ℕ+) ⟨dims k, hdims k⟩)).comapEquiv
          (semiOpenSegmentIccEquiv (hdims k)) := by
    rw [semiOpenBoxNetwork_def]
    exact congrArg productBoxNetwork
      (funext fun k ↦ semiOpenSegment1D_eq_comapEquiv_induced (hdims k))
  rw [h1, productBoxNetwork_comapEquiv, ← inducedReservoirNetwork_boxGraph_eq,
    comapEquiv_comapEquiv]
  rfl

end LatticeBoxes

/-! ### 3. Exact `(λ, ψ)` formulas and universal Perron balance (`\label{co:ex}`) -/

section BoxSpectrum

/-- `hybridBoxNetwork openAxis dims` is loopless for all `openAxis` and `dims`. -/
theorem isLoopless_hybridBoxNetwork {d : ℕ} (openAxis : Fin d → Bool) (dims : Fin d → ℕ) :
    (hybridBoxNetwork openAxis dims).IsLoopless :=
  isLoopless_productBoxNetwork fun k ↦ by
    cases openAxis k
    · exact isLoopless_semiOpenSegment1D (dims k)
    · exact isLoopless_openSegment1D (dims k)

/-- `openBoxNetwork dims` is loopless. -/
theorem isLoopless_openBoxNetwork {d : ℕ} (dims : Fin d → ℕ) :
    (openBoxNetwork dims).IsLoopless :=
  isLoopless_hybridBoxNetwork (fun _ ↦ true) dims

/-- `semiOpenBoxNetwork dims` is loopless. -/
theorem isLoopless_semiOpenBoxNetwork {d : ℕ} (dims : Fin d → ℕ) :
    (semiOpenBoxNetwork dims).IsLoopless :=
  isLoopless_hybridBoxNetwork (fun _ ↦ false) dims

/-- `hybridBoxNetwork openAxis dims` is connected whenever `∀ k, 0 < dims k`. -/
theorem isConnected_hybridBoxNetwork {d : ℕ} (openAxis : Fin d → Bool) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) : (hybridBoxNetwork openAxis dims).IsConnected :=
  isConnected_productBoxNetwork fun k ↦ by
    cases openAxis k
    · exact isConnected_semiOpenSegment1D (hdims k)
    · exact isConnected_openSegment1D (hdims k)

/-- `openBoxNetwork dims` is connected whenever `∀ k, 0 < dims k`. -/
theorem isConnected_openBoxNetwork {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    (openBoxNetwork dims).IsConnected :=
  isConnected_hybridBoxNetwork (fun _ ↦ true) hdims

/-- `semiOpenBoxNetwork dims` is connected whenever `∀ k, 0 < dims k`. -/
theorem isConnected_semiOpenBoxNetwork {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    (semiOpenBoxNetwork dims).IsConnected :=
  isConnected_hybridBoxNetwork (fun _ ↦ false) hdims

/-- `lowerSemiOpenBoxNetwork dims` is connected whenever `∀ k, 0 < dims k`. -/
theorem isConnected_lowerSemiOpenBoxNetwork {d : ℕ} {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) : (lowerSemiOpenBoxNetwork dims).IsConnected :=
  isConnected_productBoxNetwork fun k ↦ isConnected_lowerSemiOpenSegment1D (hdims k)

/-- `hybridBoxNetwork openAxis dims` has nonempty boundary whenever `0 < d` and `∀ k, 0 < dims k`.
-/
theorem hasNonemptyBoundary_hybridBoxNetwork {d : ℕ} (hd : 0 < d) (openAxis : Fin d → Bool)
    {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    (hybridBoxNetwork openAxis dims).HasNonemptyBoundary :=
  hasNonemptyBoundary_productBoxNetwork (fun k ↦ ⟨⟨0, hdims k⟩⟩) ⟨⟨0, hd⟩, by
    cases openAxis ⟨0, hd⟩
    · exact hasNonemptyBoundary_semiOpenSegment1D (hdims ⟨0, hd⟩)
    · exact hasNonemptyBoundary_openSegment1D (hdims ⟨0, hd⟩)⟩

/-- `openBoxNetwork dims` has nonempty boundary whenever `0 < d` and `∀ k, 0 < dims k`. -/
theorem hasNonemptyBoundary_openBoxNetwork {d : ℕ} (hd : 0 < d) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) : (openBoxNetwork dims).HasNonemptyBoundary :=
  hasNonemptyBoundary_hybridBoxNetwork hd (fun _ ↦ true) hdims

/-- `semiOpenBoxNetwork dims` has nonempty boundary whenever `0 < d` and `∀ k, 0 < dims k`. -/
theorem hasNonemptyBoundary_semiOpenBoxNetwork {d : ℕ} (hd : 0 < d) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) : (semiOpenBoxNetwork dims).HasNonemptyBoundary :=
  hasNonemptyBoundary_hybridBoxNetwork hd (fun _ ↦ false) hdims

/-- **Spectral parameter of `hybridBoxNetwork`** (`lines 356, 360, 380`). -/
theorem spectralParam_hybridBoxNetwork {d : ℕ} (openAxis : Fin d → Bool) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) :
    (hybridBoxNetwork openAxis dims).spectralParam =
      ∑ k : Fin d,
        if openAxis k then 2 * (1 - Real.cos (Real.pi / ((dims k : ℝ) + 1)))
        else 2 * (1 - Real.cos (Real.pi / (2 * (dims k : ℝ) + 1))) := by
  rw [hybridBoxNetwork_def, spectralParam_productBoxNetwork fun k ↦ by
    cases openAxis k
    · exact isConnected_semiOpenSegment1D (hdims k)
    · exact isConnected_openSegment1D (hdims k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases openAxis k
  · simp [spectralParam_semiOpenSegment1D (hdims k)]
  · simp [spectralParam_openSegment1D (hdims k)]

/-- **Spectral parameter of `openBoxNetwork` (Corollary 9, `line 356`)**:
`λ = 2 ∑_k (1 - cos(π / (n_k + 1)))`. -/
theorem spectralParam_openBoxNetwork {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    (openBoxNetwork dims).spectralParam =
      2 * ∑ k : Fin d, (1 - Real.cos (Real.pi / ((dims k : ℝ) + 1))) := by
  rw [openBoxNetwork_eq_hybridBoxNetwork, spectralParam_hybridBoxNetwork _ hdims]
  simp only [↓reduceIte, ← Finset.mul_sum]

/-- **Perron eigenvector of `openBoxNetwork` (Corollary 9, `line 356`)**:
`ψ(x) = ∏_k √(2 / (n_k + 1)) sin(π (x_k + 1) / (n_k + 1))`. -/
theorem perronVec_openBoxNetwork {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k)
    (x : ∀ k : Fin d, Fin (dims k)) :
    (openBoxNetwork dims).perronVec x =
      ∏ k : Fin d, Real.sqrt (2 / ((dims k : ℝ) + 1)) *
        Real.sin (Real.pi * (((x k).1 : ℝ) + 1) / ((dims k : ℝ) + 1)) := by
  rw [openBoxNetwork_def, perronVec_productBoxNetwork (fun k ↦ isConnected_openSegment1D (hdims k))]
  exact Finset.prod_congr rfl fun k _ ↦ perronVec_openSegment1D (hdims k) (x k)

/-- **Spectral parameter of `semiOpenBoxNetwork` (Corollary 9, `line 360`)**:
`λ = 2 ∑_k (1 - cos(π / (2 n_k + 1)))`. -/
theorem spectralParam_semiOpenBoxNetwork {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k) :
    (semiOpenBoxNetwork dims).spectralParam =
      2 * ∑ k : Fin d, (1 - Real.cos (Real.pi / (2 * (dims k : ℝ) + 1))) := by
  rw [semiOpenBoxNetwork_eq_hybridBoxNetwork, spectralParam_hybridBoxNetwork _ hdims]
  simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum]

/-- **Perron eigenvector of `semiOpenBoxNetwork`** (reservoirs on upper faces `(x k).1 + 1 = n_k`):
`ψ(x) = ∏_k √(4 / (2 n_k + 1)) sin(π (n_k - x_k) / (2 n_k + 1))` (`n_k + 1 - i_k` in 1-indexed
coordinates `i_k = x_k + 1`). -/
theorem perronVec_semiOpenBoxNetwork {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k)
    (x : ∀ k : Fin d, Fin (dims k)) :
    (semiOpenBoxNetwork dims).perronVec x =
      ∏ k : Fin d, Real.sqrt (4 / (2 * (dims k : ℝ) + 1)) *
        Real.sin (Real.pi * ((dims k : ℝ) - ((x k).1 : ℝ)) / (2 * (dims k : ℝ) + 1)) := by
  rw [semiOpenBoxNetwork_def,
    perronVec_productBoxNetwork (fun k ↦ isConnected_semiOpenSegment1D (hdims k))]
  exact Finset.prod_congr rfl fun k _ ↦ perronVec_semiOpenSegment1D (hdims k) (x k)

/-- **Perron eigenvector of `lowerSemiOpenBoxNetwork`** (reservoirs on lower faces `(x k).1 = 0`),
giving the unreversed product formula on `line 360`. -/
theorem perronVec_lowerSemiOpenBoxNetwork {d : ℕ} {dims : Fin d → ℕ} (hdims : ∀ k, 0 < dims k)
    (x : ∀ k : Fin d, Fin (dims k)) :
    (lowerSemiOpenBoxNetwork dims).perronVec x =
      ∏ k : Fin d, Real.sqrt (4 / (2 * (dims k : ℝ) + 1)) *
        Real.sin (Real.pi * (((x k).1 : ℝ) + 1) / (2 * (dims k : ℝ) + 1)) := by
  rw [lowerSemiOpenBoxNetwork_def,
    perronVec_productBoxNetwork (fun k ↦ isConnected_lowerSemiOpenSegment1D (hdims k))]
  exact Finset.prod_congr rfl fun k _ ↦ perronVec_lowerSemiOpenSegment1D (hdims k) (x k)

private lemma prod_le_prod_fin {d : ℕ} {f g : Fin d → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hfg : ∀ k, f k ≤ g k) : (∏ k : Fin d, f k) ≤ ∏ k : Fin d, g k := by
  suffices ∀ s : Finset (Fin d), (∏ k ∈ s, f k) ≤ ∏ k ∈ s, g k from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    exact mul_le_mul (hfg k) ih (Finset.prod_nonneg fun j _ ↦ hf j) ((hf k).trans (hfg k))

/-- **Universal high-dimensional Perron balance bound on `hybridBoxNetwork`**:
`(4 / π²) ^ d * |V| ≤ ((hybridBoxNetwork openAxis dims).perronVec ⬝ᵥ 1) ^ 2` for `∀ k, 0 < dims k`.
-/
theorem four_div_pi_sq_pow_mul_card_le_sq {d : ℕ} (openAxis : Fin d → Bool) {dims : Fin d → ℕ}
    (hdims : ∀ k, 0 < dims k) :
    (4 / Real.pi ^ 2) ^ d * (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) ≤
      ((hybridBoxNetwork openAxis dims).perronVec ⬝ᵥ
        (1 : (∀ k : Fin d, Fin (dims k)) → ℝ)) ^ 2 := by
  have h1d (k : Fin d) : (4 / Real.pi ^ 2) * (dims k : ℝ) ≤
      (((if openAxis k then openSegment1D (dims k) else semiOpenSegment1D (dims k)).perronVec ⬝ᵥ
        (1 : Fin (dims k) → ℝ))) ^ 2 := by
    cases openAxis k
    · simpa using four_div_pi_sq_mul_le_sq_perronVec_semiOpenSegment1D (hdims k)
    · simpa using four_div_pi_sq_mul_le_sq_perronVec_openSegment1D (hdims k)
  have hprod := prod_le_prod_fin (fun k ↦ by positivity) h1d
  have hlhs : (∏ k : Fin d, (4 / Real.pi ^ 2) * (dims k : ℝ)) =
      (4 / Real.pi ^ 2) ^ d * (Fintype.card (∀ k : Fin d, Fin (dims k)) : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_pi]
    simp [Nat.cast_prod]
  have hrhs : (∏ k : Fin d,
        (((if openAxis k then openSegment1D (dims k) else semiOpenSegment1D (dims k)).perronVec ⬝ᵥ
          (1 : Fin (dims k) → ℝ))) ^ 2) =
      ((hybridBoxNetwork openAxis dims).perronVec ⬝ᵥ
        (1 : (∀ k : Fin d, Fin (dims k)) → ℝ)) ^ 2 := by
    simp_rw [sq]
    rw [Finset.prod_mul_distrib, hybridBoxNetwork_def,
      perronVec_productBoxNetwork_dotProduct_one fun k ↦ by
        cases openAxis k
        · exact isConnected_semiOpenSegment1D (hdims k)
        · exact isConnected_openSegment1D (hdims k)]
  linarith

end BoxSpectrum

end

end Papers.arxiv_2201_03463

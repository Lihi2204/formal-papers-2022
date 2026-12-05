module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Majee, Amit Maji, "Wold-type
   decomposition for Un-twisted contractions", arXiv:2207.02115,
   https://arxiv.org/abs/2207.02115, DOI: https://doi.org/10.1016/j.jmaa.2023.127148. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.HardyMultiplier
public import Papers.arxiv_2207_02115.MultiContraction

import Mathlib.Data.Finset.Sort

/-!
# Wold-Type Decomposition for $\mathcal{U}_n$-Twisted Isometries (`arXiv:2207.02115`, §4)

Multivariable Wold-type decomposition for $\mathcal{U}_n$-twisted isometries in Section 4
(lines 1293–1464) of Satyabrata Majee and Amit Maji, *Wold-type decomposition for
$\mathcal{U}_n$-twisted contractions* (`arXiv:2207.02115`), proved under standard Lean axioms:
ordered tuple powers `tuplePow`, commuting defect-projection wandering spaces `wanderingSingle` and
`wanderingDefectProd`, unitary-core wandering spaces `wanderingUnitaryCore`, orthogonal direct-sum
formula for every `twistedWoldSubspace T Λ`,
unilateral-shift and unitary restrictions, uniqueness (`wold_type_multi_isometries`,
`wold_type_multi_isometries_unique`), and a non-commuting $2^n$-summand witness
(`exists_noncommuting_twistedIsometry_all_subspaces_nontrivial`).

## Main declarations

* `Papers.«arxiv-2207.02115».tuplePow`, `Papers.«arxiv-2207.02115».wanderingSingle`,
  `Papers.«arxiv-2207.02115».wanderingDefectProd`,
  `Papers.«arxiv-2207.02115».wanderingDefectProd_eq_iInf_ker_adjoint`.
* `Papers.«arxiv-2207.02115».wanderingUnitaryCore`,
  `Papers.«arxiv-2207.02115».wanderingUnitaryCore_eq`,
  `Papers.«arxiv-2207.02115».wanderingUnitaryCore_orthogonalFamily_tuplePow`.
* `Papers.«arxiv-2207.02115».twistedWoldSubspace_of_isometry`,
  `Papers.«arxiv-2207.02115».twistedWoldSubspace_empty_of_isometry`,
  `Papers.«arxiv-2207.02115».wold_type_multi_isometries`,
  `Papers.«arxiv-2207.02115».wold_type_multi_isometries_unique`,
  `Papers.«arxiv-2207.02115».exists_noncommuting_twistedIsometry_all_subspaces_nontrivial`.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 1293–1464):
* Ordered tuple powers & wandering defect products (lines 1298–1325): `tuplePow*`,
  `wanderingSingle*`, `wanderingDefectProd*`.
* `\label{thm-Multi-isometries}`, `\label{equn 4}`, `\label{multi-iso-equ}` (Theorem 4.3,
  lines 1337–1464): `wanderingUnitaryCore*`, `twistedWoldSubspace_*_of_isometry`,
  `twistedWoldSubspace_isUnilateralShift_restrict`, `wold_type_multi_isometries*`,
  `exists_noncommuting_twistedIsometry_all_subspaces_nontrivial`.
-/

public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap HardyMultidisk OperatorDilation
open scoped ENNReal InnerProduct InnerProductSpace lp

section IsometryTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### 1. Ordered Tuple Powers and Preliminary Submodule Helpers -/

private lemma one_comp_eq (A : H →L[ℂ] H) : (1 : H →L[ℂ] H) ∘L A = A := one_mul A
private lemma comp_one_eq (A : H →L[ℂ] H) : A ∘L (1 : H →L[ℂ] H) = A := mul_one A
private def listPow {n : ℕ} (T : Fin n → H →L[ℂ] H) (l : List (Fin n)) (e : Fin n → ℕ) :
    H →L[ℂ] H := (l.map fun i ↦ T i ^ e i).prod
private lemma listPow_nil {n : ℕ} (T : Fin n → H →L[ℂ] H) (e : Fin n → ℕ) :
    listPow T [] e = 1 := rfl
private lemma listPow_cons {n : ℕ} (T : Fin n → H →L[ℂ] H) (i : Fin n) (l : List (Fin n))
    (e : Fin n → ℕ) : listPow T (i :: l) e = (T i ^ e i) ∘L listPow T l e := rfl
private lemma listPow_congr {n : ℕ} (T : Fin n → H →L[ℂ] H) {l : List (Fin n)}
    {e₁ e₂ : Fin n → ℕ} (h : ∀ i ∈ l, e₁ i = e₂ i) : listPow T l e₁ = listPow T l e₂ := by
  dsimp only [listPow]; congr 1; exact List.map_congr_left fun i hi ↦ by rw [h i hi]
private lemma listPow_eq_one_of_zero {n : ℕ} (T : Fin n → H →L[ℂ] H) {l : List (Fin n)}
    {e : Fin n → ℕ} (h : ∀ i ∈ l, e i = 0) : listPow T l e = 1 :=
  List.prod_eq_one fun x hx ↦ by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; simp [h i hi]
private lemma listPow_eq_pow_of_single {n : ℕ} (T : Fin n → H →L[ℂ] H) {l : List (Fin n)}
    (hl : l.Nodup) {j : Fin n} (hj : j ∈ l) {e : Fin n → ℕ}
    (he : ∀ i ∈ l, i ≠ j → e i = 0) : listPow T l e = T j ^ e j := by
  induction l with
  | nil => exact absurd hj List.not_mem_nil
  | cons a l' ih =>
    obtain ⟨ha_not, hl'⟩ := List.nodup_cons.mp hl; rw [listPow_cons]
    by_cases haj : a = j
    · subst haj; rw [listPow_eq_one_of_zero T fun i hi ↦
        he i (List.mem_cons_of_mem a hi) (fun hij ↦ ha_not (hij ▸ hi)), comp_one_eq]
    · rw [he a List.mem_cons_self haj, pow_zero, one_comp_eq]
      exact ih hl' ((List.mem_cons.mp hj).resolve_left (Ne.symm haj))
        fun i hi hij ↦ he i (List.mem_cons_of_mem a hi) hij
private lemma isometry_pow_clm {V : H →L[ℂ] H} (hV : Isometry V) : ∀ k : ℕ, Isometry (V ^ k)
  | 0 => by rw [pow_zero]; exact isometry_id
  | m + 1 => by rw [pow_succ']; exact hV.comp (isometry_pow_clm hV m)
private lemma isometry_listPow {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : ∀ i, Isometry (T i)) : ∀ (l : List (Fin n)) (e : Fin n → ℕ), Isometry (listPow T l e)
  | [], _ => isometry_id
  | a :: l', e => by
      rw [listPow_cons]; exact (isometry_pow_clm (hT a) (e a)).comp (isometry_listPow hT l' e)

/-- Ordered operator power $T_\Lambda^{\mathbf{m}} = T_{i_1}^{m_{i_1}} \cdots T_{i_l}^{m_{i_l}}$
along `Λ.sort (· ≤ ·)` for `Λ : Finset (Fin n)` and `m : ↥Λ → ℕ`. -/
noncomputable def tuplePow {n : ℕ} (T : Fin n → H →L[ℂ] H) (Λ : Finset (Fin n))
    (m : ↥Λ → ℕ) : H →L[ℂ] H :=
  ((Λ.sort (· ≤ ·)).map (fun i ↦ T i ^ (if h : i ∈ Λ then m ⟨i, h⟩ else 0))).prod

private lemma tuplePow_eq_listPow {n : ℕ} (T : Fin n → H →L[ℂ] H) (Λ : Finset (Fin n))
    (m : ↥Λ → ℕ) :
    tuplePow T Λ m = listPow T (Λ.sort (· ≤ ·)) (fun i ↦ if h : i ∈ Λ then m ⟨i, h⟩ else 0) := rfl
private lemma tuplePow_congr_set {n : ℕ} (T : Fin n → H →L[ℂ] H) {S₁ S₂ : Finset (Fin n)}
    (hS : S₁ = S₂) (m₁ : ↥S₁ → ℕ) (m₂ : ↥S₂ → ℕ)
    (hm : ∀ i (h₁ : i ∈ S₁) (h₂ : i ∈ S₂), m₁ ⟨i, h₁⟩ = m₂ ⟨i, h₂⟩) :
    tuplePow T S₁ m₁ = tuplePow T S₂ m₂ := by
  subst hS; refine listPow_congr T fun i hi ↦ ?_
  have hi' : i ∈ S₁ := (Finset.mem_sort (· ≤ ·)).mp hi; simp [hi', hm i hi' hi']

/-- Over the empty index set `∅`, `tuplePow T ∅ m` is the identity operator `1`. -/
@[simp]
theorem tuplePow_empty {n : ℕ} (T : Fin n → H →L[ℂ] H) (m : ↥(∅ : Finset (Fin n)) → ℕ) :
    tuplePow T ∅ m = 1 := by rw [tuplePow_eq_listPow, Finset.sort_empty, listPow_nil]

/-- At the zero multi-index `0`, `tuplePow T Λ 0` is the identity operator `1`. -/
@[simp]
theorem tuplePow_zero {n : ℕ} (T : Fin n → H →L[ℂ] H) (Λ : Finset (Fin n)) :
    tuplePow T Λ 0 = 1 := listPow_eq_one_of_zero T fun _ _ ↦ by split_ifs <;> rfl

/-- Over a singleton `{i}`, `tuplePow T {i} m` equals `T i ^ m ⟨i, _⟩`. -/
theorem tuplePow_singleton {n : ℕ} (T : Fin n → H →L[ℂ] H) (i : Fin n)
    (m : ↥({i} : Finset (Fin n)) → ℕ) :
    tuplePow T {i} m = T i ^ m ⟨i, Finset.mem_singleton_self i⟩ := by
  rw [tuplePow_eq_listPow, Finset.sort_singleton, listPow_cons, listPow_nil, comp_one_eq]; simp

/-- Head-splitting formula for `tuplePow` when inserting `i₀ ∉ Λ'` strictly smaller than `Λ'`. -/
theorem tuplePow_insert_of_lt {n : ℕ} (T : Fin n → H →L[ℂ] H) {i₀ : Fin n}
    {Λ' : Finset (Fin n)} (hi₀ : i₀ ∉ Λ') (hmin : ∀ j ∈ Λ', i₀ < j)
    (m : ↥(insert i₀ Λ') → ℕ) :
    tuplePow T (insert i₀ Λ') m =
      (T i₀ ^ m ⟨i₀, Finset.mem_insert_self i₀ Λ'⟩) ∘L
        tuplePow T Λ' (fun j ↦ m ⟨j.1, Finset.mem_insert_of_mem j.2⟩) := by
  rw [tuplePow_eq_listPow, tuplePow_eq_listPow,
    Finset.sort_insert (· ≤ ·) (fun j hj ↦ le_of_lt (hmin j hj)) hi₀, listPow_cons,
    show (if h : i₀ ∈ insert i₀ Λ' then m ⟨i₀, h⟩ else 0) =
      m ⟨i₀, Finset.mem_insert_self i₀ Λ'⟩ by simp]
  congr 1; exact listPow_congr T fun j hj ↦ by simp [(Finset.mem_sort (· ≤ ·)).mp hj]

/-- Every `tuplePow T Λ m` of an `n`-tuple of isometries `T` is an isometry. -/
theorem tuplePow_isometry {n : ℕ} {T : Fin n → H →L[ℂ] H} (hT : ∀ i, Isometry (T i))
    (Λ : Finset (Fin n)) (m : ↥Λ → ℕ) : Isometry (tuplePow T Λ m) := isometry_listPow hT _ _

private lemma isClosed_biInf_sub {ι : Type*} {p : ι → Prop} {M : ι → Submodule ℂ H}
    (hMc : ∀ i, IsClosed (M i : Set H)) :
    IsClosed ((⨅ (i : ι) (_ : p i), M i : Submodule ℂ H) : Set H) := by
  rw [show ((⨅ (i : ι) (_ : p i), M i : Submodule ℂ H) : Set H) =
    ⋂ (i : ι) (_ : p i), (M i : Set H) by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ hMc i

private lemma topologicalClosure_map_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : E →L[ℂ] H) (N : Submodule ℂ E) :
    (N.topologicalClosure.map A.toLinearMap).topologicalClosure =
      (N.map A.toLinearMap).topologicalClosure := by
  refine le_antisymm
    (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_mono (Submodule.map_mono N.le_topologicalClosure))
  rw [Submodule.map_le_iff_le_comap]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.map_le_iff_le_comap.mp (Submodule.le_topologicalClosure (N.map A.toLinearMap)))
    ((Submodule.isClosed_topologicalClosure _).preimage A.continuous)

private lemma topologicalClosure_iSup_topologicalClosure {ι : Sort*} (N : ι → Submodule ℂ H) :
    (⨆ i, (N i).topologicalClosure).topologicalClosure = (⨆ i, N i).topologicalClosure :=
  le_antisymm
    (Submodule.topologicalClosure_minimal _
      (iSup_le fun i ↦ Submodule.topologicalClosure_mono (le_iSup N i))
      (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_mono (iSup_mono fun i ↦ (N i).le_topologicalClosure))

private lemma coe_pow_restrict_apply {A : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : ∀ x ∈ M, A x ∈ M) : ∀ (r : ℕ) (z : M), (((A.restrict hM) ^ r) z : H) = (A ^ r) z.1
  | 0, _ => rfl
  | k + 1, z => by
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        comp_apply, comp_apply, coe_restrict_apply, coe_pow_restrict_apply hM k z]

variable [CompleteSpace H]

/-! ### 2. Commuting Defect-Projection Wandering Spaces -/

/-- Single-coordinate wandering subspace $\mathcal{W}_i = \mathcal{R}(I - T_i T_i^*)$. -/
noncomputable def wanderingSingle {n : ℕ} (T : Fin n → H →L[ℂ] H) (i : Fin n) : Submodule ℂ H :=
  LinearMap.range (1 - T i ∘L (T i)†).toLinearMap

/-- Unfolding identity for `wanderingSingle`. -/
theorem wanderingSingle_def {n : ℕ} (T : Fin n → H →L[ℂ] H) (i : Fin n) :
    wanderingSingle T i = LinearMap.range (1 - T i ∘L (T i)†).toLinearMap := by rfl

/-- When `T i` is an isometry, `wanderingSingle T i` equals `ker (T i)†`. -/
theorem wanderingSingle_eq_ker_adjoint {n : ℕ} {T : Fin n → H →L[ℂ] H} {i : Fin n}
    (hTi : Isometry (T i)) : wanderingSingle T i = LinearMap.ker ((T i)†).toLinearMap := by
  have hcancel : (T i)† ∘L T i = 1 := (isometry_iff_adjoint_comp_self (T i)).mp hTi
  rw [wanderingSingle_def]; ext y; simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe]
  refine ⟨by rintro ⟨x, rfl⟩; change ((T i)†) (x - T i (((T i)†) x)) = 0
             rw [map_sub, ← comp_apply ((T i)†) (T i), hcancel]; exact sub_self _,
    fun hy ↦ ⟨y, by change y - T i (((T i)†) y) = y; rw [hy, map_zero, sub_zero]⟩⟩

/-- Ordered defect-projection product wandering space
$\mathcal{W}_\Lambda = \mathcal{R}(\prod_{i \in \Lambda} (I - T_i T_i^*))$ along
`Λ.sort (· ≤ ·)`. -/
noncomputable def wanderingDefectProd {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (Λ : Finset (Fin n)) : Submodule ℂ H :=
  LinearMap.range (((Λ.sort (· ≤ ·)).map (fun i ↦ 1 - T i ∘L (T i)†)).prod).toLinearMap

/-- For the empty subset `∅`, `wanderingDefectProd T ∅` is the full Hilbert space `⊤`. -/
@[simp]
theorem wanderingDefectProd_empty {n : ℕ} (T : Fin n → H →L[ℂ] H) :
    wanderingDefectProd T ∅ = ⊤ := by
  rw [wanderingDefectProd, Finset.sort_empty, List.map_nil, List.prod_nil, eq_top_iff]
  exact fun x _ ↦ ⟨x, rfl⟩

/-- Commuting defect-projection intersection identity: for any $\mathcal{U}_n$-twisted isometry
`T` and `Λ : Finset (Fin n)`, `wanderingDefectProd T Λ = ⨅ i ∈ Λ, LinearMap.ker ((T i)†)`. -/
theorem wanderingDefectProd_eq_iInf_ker_adjoint {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) (Λ : Finset (Fin n)) :
    wanderingDefectProd T Λ = ⨅ i ∈ Λ, LinearMap.ker ((T i)†).toLinearMap := by
  set P : Fin n → H →L[ℂ] H := fun i ↦ 1 - T i ∘L (T i)†
  have hP_idem : ∀ i : Fin n, P i * P i = P i := fun i ↦ by
    have hc : (T i)† ∘L T i = 1 := (isometry_iff_adjoint_comp_self (T i)).mp (hT.1 i)
    ext x; change (1 - T i ∘L (T i)†) (x - T i (((T i)†) x)) = x - T i (((T i)†) x)
    have h2 : (1 - T i ∘L (T i)†) (T i (((T i)†) x)) = 0 := by
      change T i (((T i)†) x) - T i (((T i)† ∘L T i) (((T i)†) x)) = 0; rw [hc]; exact sub_self _
    rw [map_sub, h2, sub_zero]; rfl
  have hP_comm : ∀ i j : Fin n, Commute (P i) (P j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · have hc := (hT.2.commute_defect_pow 1 1 hij).1
      rw [pow_one, pow_one, pow_one, pow_one] at hc; exact Commute.one_left _ |>.sub_left hc
  have hmul_prod : ∀ (l : List (Fin n)) i, i ∈ l → P i * (l.map P).prod = (l.map P).prod :=
    fun l ↦ List.rec (fun _ hi ↦ absurd hi List.not_mem_nil) (fun a l' ih i hi ↦ by
      rw [List.map_cons, List.prod_cons]
      exact (List.mem_cons.mp hi).elim (fun h ↦ by subst h; rw [← mul_assoc, hP_idem i])
        fun hi' ↦ by rw [← mul_assoc, (hP_comm i a).eq, mul_assoc, ih i hi']) l
  have hfix_prod : ∀ (l : List (Fin n)) (y : H), (∀ i ∈ l, P i y = y) → ((l.map P).prod) y = y :=
    fun l ↦ List.rec (fun _ _ ↦ rfl) (fun a l' ih y hy ↦ by
      rw [List.map_cons, List.prod_cons]; change P a (((l'.map P).prod) y) = y
      rw [ih y fun i hi ↦ hy i (List.mem_cons_of_mem a hi), hy a List.mem_cons_self]) l
  have hfix_iff : ∀ (i : Fin n) (y : H), P i y = y ↔ y ∈ LinearMap.ker ((T i)†).toLinearMap :=
    fun i y ↦ by
      rw [← wanderingSingle_eq_ker_adjoint (hT.1 i), wanderingSingle_def, LinearMap.mem_range]
      exact ⟨fun hy ↦ ⟨y, hy⟩, by rintro ⟨x, rfl⟩; exact DFunLike.congr_fun (hP_idem i) x⟩
  rw [wanderingDefectProd]; ext y; simp only [LinearMap.mem_range, coe_coe, Submodule.mem_iInf]
  exact ⟨by rintro ⟨x, rfl⟩ i hi; rw [← hfix_iff i]
            exact DFunLike.congr_fun
              (hmul_prod (Λ.sort (· ≤ ·)) i ((Finset.mem_sort (· ≤ ·)).mpr hi)) x,
    fun hy ↦ ⟨y, hfix_prod (Λ.sort (· ≤ ·)) y fun i hi ↦
      (hfix_iff i y).mpr (hy i ((Finset.mem_sort (· ≤ ·)).mp hi))⟩⟩

/-- Commuting defect-projection intersection identity in terms of `wanderingSingle`. -/
theorem wanderingDefectProd_eq_iInf {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) (Λ : Finset (Fin n)) :
    wanderingDefectProd T Λ = ⨅ i ∈ Λ, wanderingSingle T i := by
  rw [wanderingDefectProd_eq_iInf_ker_adjoint hT Λ]
  exact iInf_congr fun i ↦ iInf_congr fun _ ↦ (wanderingSingle_eq_ker_adjoint (hT.1 i)).symm

/-- For any $\mathcal{U}_n$-twisted isometry `T`, `wanderingDefectProd T Λ` is closed. -/
theorem wanderingDefectProd_isClosed {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) (Λ : Finset (Fin n)) :
    IsClosed (wanderingDefectProd T Λ : Set H) := by
  rw [wanderingDefectProd_eq_iInf_ker_adjoint hT Λ]
  exact isClosed_biInf_sub fun i ↦ ((T i)†).isClosed_ker

/-! ### 3. Unitary-Core Wandering Subspaces and Isometric Wold Decomposition -/

/-- Unitary-core wandering subspace
$\bigcap_{\mathbf{m}} T_{I_n \setminus \Lambda}^{\mathbf{m}} \mathcal{W}_\Lambda$ generating the
$\Lambda$-shift component of a $\mathcal{U}_n$-twisted isometry. -/
noncomputable def wanderingUnitaryCore {n : ℕ} (T : Fin n → H →L[ℂ] H)
    (Λ : Finset (Fin n)) : Submodule ℂ H :=
  ⨅ m : (↥(Λᶜ) → ℕ), (wanderingDefectProd T Λ).map (tuplePow T Λᶜ m).toLinearMap

/-- Unfolding identity for `wanderingUnitaryCore`. -/
theorem wanderingUnitaryCore_def {n : ℕ} (T : Fin n → H →L[ℂ] H) (Λ : Finset (Fin n)) :
    wanderingUnitaryCore T Λ =
      ⨅ m : (↥(Λᶜ) → ℕ), (wanderingDefectProd T Λ).map (tuplePow T Λᶜ m).toLinearMap := by rfl

private lemma isReducing_inf_closed {A : H →L[ℂ] H} {M N : Submodule ℂ H}
    (hMc : IsClosed (M : Set H)) (hNc : IsClosed (N : Set H))
    (hM : M.IsReducing A.toLinearMap) (hN : N.IsReducing A.toLinearMap) :
    (M ⊓ N).IsReducing A.toLinearMap := by
  have : CompleteSpace M := hMc.completeSpace_coe; have : CompleteSpace N := hNc.completeSpace_coe
  have : CompleteSpace ↥(M ⊓ N) := (hMc.inter hNc).completeSpace_coe
  have hM' := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hM
  have hN' := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hN
  exact ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
    ⟨fun _ hx ↦ ⟨hM'.1 hx.1, hN'.1 hx.2⟩, fun _ hx ↦ ⟨hM'.2 hx.1, hN'.2 hx.2⟩⟩

private lemma isReducing_biInf_closed {ι : Type*} {p : ι → Prop} {A : H →L[ℂ] H}
    {N : ι → Submodule ℂ H} (hNc : ∀ i, IsClosed (N i : Set H))
    (hN : ∀ i, p i → (N i).IsReducing A.toLinearMap) :
    (⨅ (i : ι) (_ : p i), N i).IsReducing A.toLinearMap := by
  have : CompleteSpace ↥(⨅ (i : ι) (_ : p i), N i) := (isClosed_biInf_sub hNc).completeSpace_coe
  have : ∀ i, CompleteSpace ↥(N i) := fun i ↦ (hNc i).completeSpace_coe
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨?_, ?_⟩ <;> rw [Module.End.mem_invtSubmodule] <;> intro x hx <;>
    rw [Submodule.mem_comap, Submodule.mem_iInf] <;> intro i <;>
    rw [Submodule.mem_iInf] <;> intro hi
  · exact (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (hN i hi)).1
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx i) hi)
  · exact (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (hN i hi)).2
      ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx i) hi)

private lemma isReducing_canonicalUnitarySubspace_all {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) (j' j : Fin n) :
    ((T j').canonicalUnitarySubspace).IsReducing (T j).toLinearMap := by
  by_cases hjj : j' = j
  · subst hjj; exact canonicalUnitarySubspace_isReducing (hT.1 j')
  · rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
    have hcomm : ∀ {A : H →L[ℂ] H}, (∀ m : ℕ, Commute A ((((T j')†) ^ m) ∘L (T j' ^ m))) →
        (∀ m : ℕ, Commute A ((T j' ^ m) ∘L (((T j')†) ^ m))) →
        ∀ x ∈ (T j').canonicalUnitarySubspace, A x ∈ (T j').canonicalUnitarySubspace :=
      fun {A} hc₁ hc₂ x hx ↦ by
        rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx ⊢; intro m
        obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.mp (hx m)
        rw [LinearMap.mem_ker, coe_coe] at hx₁ hx₂
        refine Submodule.mem_inf.mpr ⟨?_, ?_⟩ <;> rw [LinearMap.mem_ker, coe_coe]
        · change ((1 - (((T j')†) ^ m) ∘L (T j' ^ m)) * A) x = 0
          rw [(Commute.one_right A |>.sub_right (hc₁ m)).symm.eq]
          exact (congrArg A hx₁).trans (map_zero A)
        · change ((1 - (T j' ^ m) ∘L (((T j')†) ^ m)) * A) x = 0
          rw [(Commute.one_right A |>.sub_right (hc₂ m)).symm.eq]
          exact (congrArg A hx₂).trans (map_zero A)
    exact ⟨hcomm (hT.2.commute_adjoint_pow_comp_pow (Ne.symm hjj))
        (hT.2.commute_pow_comp_adjoint_pow (Ne.symm hjj)),
      hcomm (hT.2.adjoint_commute_adjoint_pow_comp_pow (Ne.symm hjj))
        (hT.2.adjoint_commute_pow_comp_adjoint_pow (Ne.symm hjj))⟩

/-- Identification of `wanderingUnitaryCore T Λ` as the intersection of `wanderingDefectProd T Λ`
with `⨅ j ∈ Λᶜ, (T j).canonicalUnitarySubspace`. -/
theorem wanderingUnitaryCore_eq {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) (Λ : Finset (Fin n)) :
    wanderingUnitaryCore T Λ =
      wanderingDefectProd T Λ ⊓ ⨅ j ∈ Λᶜ, (T j).canonicalUnitarySubspace := by
  rw [wanderingUnitaryCore_def]
  refine le_antisymm (le_inf ?_ (le_iInf₂ fun j hj ↦ ?_)) ?_
  · refine (iInf_le _ 0).trans ?_; rw [tuplePow_zero]; exact fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hy
  · rw [canonicalUnitarySubspace_of_isometry (hT.1 j)]; refine le_iInf fun r ↦ ?_
    let m : ↥(Λᶜ) → ℕ := fun u ↦ if u.1 = j then r else 0
    refine (iInf_le _ m).trans ?_
    have hm_eq : tuplePow T Λᶜ m = T j ^ r := by
      rw [tuplePow_eq_listPow, listPow_eq_pow_of_single T ((Λᶜ).sort_nodup (· ≤ ·))
        ((Finset.mem_sort (· ≤ ·)).mpr hj) (e := fun i ↦ if h : i ∈ Λᶜ then m ⟨i, h⟩ else 0)
        fun i _ hij ↦ by simp [m, hij]]; simp [hj, m]
    rw [hm_eq]; exact fun _ ⟨y, _, hyx⟩ ↦ ⟨y, hyx⟩
  · set K : Submodule ℂ H := wanderingDefectProd T Λ ⊓ ⨅ j ∈ Λᶜ, (T j).canonicalUnitarySubspace
    have : CompleteSpace K := ((wanderingDefectProd_isClosed hT Λ).inter
      (isClosed_biInf_sub fun j ↦ isClosed_canonicalUnitarySubspace (T j))).completeSpace_coe
    have hK_red : ∀ j ∈ Λᶜ, K.IsReducing (T j).toLinearMap := fun j hj ↦ by
      refine isReducing_inf_closed (wanderingDefectProd_isClosed hT Λ)
        (isClosed_biInf_sub fun j' ↦ isClosed_canonicalUnitarySubspace (T j')) ?_
        (isReducing_biInf_closed (fun j' ↦ isClosed_canonicalUnitarySubspace (T j'))
          fun j' _ ↦ isReducing_canonicalUnitarySubspace_all hT.isTwistedContraction j' j)
      rw [wanderingDefectProd_eq_iInf_ker_adjoint hT Λ]
      exact isReducing_biInf_closed (fun i ↦ ((T i)†).isClosed_ker)
        fun i hi ↦ hT.2.isReducing_ker_adjoint fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hi)
    have hK_surj : ∀ j ∈ Λᶜ, K.map (T j).toLinearMap = K := fun j hj ↦ by
      have hp := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp (hK_red j hj)
      refine le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hp.1 hx) fun x hx ↦ ?_
      have hx_u : x ∈ (T j).canonicalUnitarySubspace :=
        (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx.2 j) hj
      rw [canonicalUnitarySubspace_def, Submodule.mem_iInf] at hx_u
      have hx1 := (Submodule.mem_inf.mp (hx_u 1)).2
      rw [LinearMap.mem_ker, coe_coe, pow_one, pow_one, sub_apply, comp_apply] at hx1
      exact ⟨((T j)†) x, hp.2 hx, (sub_eq_zero.mp (show x - T j (((T j)†) x) = 0 from hx1)).symm⟩
    have hK_pow : ∀ j ∈ Λᶜ, ∀ r : ℕ, K.map (T j ^ r).toLinearMap = K := fun j hj ↦
      Nat.rec (by rw [pow_zero]; exact Submodule.map_id K) fun k ih ↦ by
        rw [pow_succ']; change K.map ((T j).toLinearMap.comp (T j ^ k).toLinearMap) = K
        rw [Submodule.map_comp, ih, hK_surj j hj]
    have hK_list : ∀ (l : List (Fin n)), (∀ j ∈ l, j ∈ Λᶜ) → ∀ e : Fin n → ℕ,
        K.map (listPow T l e).toLinearMap = K := fun l ↦
      List.rec (fun _ _ ↦ by rw [listPow_nil]; exact Submodule.map_id K)
        (fun a l' ih hl e ↦ by
          rw [listPow_cons]; change K.map ((T a ^ e a).toLinearMap.comp _) = K
          rw [Submodule.map_comp, ih (fun j hj ↦ hl j (List.mem_cons_of_mem a hj)) e,
            hK_pow a (hl a List.mem_cons_self) (e a)]) l
    refine le_iInf fun m ↦ ?_
    rw [← hK_list _ (fun j hj ↦ (Finset.mem_sort (· ≤ ·)).mp hj)
      (fun i ↦ if h : i ∈ Λᶜ then m ⟨i, h⟩ else 0), ← tuplePow_eq_listPow]
    exact Submodule.map_mono inf_le_left

/-- For any $\mathcal{U}_n$-twisted isometry `T`, `wanderingUnitaryCore T Λ` is closed. -/
theorem wanderingUnitaryCore_isClosed {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) (Λ : Finset (Fin n)) :
    IsClosed (wanderingUnitaryCore T Λ : Set H) := by
  rw [wanderingUnitaryCore_eq hT Λ]
  exact (wanderingDefectProd_isClosed hT Λ).inter
    (isClosed_biInf_sub fun j ↦ isClosed_canonicalUnitarySubspace (T j))

/-- Pairwise orthogonality of `(wanderingUnitaryCore T Λ).map (tuplePow T Λ k)` over
`k : ↥Λ → ℕ`. -/
theorem wanderingUnitaryCore_orthogonalFamily_tuplePow {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) (Λ : Finset (Fin n)) :
    OrthogonalFamily ℂ
      (fun k : (↥Λ → ℕ) ↦ ↥((wanderingUnitaryCore T Λ).map (tuplePow T Λ k).toLinearMap))
      (fun _ ↦ Submodule.subtypeₗᵢ _) := by
  set W : Submodule ℂ H := ⨅ i ∈ Λ, LinearMap.ker ((T i)†).toLinearMap
  have hcore_le : wanderingUnitaryCore T Λ ≤ W := by
    rw [wanderingUnitaryCore_eq hT Λ, wanderingDefectProd_eq_iInf_ker_adjoint hT Λ]
    exact inf_le_left
  have hmaps_pow : ∀ {i j : Fin n}, i ≠ j → ∀ (r : ℕ) (z : H),
      z ∈ LinearMap.ker ((T i)†).toLinearMap → (T j ^ r) z ∈ LinearMap.ker ((T i)†).toLinearMap :=
    fun hij ↦ Nat.rec (fun _ hz ↦ by simpa using hz) fun _ ih _ hz ↦ by
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
      exact (hT.2.isReducing_ker_adjoint hij).mem_invtSubmodule (ih _ hz)
  have hmaps_list : ∀ {i₀ : Fin n} (l : List (Fin n)), (∀ j ∈ l, i₀ ≠ j) → ∀ (e : Fin n → ℕ)
      (z : H), z ∈ LinearMap.ker ((T i₀)†).toLinearMap →
        listPow T l e z ∈ LinearMap.ker ((T i₀)†).toLinearMap := fun l ↦
    List.rec (fun _ _ _ hz ↦ by simpa [listPow_nil] using hz)
      (fun a l' ih hl e z hz ↦ by
        rw [listPow_cons, comp_apply]
        exact hmaps_pow (hl a List.mem_cons_self) (e a) _
          (ih (fun j hj ↦ hl j (List.mem_cons_of_mem a hj)) e z hz)) l
  have hortho_list : ∀ (l : List (Fin n)), l.Nodup → (∀ i ∈ l, i ∈ Λ) →
      ∀ (e₁ e₂ : Fin n → ℕ), (∃ i ∈ l, e₁ i ≠ e₂ i) →
        ∀ u ∈ W, ∀ v ∈ W, ⟪listPow T l e₁ u, listPow T l e₂ v⟫_ℂ = 0 := by
    intro l hl hsub e₁ e₂ hdiff u hu v hv; induction l with
    | nil => rcases hdiff with ⟨_, hmem, _⟩; exact absurd hmem List.not_mem_nil
    | cons i₀ l' ih =>
      obtain ⟨hi₀_not, hl'⟩ := List.nodup_cons.mp hl
      have hi₀Λ : i₀ ∈ Λ := hsub i₀ List.mem_cons_self
      have hne_l' : ∀ j ∈ l', i₀ ≠ j := fun j hj h ↦ hi₀_not (h ▸ hj)
      rw [listPow_cons, listPow_cons, comp_apply, comp_apply]
      by_cases heq : e₁ i₀ = e₂ i₀
      · rcases hdiff with ⟨j, hj, hne⟩
        rw [← heq, ← adjoint_inner_left, ← comp_apply,
          (isometry_iff_adjoint_comp_self _).mp (isometry_pow_clm (hT.1 i₀) (e₁ i₀))]
        exact ih hl' (fun j hj ↦ hsub j (List.mem_cons_of_mem i₀ hj))
          ((List.mem_cons.mp hj).elim (fun h ↦ absurd (h ▸ hne) (not_not.mpr heq))
            fun hj' ↦ ⟨j, hj', hne⟩)
      · exact orthogonalFamily_map_pow_ker_adjoint (hT.1 i₀) heq
          ⟨_, ⟨_, hmaps_list l' hne_l' e₁ u
            ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu i₀) hi₀Λ), rfl⟩⟩
          ⟨_, ⟨_, hmaps_list l' hne_l' e₂ v
            ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv i₀) hi₀Λ), rfl⟩⟩
  intro k₁ k₂ hk ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
  obtain ⟨⟨i, hi⟩, hne⟩ : ∃ u₀ : ↥Λ, k₁ u₀ ≠ k₂ u₀ := by
    by_contra h; exact hk (funext fun u₀ ↦ Decidable.not_not.mp fun hne ↦ h ⟨u₀, hne⟩)
  change ⟪tuplePow T Λ k₁ u, tuplePow T Λ k₂ v⟫_ℂ = 0
  rw [tuplePow_eq_listPow, tuplePow_eq_listPow]
  exact hortho_list (Λ.sort (· ≤ ·)) (Λ.sort_nodup (· ≤ ·))
    (fun j hj ↦ (Finset.mem_sort (· ≤ ·)).mp hj) _ _
    ⟨i, (Finset.mem_sort (· ≤ ·)).mpr hi, by simpa [hi] using hne⟩ u (hcore_le hu) v (hcore_le hv)

private lemma inf_biInf_canonicalCnuSubspace_of_isometry {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) :
    ∀ (c : ℕ) (S : Finset (Fin n)), S.card = c →
      ∀ (M : Submodule ℂ H), IsClosed (M : Set H) → (∀ i ∈ S, M.IsReducing (T i).toLinearMap) →
        M ⊓ (⨅ i ∈ S, (T i).canonicalCnuSubspace) =
          (⨆ k : (↥S → ℕ), (M ⊓ ⨅ i ∈ S, LinearMap.ker ((T i)†).toLinearMap).map
            (tuplePow T S k).toLinearMap).topologicalClosure := by
  intro c; induction c with
  | zero =>
    intro S hS M hMc _; obtain rfl := Finset.card_eq_zero.mp hS
    rw [show (⨅ i ∈ (∅ : Finset (Fin n)), (T i).canonicalCnuSubspace) = ⊤ by ext x; simp,
      show (⨅ i ∈ (∅ : Finset (Fin n)), LinearMap.ker ((T i)†).toLinearMap) = ⊤ by ext x; simp,
      inf_top_eq]
    have hiSup : (⨆ k : (↥(∅ : Finset (Fin n)) → ℕ), M.map (tuplePow T ∅ k).toLinearMap) = M :=
      le_antisymm (iSup_le fun k ↦ by rw [tuplePow_empty]; exact (Submodule.map_id M).le)
        (le_trans (by rw [tuplePow_empty]; exact (Submodule.map_id M).ge)
          (le_iSup (fun k : (↥(∅ : Finset (Fin n)) → ℕ) ↦ M.map (tuplePow T ∅ k).toLinearMap) 0))
    rw [hiSup]
    exact (le_antisymm (fun _ hx ↦ hMc.closure_subset hx) M.le_topologicalClosure).symm
  | succ c' ih =>
    intro S hSc M hMc hM_red
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    set i₀ : Fin n := S.min' hS_ne; set S' : Finset (Fin n) := S.erase i₀
    have hi₀S : i₀ ∈ S := S.min'_mem hS_ne; have hi₀_not : i₀ ∉ S' := Finset.notMem_erase i₀ S
    have hins : insert i₀ S' = S := Finset.insert_erase hi₀S
    have hS'_card : S'.card = c' := by
      have hc1 := Finset.card_insert_of_notMem hi₀_not; rw [hins, hSc] at hc1; omega
    have hmin : ∀ j ∈ S', i₀ < j := fun j hj ↦
      lt_of_le_of_ne (S.min'_le j (Finset.mem_of_mem_erase hj)) (fun h ↦ hi₀_not (h ▸ hj))
    set M' : Submodule ℂ H := M ⊓ ⨅ j ∈ S', (T j).canonicalCnuSubspace
    have : CompleteSpace M' := (hMc.inter
      (isClosed_biInf_sub fun j ↦ isClosed_canonicalCnuSubspace (T j))).completeSpace_coe
    have hM'_red : M'.IsReducing (T i₀).toLinearMap :=
      isReducing_inf_closed hMc (isClosed_biInf_sub fun j ↦ isClosed_canonicalCnuSubspace (T j))
        (hM_red i₀ hi₀S)
        (isReducing_biInf_closed (fun j ↦ isClosed_canonicalCnuSubspace (T j)) fun j _ ↦ by
          rw [canonicalCnuSubspace_def, Submodule.isReducing_orthogonal_iff]
          exact isReducing_canonicalUnitarySubspace_all hT.isTwistedContraction j i₀)
    have hM'_inv : ∀ x ∈ M', T i₀ x ∈ M' := fun _ hx ↦ hM'_red.mem_invtSubmodule hx
    have hM'_adj : ∀ x ∈ M', ((T i₀)†) x ∈ M' := fun _ hx ↦
      (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp hM'_red).2 hx
    set V₀ : M' →L[ℂ] M' := (T i₀).restrict hM'_inv
    have hsplit_cnu : M ⊓ (⨅ i ∈ S, (T i).canonicalCnuSubspace) =
        M' ⊓ (T i₀).canonicalCnuSubspace := by
      rw [← hins]; ext x; simp only [M', Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
      exact ⟨fun ⟨hxM, hx⟩ ↦ ⟨⟨hxM, fun j hj ↦ hx j (Or.inr hj)⟩, hx i₀ (Or.inl rfl)⟩,
        fun ⟨⟨hxM, hx'⟩, hxi₀⟩ ↦ ⟨hxM, fun j hj ↦ hj.elim (fun h ↦ h ▸ hxi₀) (hx' j)⟩⟩
    have hstep1 : M' ⊓ (T i₀).canonicalCnuSubspace =
        (⨆ k₀ : ℕ, (M' ⊓ LinearMap.ker ((T i₀)†).toLinearMap).map
          (T i₀ ^ k₀).toLinearMap).topologicalClosure := by
      rw [← map_canonicalCnuSubspace_restrict hM'_red hM'_inv,
        canonicalCnuSubspace_of_isometry (fun x y ↦ hT.1 i₀ x.1 y.1)]
      set U₀ : Submodule ℂ M' :=
        ⨆ k₀ : ℕ, (LinearMap.ker (V₀†).toLinearMap).map (V₀ ^ k₀).toLinearMap
      have hcl : (U₀.topologicalClosure).map M'.subtype =
          (U₀.map M'.subtype).topologicalClosure := by
        change U₀.topologicalClosure.map M'.subtypeL.toLinearMap =
          (U₀.map M'.subtypeL.toLinearMap).topologicalClosure
        exact (le_antisymm (fun _ hx ↦ (M'.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _
            (Submodule.isClosed_topologicalClosure U₀)).closure_subset hx)
          (Submodule.le_topologicalClosure _)).symm.trans
          (topologicalClosure_map_topologicalClosure M'.subtypeL U₀)
      rw [hcl, Submodule.map_iSup]; congr 1; refine iSup_congr fun k₀ ↦ ?_
      have hadj_V₀ := ContinuousLinearMap.adjoint_restrict hM'_inv hM'_adj
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe, Submodule.coe_subtype,
        Submodule.mem_inf]
      exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [hadj_V₀] at hz
                exact ⟨z.1, ⟨z.2, congrArg Subtype.val hz⟩,
                  (coe_pow_restrict_apply hM'_inv k₀ z).symm⟩,
        by rintro ⟨w, ⟨hwM', hw0⟩, rfl⟩
           exact ⟨(V₀ ^ k₀) ⟨w, hwM'⟩, ⟨⟨w, hwM'⟩, by rw [hadj_V₀]; exact Subtype.ext hw0, rfl⟩,
             coe_pow_restrict_apply hM'_inv k₀ ⟨w, hwM'⟩⟩⟩
    set M_next : Submodule ℂ H := M ⊓ LinearMap.ker ((T i₀)†).toLinearMap
    have hM_next_red : ∀ j ∈ S', M_next.IsReducing (T j).toLinearMap := fun j hj ↦
      isReducing_inf_closed hMc ((T i₀)†).isClosed_ker (hM_red j (Finset.mem_of_mem_erase hj))
        (hT.2.isReducing_ker_adjoint fun h ↦ hi₀_not (h ▸ hj))
    have hrearr_cnu : M' ⊓ LinearMap.ker ((T i₀)†).toLinearMap =
        M_next ⊓ ⨅ j ∈ S', (T j).canonicalCnuSubspace := by dsimp only [M', M_next]; ac_rfl
    set W_S : Submodule ℂ H := M ⊓ ⨅ i ∈ S, LinearMap.ker ((T i)†).toLinearMap
    have hrearr_ker : M_next ⊓ (⨅ j ∈ S', LinearMap.ker ((T j)†).toLinearMap) = W_S := by
      dsimp only [M_next, W_S]; rw [← hins]; ext x
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
      exact ⟨fun ⟨⟨hxM, hxi₀⟩, hx'⟩ ↦ ⟨hxM, fun j hj ↦ hj.elim (fun h ↦ h ▸ hxi₀) (hx' j)⟩,
        fun ⟨hxM, hx⟩ ↦ ⟨⟨hxM, hx i₀ (Or.inl rfl)⟩, fun j hj ↦ hx j (Or.inr hj)⟩⟩
    have hih := ih S' hS'_card M_next (hMc.inter ((T i₀)†).isClosed_ker) hM_next_red
    rw [← hrearr_cnu, hrearr_ker] at hih
    rw [hsplit_cnu, hstep1, hih, ← topologicalClosure_iSup_topologicalClosure]
    simp_rw [topologicalClosure_map_topologicalClosure, Submodule.map_iSup]
    rw [topologicalClosure_iSup_topologicalClosure]; congr 1
    have hsplit_pow : ∀ k : ↥S → ℕ, tuplePow T S k = (T i₀ ^ k ⟨i₀, hi₀S⟩) ∘L
        tuplePow T S' (fun j ↦ k ⟨j.1, Finset.mem_of_mem_erase j.2⟩) := fun k ↦ by
      let k_ins : ↥(insert i₀ S') → ℕ := fun u ↦ k ⟨u.1, hins ▸ u.2⟩
      rw [tuplePow_congr_set T hins.symm k k_ins (fun _ _ _ ↦ rfl),
        tuplePow_insert_of_lt T hi₀_not hmin k_ins]
    refine le_antisymm (iSup_le fun k₀ ↦ iSup_le fun k' ↦ ?_) (iSup_le fun k ↦ ?_)
    · let k : ↥S → ℕ := fun u ↦
        if h : u.1 = i₀ then k₀ else k' ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
      refine le_trans ?_ (le_iSup (fun f : (↥S → ℕ) ↦ W_S.map (tuplePow T S f).toLinearMap) k)
      rw [hsplit_pow k, show k ⟨i₀, hi₀S⟩ = k₀ by simp [k],
        show (fun j : ↥S' ↦ k ⟨j.1, Finset.mem_of_mem_erase j.2⟩) = k' by
          ext j; simp [k, (Finset.mem_erase.mp j.2).1]]
      change (W_S.map _).map (T i₀ ^ k₀).toLinearMap ≤ W_S.map ((T i₀ ^ k₀).toLinearMap.comp _)
      rw [Submodule.map_comp]
    · refine le_iSup_of_le (k ⟨i₀, hi₀S⟩)
        (le_iSup_of_le (fun j ↦ k ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ?_)
      rw [hsplit_pow k]
      change W_S.map ((T i₀ ^ k ⟨i₀, hi₀S⟩).toLinearMap.comp _) ≤ _
      rw [Submodule.map_comp]

/-- **Wandering-space direct-sum formula for `twistedWoldSubspace T Λ`.** -/
theorem twistedWoldSubspace_of_isometry {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) (Λ : Finset (Fin n)) :
    twistedWoldSubspace T Λ =
      (⨆ k : (↥Λ → ℕ),
        (wanderingUnitaryCore T Λ).map (tuplePow T Λ k).toLinearMap).topologicalClosure := by
  set M : Submodule ℂ H := ⨅ j ∈ Λᶜ, (T j).canonicalUnitarySubspace
  rw [twistedWoldSubspace_eq_inf_iInf hT.2 Λ,
    inf_biInf_canonicalCnuSubspace_of_isometry hT Λ.card Λ rfl M
      (isClosed_biInf_sub fun j ↦ isClosed_canonicalUnitarySubspace (T j))
      (fun i _ ↦ isReducing_biInf_closed (fun j ↦ isClosed_canonicalUnitarySubspace (T j))
        fun j _ ↦ isReducing_canonicalUnitarySubspace_all hT.isTwistedContraction j i),
    show M ⊓ (⨅ i ∈ Λ, LinearMap.ker ((T i)†).toLinearMap) = wanderingUnitaryCore T Λ by
      rw [wanderingUnitaryCore_eq hT Λ, wanderingDefectProd_eq_iInf_ker_adjoint hT Λ, inf_comm]]

/-- Joint-unitary specialization (`Λ = ∅`) of `twistedWoldSubspace` for a $\mathcal{U}_n$-twisted
isometry `T`: `twistedWoldSubspace T ∅ = ⨅ m : (↥Finset.univ → ℕ), range (tuplePow T univ m)`. -/
theorem twistedWoldSubspace_empty_of_isometry {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) :
    twistedWoldSubspace T ∅ =
      ⨅ m : (↥(Finset.univ : Finset (Fin n)) → ℕ),
        LinearMap.range (tuplePow T Finset.univ m).toLinearMap := by
  have h1 : wanderingUnitaryCore T ∅ = twistedWoldSubspace T ∅ := by
    rw [wanderingUnitaryCore_eq hT ∅, wanderingDefectProd_empty, top_inf_eq,
      Finset.compl_empty, twistedWoldSubspace_empty hT.2]; ext x; simp
  rw [← h1, wanderingUnitaryCore_def, Finset.compl_empty, wanderingDefectProd_empty]
  exact iInf_congr fun m ↦ Submodule.map_top _

/-- Joint-shift specialization (`Λ = Finset.univ`) of `twistedWoldSubspace` for a
$\mathcal{U}_n$-twisted isometry `T`. -/
theorem twistedWoldSubspace_univ_of_isometry {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) :
    twistedWoldSubspace T Finset.univ =
      (⨆ k : (↥(Finset.univ : Finset (Fin n)) → ℕ),
        (wanderingDefectProd T Finset.univ).map
          (tuplePow T Finset.univ k).toLinearMap).topologicalClosure := by
  rw [twistedWoldSubspace_of_isometry hT Finset.univ,
    show wanderingUnitaryCore T Finset.univ = wanderingDefectProd T Finset.univ by
      rw [wanderingUnitaryCore_eq hT Finset.univ, Finset.compl_univ,
        show (⨅ j ∈ (∅ : Finset (Fin n)), (T j).canonicalUnitarySubspace) = ⊤ by ext x; simp,
        inf_top_eq]]

/-- For a $\mathcal{U}_n$-twisted isometry `T` and `i ∈ Λ`, `(T i)|_{twistedWoldSubspace T Λ}` is
a unilateral shift. -/
theorem twistedWoldSubspace_isUnilateralShift_restrict {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) (Λ : Finset (Fin n)) {i : Fin n} (hi : i ∈ Λ) :
    ((T i).restrict (twistedWoldSubspace_mapsTo hT.isTwistedContraction Λ i)).IsWoldShift :=
  isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mpr
    ⟨fun x y ↦ hT.1 i x.1 y.1,
      twistedWoldSubspace_isCompletelyNonUnitary_restrict hT.isTwistedContraction Λ hi⟩

/-- **Wold-type decomposition for $\mathcal{U}_n$-twisted isometries.** -/
theorem wold_type_multi_isometries {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) :
    Fintype.card (Finset (Fin n)) = 2 ^ n ∧
      (∀ (Λ : Finset (Fin n)) (i : Fin n),
        (twistedWoldSubspace T Λ).IsReducing (T i).toLinearMap) ∧
      IsHilbertSum ℂ (fun Λ : Finset (Fin n) ↦ ↥(twistedWoldSubspace T Λ))
        (fun Λ ↦ (twistedWoldSubspace T Λ).subtypeₗᵢ) ∧
      (∀ Λ : Finset (Fin n),
        twistedWoldSubspace T Λ =
          (⨆ k : (↥Λ → ℕ),
            (wanderingUnitaryCore T Λ).map (tuplePow T Λ k).toLinearMap).topologicalClosure ∧
          OrthogonalFamily ℂ
            (fun k : (↥Λ → ℕ) ↦ ↥((wanderingUnitaryCore T Λ).map (tuplePow T Λ k).toLinearMap))
            (fun _ ↦ Submodule.subtypeₗᵢ _)) ∧
      (∀ (Λ : Finset (Fin n)) (i : Fin n), i ∉ Λ →
        (T i).restrict (twistedWoldSubspace_mapsTo hT.isTwistedContraction Λ i) ∈
          unitary (↥(twistedWoldSubspace T Λ) →L[ℂ] ↥(twistedWoldSubspace T Λ))) ∧
      (∀ (Λ : Finset (Fin n)) (i : Fin n), i ∈ Λ →
        ((T i).restrict
          (twistedWoldSubspace_mapsTo hT.isTwistedContraction Λ i)).IsWoldShift) :=
  ⟨by simp, twistedWoldSubspace_isReducing hT.isTwistedContraction,
    twistedWoldSubspace_isHilbertSum hT.2,
    fun Λ ↦ ⟨twistedWoldSubspace_of_isometry hT Λ,
      wanderingUnitaryCore_orthogonalFamily_tuplePow hT Λ⟩,
    fun Λ _ hi ↦ twistedWoldSubspace_mem_unitary_restrict hT.isTwistedContraction Λ hi,
    fun Λ _ hi ↦ twistedWoldSubspace_isUnilateralShift_restrict hT Λ hi⟩

/-- **Uniqueness of the multivariable Wold-type decomposition for $\mathcal{U}_n$-twisted
isometries.** -/
theorem wold_type_multi_isometries_unique {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T)
    {M : Finset (Fin n) → Submodule ℂ H} [∀ Λ, CompleteSpace ↥(M Λ)]
    (hsum : IsHilbertSum ℂ (fun Λ ↦ ↥(M Λ)) (fun Λ ↦ (M Λ).subtypeₗᵢ))
    (hM_inv : ∀ Λ i, ∀ x ∈ M Λ, T i x ∈ M Λ) (hM_red : ∀ Λ i, (M Λ).IsReducing (T i).toLinearMap)
    (hu : ∀ Λ i, i ∉ Λ → (T i).restrict (hM_inv Λ i) ∈ unitary (↥(M Λ) →L[ℂ] ↥(M Λ)))
    (hshift : ∀ Λ i, i ∈ Λ → ((T i).restrict (hM_inv Λ i)).IsWoldShift) :
    ∀ Λ, M Λ = twistedWoldSubspace T Λ :=
  wold_type_multi_contractions_unique hT.isTwistedContraction hsum hM_inv hM_red hu
    fun Λ i hi ↦ (isWoldShift_iff_isometry_and_isCompletelyNonUnitary.mp (hshift Λ i hi)).2

end IsometryTheory

/-! ### 4. Concrete Non-Commuting $\mathcal{U}_n$-Twisted Isometry Witness -/

section NonVacuityWitness

/-- For every `n ≥ 2`, there exist a complex Hilbert space `H` and a non-commuting
$\mathcal{U}_n$-twisted isometry `T : Fin n → H →L[ℂ] H` (`T 0 ∘L T 1 ≠ T 1 ∘L T 0`) such that
every one of the $2^n$ Wold-type subspaces `twistedWoldSubspace T Λ` (`Λ : Finset (Fin n)`) is
nontrivial. -/
theorem exists_noncommuting_twistedIsometry_all_subspaces_nontrivial {n : ℕ} (hn : 2 ≤ n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : Fin n → H →L[ℂ] H), IsTwistedIsometry T ∧
        T ⟨0, by omega⟩ ∘L T ⟨1, by omega⟩ ≠ T ⟨1, by omega⟩ ∘L T ⟨0, by omega⟩ ∧
        ∀ Λ : Finset (Fin n), Nontrivial ↥(twistedWoldSubspace T Λ) := by
  let V : ∀ _ : Finset (Fin n), Fin n → HardySpace (Fin n) ℂ →L[ℂ] HardySpace (Fin n) ℂ :=
    fun B i ↦ if i ∈ B then coordShift (Fin n) ℂ i else 1
  have hV_iso : ∀ B : Finset (Fin n), IsTwistedIsometry (V B) := fun B ↦ by
    refine ⟨fun i ↦ ?_, isTwistedTuple_of_isDoublyCommuting ?_⟩
    · dsimp only [V]; split_ifs <;> [exact isometry_coordShift i; exact isometry_id]
    · rw [isDoublyCommuting_iff]
      have hadj1 : (1 : HardySpace (Fin n) ℂ →L[ℂ] HardySpace (Fin n) ℂ)† = 1 := star_one _
      refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩ <;> (dsimp only [V]; split_ifs <;>
        first | exact coordShift_comm i j | exact coordShift_doublyCommuting hij |
          simp [hadj1, comp_one_eq, one_comp_eq])
  have hV_norm : ∀ B i, ‖V B i‖ ≤ 1 := fun B i ↦ (hV_iso B).isTwistedContraction.1 i
  have hVad_norm : ∀ B i, ‖(V B i)†‖ ≤ 1 := fun B i ↦ by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hV_norm B i
  let T₁ : Fin n → lp (fun _ : Finset (Fin n) ↦ HardySpace (Fin n) ℂ) 2 →L[ℂ]
      lp (fun _ : Finset (Fin n) ↦ HardySpace (Fin n) ℂ) 2 :=
    fun i ↦ lp.mapCLM 2 (fun B ↦ V B i) zero_le_one (fun B ↦ hV_norm B i)
  have hT₁ : IsTwistedIsometry T₁ := IsTwistedIsometry.mapCLM hV_iso
  let eE := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ
  let X : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := eE.symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) ∘L
    eE.toContinuousLinearMap
  let Z : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := (1 : ℂ →L[ℂ] ℂ).withLpProdMap 2 (-1)
  have hX_apply : ∀ u : WithLp 2 (ℂ × ℂ), X u = WithLp.toLp 2 (u.snd, u.fst) := fun _ ↦ rfl
  have hZ_apply : ∀ u : WithLp 2 (ℂ × ℂ), Z u = WithLp.toLp 2 (u.fst, -u.snd) := fun u ↦ by
    rw [show Z u = ((1 : ℂ →L[ℂ] ℂ).withLpProdMap 2 (-1 : ℂ →L[ℂ] ℂ)) u from rfl,
      withLpProdMap_apply]; simp
  have hX_adj : X† = X := ((eq_adjoint_iff X X).mpr fun u v ↦ by
    rw [hX_apply, hX_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact add_comm _ _).symm
  have hZ_adj : Z† = Z := ((eq_adjoint_iff Z Z).mpr fun u v ↦ by
    rw [hZ_apply, hZ_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp).symm
  have hXX : X ∘L X = 1 := by
    apply ContinuousLinearMap.ext; intro u; apply WithLp.ofLp_injective 2; ext <;> simp [hX_apply]
  have hZZ : Z ∘L Z = 1 := by
    apply ContinuousLinearMap.ext; intro u; apply WithLp.ofLp_injective 2; ext <;> simp [hZ_apply]
  let W : Fin n → WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    fun i ↦ if i.val = 0 then X else if i.val = 1 then Z else 1
  let UW : Fin n → Fin n → WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    fun i j ↦ if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then -1 else 1
  have hUW_sa : ∀ i j, (UW i j)† = UW i j := fun i j ↦ by
    dsimp only [UW]; split_ifs <;> [rw [← star_eq_adjoint, star_neg, star_one]; exact star_one _]
  have hUW_twist : IsUnitaryTwist UW :=
    ⟨fun i j _ ↦ by
      dsimp only [UW]; split_ifs
      · rw [Unitary.mem_iff, star_neg, star_one, neg_mul_neg, one_mul]; exact ⟨rfl, rfl⟩
      · exact Submonoid.one_mem _,
     fun i j _ ↦ by rw [hUW_sa]; dsimp only [UW]; congr 1; exact propext (by tauto),
     fun i j k l _ _ ↦ by
      change UW i j * UW k l = UW k l * UW i j; dsimp only [UW]; split_ifs <;> simp⟩
  have hW_sa : ∀ i, (W i)† = W i := fun i ↦ by
    dsimp only [W]; split_ifs <;> [exact hX_adj; exact hZ_adj; exact star_one _]
  have hW_rel : ∀ i j : Fin n, i ≠ j → W i ∘L W j = UW i j ∘L W j ∘L W i := fun i j hij ↦ by
    have hval : i.val ≠ j.val := Fin.val_ne_of_ne hij
    apply ContinuousLinearMap.ext; intro u; apply WithLp.ofLp_injective 2; dsimp only [W, UW]
    split_ifs <;> first | omega | (ext <;> simp [hX_apply, hZ_apply])
  have hW_iso : IsTwistedIsometry W :=
    ⟨fun i ↦ by rw [isometry_iff_adjoint_comp_self, hW_sa]; dsimp only [W]
                split_ifs <;> [exact hXX; exact hZZ; exact one_comp_eq 1],
     UW, hUW_twist, hW_rel, fun i j hij ↦ by rw [hW_sa, hUW_sa]; exact hW_rel i j hij,
     fun _ _ _ _ ↦ by dsimp only [UW]; split_ifs <;> (ext v; simp)⟩
  let T := fun i : Fin n ↦ (T₁ i).withLpProdMap 2 (W i)
  have hT : IsTwistedIsometry T := hT₁.withLpProdMap hW_iso
  have hTsnd : ∀ i x, (T i x).snd = W i x.snd := fun i x ↦ by
    dsimp only [T]; rw [withLpProdMap_apply]; rfl
  refine ⟨_, inferInstance, inferInstance, inferInstance, T, hT, ?_, fun Λ ↦ ?_⟩
  · intro hcomm
    let u₀ : WithLp 2 (lp (fun _ : Finset (Fin n) ↦ HardySpace (Fin n) ℂ) 2 ×
        WithLp 2 (ℂ × ℂ)) := WithLp.toLp 2 (0, WithLp.toLp 2 (1, 0))
    have heval := congrArg (fun u ↦ u.snd.snd) (DFunLike.congr_fun hcomm u₀)
    have hW0 : W ⟨0, by omega⟩ = X := by simp [W]
    have hW1 : W ⟨1, by omega⟩ = Z := by simp [W]
    have hlhs : ((T ⟨0, by omega⟩ ∘L T ⟨1, by omega⟩) u₀).snd.snd = (1 : ℂ) := by
      rw [comp_apply, hTsnd, hTsnd, hW0, hW1]; dsimp only [u₀]; rw [hZ_apply, hX_apply]; simp
    have hrhs : ((T ⟨1, by omega⟩ ∘L T ⟨0, by omega⟩) u₀).snd.snd = (-1 : ℂ) := by
      rw [comp_apply, hTsnd, hTsnd, hW0, hW1]; dsimp only [u₀]; rw [hX_apply, hZ_apply]; simp
    rw [hlhs, hrhs] at heval; norm_num at heval
  · let f₀ : HardySpace (Fin n) ℂ := constVec (Fin n) (1 : ℂ)
    let g₀ : lp (fun _ : Finset (Fin n) ↦ HardySpace (Fin n) ℂ) 2 := lp.single 2 Λ f₀
    let w : WithLp 2 (lp (fun _ : Finset (Fin n) ↦ HardySpace (Fin n) ℂ) 2 ×
        WithLp 2 (ℂ × ℂ)) := WithLp.toLp 2 (g₀, 0)
    have hT₁_g₀ : ∀ i, T₁ i g₀ = lp.single 2 Λ (V Λ i f₀) :=
      fun i ↦ lp.mapCLM_single (fun B ↦ V B i) zero_le_one (fun B ↦ hV_norm B i) Λ f₀
    have hT₁_adj_g₀ : ∀ i, ((T₁ i)†) g₀ = lp.single 2 Λ (((V Λ i)†) f₀) := fun i ↦
      (congrArg (fun L ↦ L (lp.single 2 Λ f₀)) (lp.adjoint_mapCLM (fun B ↦ V B i) zero_le_one
        (fun B ↦ hV_norm B i) zero_le_one (fun B ↦ hVad_norm B i))).trans
        (lp.mapCLM_single (fun B ↦ (V B i)†) zero_le_one (fun B ↦ hVad_norm B i) Λ f₀)
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have h1 : f₀ = 0 := by
        simpa [w, g₀, lp.single_apply] using congrArg (fun g ↦ g Λ) (congrArg WithLp.fst hw0)
      have hn0 : ‖f₀‖ = 1 := by rw [norm_constVec, norm_one]
      rw [h1, norm_zero] at hn0; exact one_ne_zero hn0.symm
    have hw_mem : w ∈ twistedWoldSubspace T Λ := by
      rw [twistedWoldSubspace_eq_inf_iInf hT.2 Λ, Submodule.mem_inf]
      refine ⟨?_, ?_⟩ <;> rw [Submodule.mem_iInf] <;> intro i <;>
        rw [Submodule.mem_iInf] <;> intro hi
      · have hTi_w : T i w = w := by
          change ((T₁ i).withLpProdMap 2 (W i)) (WithLp.toLp 2 (g₀, 0)) = WithLp.toLp 2 (g₀, 0)
          rw [withLpProdMap_apply]; change WithLp.toLp 2 (T₁ i g₀, W i 0) = WithLp.toLp 2 (g₀, 0)
          rw [map_zero, hT₁_g₀, show V Λ i = 1 by simp [V, Finset.mem_compl.mp hi]]; rfl
        have hpow_w : ∀ m : ℕ, (T i ^ m) w = w := Nat.rec rfl fun _ ih ↦ by
          rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, hTi_w]
        rw [canonicalUnitarySubspace_of_isometry (hT.1 i), Submodule.mem_iInf]
        exact fun m ↦ ⟨w, hpow_w m⟩
      · have hVadj_f₀ : ((V Λ i)†) f₀ = 0 := by
          rw [show V Λ i = coordShift (Fin n) ℂ i by simp [V, hi]]
          dsimp only [f₀]; rw [constVec_def, coordShift_adjoint_monomialVec]; simp
        have hadj_w : ((T i)†) w = 0 := by
          set z := ((T i)†) w
          refine inner_self_eq_zero.mp (show ⟪z, ((T i)†) w⟫_ℂ = 0 by
            rw [adjoint_inner_left,
              show T i z = WithLp.toLp 2 (T₁ i z.fst, W i z.snd) from withLpProdMap_apply _ _ z,
              show w = WithLp.toLp 2 (g₀, 0) from rfl, WithLp.prod_inner_apply,
              inner_zero_left, add_zero, ← adjoint_inner_left (T₁ i),
              hT₁_adj_g₀ i, hVadj_f₀, lp.single_zero, inner_zero_left])
        rw [canonicalCnuSubspace_of_isometry (hT.1 i)]
        exact Submodule.le_topologicalClosure _
          (Submodule.mem_iSup_of_mem 0 ⟨w, hadj_w, by simp⟩)
    exact ⟨⟨⟨w, hw_mem⟩, 0, fun h ↦ hw_ne (congrArg Subtype.val h)⟩⟩

end NonVacuityWitness

end Papers.arxiv_2207_02115

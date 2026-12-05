module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Papers.arxiv_2207_14609.TwoLayerBreakpoints
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Parameter Independence of Normalized Two-Hidden-Layer ReLU Models (Theorem 3.16)

Formalizes Section 3.3 (**Theorem 3.16**) of Plonka, Riebe, and Kolomoitsev
(`arXiv:2207.14609`), showing that after normalizing $\mathbf{A}^{(1)} = \mathbf{1}$ and
$\mathbf{c}^{(2)} \in \{-1, 0, 1\}^{n_2}$, fixing any nonempty subset of the remaining
$n_1 n_2 + 2 n_2 + n_1 + 2$ real parameters strictly shrinks the two-hidden-layer model space.
Also provides the shared open-interval algebraic-independence and rational-field spline lemmas used
for three-hidden-layer parameter independence (`ThreeLayerIndependence.lean`).

## Main declarations

* `TwoHiddenRealCoord`, `card_twoHiddenRealCoord`, `twoHiddenCoordEval`, `twoHiddenRestrictedSpace`
* `exists_algInd_Ioo_singleton`, `strictMono_Ioo_two_mul`, `not_forall_mem_adjoin_of_fixed`,
  `sum_mul_ne_zero_of_algInd`, `IsFieldSpline`
* `twoHiddenSpace_eq_coordSpace`, `twoHiddenRestrictedSpace_ssubset` (**Theorem 3.16**)

* **Source correspondence & errata**: `Relu_spline.tex`, lines 851–880. Errata: None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix
open scoped Topology

/-! ### Real Parameter Coordinate Indexing and Restricted Submodels -/

/-- Finite coordinate index type for the $n_1 n_2 + 2 n_2 + n_1 + 2$ real parameters
$(c^{(3)}, b^{(3)}, \mathbf{b}^{(1)}, \mathbf{A}^{(2)}, \mathbf{A}^{(3)}, \mathbf{b}^{(2)})$ of
`\label{twol3a}`. -/
abbrev TwoHiddenRealCoord (n₁ n₂ : ℕ) : Type :=
  Bool ⊕ Fin n₁ ⊕ (Fin n₂ × Fin n₁) ⊕ Fin n₂ ⊕ Fin n₂

/-- Exact real parameter count $n_1 n_2 + 2 n_2 + n_1 + 2$ of `\label{twol3a}` in Theorem 3.16. -/
theorem card_twoHiddenRealCoord (n₁ n₂ : ℕ) :
    Fintype.card (TwoHiddenRealCoord n₁ n₂) = n₁ * n₂ + 2 * n₂ + n₁ + 2 := by
  simp only [TwoHiddenRealCoord, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin]; ring

/-- Evaluation of the normalized two-hidden-layer ReLU form `\label{twol3a}` at real parameter
vector `θ : TwoHiddenRealCoord n₁ n₂ → ℝ` and sign vector `c₂ : Fin n₂ → ℝ`. -/
noncomputable def twoHiddenCoordEval {n₁ n₂ : ℕ} (θ : TwoHiddenRealCoord n₁ n₂ → ℝ)
    (c₂ : Fin n₂ → ℝ) (t : ℝ) : ℝ :=
  twoHiddenEval (θ (.inl false)) (θ (.inl true)) (fun _ ↦ 1) (fun k ↦ θ (.inr (.inl k)))
    (Matrix.of fun j k ↦ θ (.inr (.inr (.inl (j, k)))))
    (fun j ↦ θ (.inr (.inr (.inr (.inl j))))) c₂ (fun j ↦ θ (.inr (.inr (.inr (.inr j))))) t

theorem twoHiddenCoordEval_def {n₁ n₂ : ℕ} (θ : TwoHiddenRealCoord n₁ n₂ → ℝ)
    (c₂ : Fin n₂ → ℝ) : twoHiddenCoordEval θ c₂ = twoHiddenEval (θ (.inl false)) (θ (.inl true))
      (fun _ ↦ 1) (fun k ↦ θ (.inr (.inl k))) (Matrix.of fun j k ↦ θ (.inr (.inr (.inl (j, k)))))
      (fun j ↦ θ (.inr (.inr (.inr (.inl j))))) c₂
      (fun j ↦ θ (.inr (.inr (.inr (.inr j))))) := by ext t; rfl

@[simp] theorem twoHiddenCoordEval_apply {n₁ n₂ : ℕ} (θ : TwoHiddenRealCoord n₁ n₂ → ℝ)
    (c₂ : Fin n₂ → ℝ) (t : ℝ) :
    twoHiddenCoordEval θ c₂ t = θ (.inl false) * t + θ (.inl true) +
      ∑ j : Fin n₂, θ (.inr (.inr (.inr (.inl j)))) * relu ((∑ k : Fin n₁,
        θ (.inr (.inr (.inl (j, k)))) * relu (t + θ (.inr (.inl k)))) +
          c₂ j * t + θ (.inr (.inr (.inr (.inr j))))) := by
  simp [twoHiddenCoordEval, twoHiddenEval_apply]

/-- Restricted two-hidden-layer submodel $\tilde{\mathcal{Y}}_{n_1,n_2}$ of Theorem 3.16
obtained by fixing all real coordinates in `S` to `θ₀`. -/
def twoHiddenRestrictedSpace (n₁ n₂ : ℕ) (S : Set (TwoHiddenRealCoord n₁ n₂))
    (θ₀ : TwoHiddenRealCoord n₁ n₂ → ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ (θ : TwoHiddenRealCoord n₁ n₂ → ℝ) (c₂ : Fin n₂ → ℝ),
    IsSignVector c₂ ∧ (∀ i ∈ S, θ i = θ₀ i) ∧ f = twoHiddenCoordEval θ c₂}

theorem twoHiddenRestrictedSpace_def (n₁ n₂ : ℕ) (S : Set (TwoHiddenRealCoord n₁ n₂))
    (θ₀ : TwoHiddenRealCoord n₁ n₂ → ℝ) : twoHiddenRestrictedSpace n₁ n₂ S θ₀ =
      {f | ∃ (θ : TwoHiddenRealCoord n₁ n₂ → ℝ) (c₂ : Fin n₂ → ℝ),
        IsSignVector c₂ ∧ (∀ i ∈ S, θ i = θ₀ i) ∧ f = twoHiddenCoordEval θ c₂} := by rfl

@[simp] theorem mem_twoHiddenRestrictedSpace_iff {n₁ n₂ : ℕ} {S : Set (TwoHiddenRealCoord n₁ n₂)}
    {θ₀ : TwoHiddenRealCoord n₁ n₂ → ℝ} {f : ℝ → ℝ} :
    f ∈ twoHiddenRestrictedSpace n₁ n₂ S θ₀ ↔ ∃ (θ : TwoHiddenRealCoord n₁ n₂ → ℝ)
      (c₂ : Fin n₂ → ℝ), IsSignVector c₂ ∧ (∀ i ∈ S, θ i = θ₀ i) ∧
        f = twoHiddenCoordEval θ c₂ := by rw [twoHiddenRestrictedSpace, Set.mem_ofPred_eq]

theorem twoHiddenRestrictedSpace_subset (n₁ n₂ : ℕ) (S : Set (TwoHiddenRealCoord n₁ n₂))
    (θ₀ : TwoHiddenRealCoord n₁ n₂ → ℝ) :
    twoHiddenRestrictedSpace n₁ n₂ S θ₀ ⊆ twoHiddenSpace n₁ n₂ := fun _ hf ↦
  let ⟨θ, c₂, _, _, h⟩ := mem_twoHiddenRestrictedSpace_iff.mp hf
  mem_twoHiddenSpace_iff.mpr ⟨_, _, _, _, _, _, _, _, h.trans (twoHiddenCoordEval_def θ c₂)⟩

/-! ### Open-Interval Algebraic Independence and Transcendence-Degree Engine -/

private lemma countable_adjoin {K : Type} [Field K] [Countable K] [Algebra K ℝ] {s : Set ℝ}
    (hs : s.Countable) : Countable ↥(IntermediateField.adjoin K s) :=
  Cardinal.mk_le_aleph0_iff.mp <| (IntermediateField.cardinalMk_adjoin_le K s).trans
    (by simp [Cardinal.mk_le_aleph0, Cardinal.le_aleph0_iff_set_countable.mpr hs])

private lemma exists_algInd_fin_Ioo (K : Type) [Field K] [Countable K] [Algebra K ℝ] :
    ∀ (d : ℕ) {B : Fin d → ℝ × ℝ}, (∀ i, (B i).1 < (B i).2) →
      ∃ η : Fin d → ℝ, (∀ i, η i ∈ Set.Ioo (B i).1 (B i).2) ∧ AlgebraicIndependent K η
  | 0, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i,
      algebraicIndependent_empty_type_iff.mpr (RingHom.injective (algebraMap K ℝ))⟩
  | d + 1, B, hlt => by
      obtain ⟨η₀, hη₀, hη₀_ind⟩ := exists_algInd_fin_Ioo K d fun i : Fin d ↦ hlt i.castSucc
      have := countable_adjoin (K := K) (Set.countable_range η₀)
      have hnc : ¬ (Set.Ioo (B (Fin.last d)).1 (B (Fin.last d)).2).Countable := by
        rw [Cardinal.Real.Ioo_countable_iff]; exact not_le_of_gt (hlt (Fin.last d))
      rcases Set.not_subset.mp fun h ↦
          hnc ((Algebraic.countable ↥(IntermediateField.adjoin K (Set.range η₀)) ℝ).mono h) with
        ⟨a, ha_mem, ha_tr⟩
      have hsum := hη₀_ind.sumElim (algebraicIndependent_unique_type_iff (x := fun _ : Unit ↦ a).mpr
        ((IntermediateField.transcendental_adjoin_iff (F := K) (s := Set.range η₀)).mp ha_tr))
      let emb : Fin (d + 1) → Unit ⊕ Fin d := Fin.lastCases (Sum.inl ()) Sum.inr
      have hemb : Function.Injective emb := Function.LeftInverse.injective
        (g := Sum.elim (fun _ ↦ Fin.last d) Fin.castSucc) <|
        Fin.lastCases (by simp [emb]) (fun j ↦ by simp [emb])
      have hcomp : Sum.elim (fun _ : Unit ↦ a) η₀ ∘ emb = Fin.snoc η₀ a :=
        funext <| Fin.lastCases (by simp [emb]) (fun j ↦ by simp [emb])
      exact ⟨Fin.snoc η₀ a, Fin.lastCases (by simpa using ha_mem) (fun j ↦ by simpa using hη₀ j),
        hcomp ▸ hsum.comp emb hemb⟩

/-- Existence of algebraically independent reals over `ℚ(v₀)` inside prescribed open intervals
`(B i).1, (B i).2`. -/
theorem exists_algInd_Ioo_singleton {ι : Type} [Finite ι] (v₀ : ℝ) {B : ι → ℝ × ℝ}
    (hlt : ∀ i, (B i).1 < (B i).2) : ∃ η : ι → ℝ,
      (∀ i, η i ∈ Set.Ioo (B i).1 (B i).2) ∧
        AlgebraicIndependent ↥(IntermediateField.adjoin ℚ {v₀}) η := by
  have := countable_adjoin (K := ℚ) (Set.countable_singleton v₀)
  let _ := Fintype.ofFinite ι; let e := Fintype.equivFin ι
  obtain ⟨η₀, hη₀_mem, hη₀_ind⟩ := exists_algInd_fin_Ioo ↥(IntermediateField.adjoin ℚ {v₀})
    (Fintype.card ι) fun m ↦ hlt (e.symm m)
  exact ⟨η₀ ∘ e, fun i ↦ by simpa using hη₀_mem (e i), hη₀_ind.comp e e.injective⟩

/-- Any family `x : Fin n → ℝ` with `x k ∈ (2*k + 1, 2*k + 2)` is strictly increasing. -/
theorem strictMono_Ioo_two_mul {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ k : Fin n, x k ∈ Set.Ioo (2 * (k.val : ℝ) + 1) (2 * (k.val : ℝ) + 2)) :
    StrictMono x := fun k₁ k₂ hk ↦ by
  have : (k₁.val : ℝ) + 1 ≤ k₂.val := by exact_mod_cast hk
  linarith [(hx k₁).2, (hx k₂).1]

/-- Transcendence-degree obstruction: `Fintype.card ι` algebraically independent reals over
`ℚ(v₀)` cannot all lie in `ℚ(range θ)` when `Fintype.card α = Fintype.card ι` and `θ i₀ = v₀`. -/
theorem not_forall_mem_adjoin_of_fixed {α ι : Type} [Fintype α] [Fintype ι] {i₀ : α}
    {v₀ : ℝ} {η : ι → ℝ} (h_ind : AlgebraicIndependent ↥(IntermediateField.adjoin ℚ {v₀}) η)
    (hcard : Fintype.card α = Fintype.card ι) {θ : α → ℝ} (hfix : θ i₀ = v₀) :
    ¬ ∀ u : ι, η u ∈ IntermediateField.adjoin ℚ (Set.range θ) := by
  classical
  intro hall; let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {v₀}
  let RestIdx := {i : α // i ≠ i₀}; let rest : RestIdx → ℝ := fun u ↦ θ u.1
  let E_K : IntermediateField ↥K ℝ := IntermediateField.adjoin ↥K (Set.range rest)
  have hle : IntermediateField.adjoin ℚ (Set.range θ) ≤ E_K.restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; change θ i ∈ E_K
    by_cases hi : i = i₀
    · exact hi ▸ hfix ▸ IntermediateField.adjoin.algebraMap_mem ↥K _
        ⟨v₀, IntermediateField.subset_adjoin ℚ _ rfl⟩
    · exact IntermediateField.subset_adjoin ↥K (Set.range rest) ⟨⟨i, hi⟩, rfl⟩
  let g : RestIdx → E_K := fun j ↦ ⟨rest j, IntermediateField.subset_adjoin ↥K _ ⟨j, rfl⟩⟩
  have hcomp : E_K.val.comp (MvPolynomial.aeval g) = MvPolynomial.aeval rest := by ext j; simp [g]
  have hm (p : MvPolynomial RestIdx ↥K) :
      E_K.val (MvPolynomial.aeval g p) = MvPolynomial.aeval rest p := AlgHom.congr_fun hcomp p
  have htop : IntermediateField.adjoin ↥K (Set.range g) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    rcases (IntermediateField.mem_adjoin_range_iff ↥K rest z.1).mp z.2 with ⟨r, s, hrs⟩
    exact (IntermediateField.mem_adjoin_range_iff ↥K g z).mpr
      ⟨r, s, Subtype.ext (hrs.trans (by rw [← hm r, ← hm s]; rfl))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ↥K (Set.range g)) E_K :=
    (IntermediateField.isAlgebraic_adjoin_iff_top (F := ↥K) (s := Set.range g)).mp
      (htop ▸ (inferInstance : Algebra.IsAlgebraic (⊤ : IntermediateField ↥K E_K) E_K))
  have htr_le : Algebra.trdeg ↥K E_K ≤ Fintype.card RestIdx :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk ↥K (Set.range g)).trans
      (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype RestIdx))
  have htr_ge : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg ↥K E_K := by
    simpa [Cardinal.mk_fintype ι] using
      ((AlgHom.algebraicIndependent_iff E_K.val Subtype.val_injective).mp h_ind :
        AlgebraicIndependent ↥K fun u ↦ (⟨η u, hle (hall u)⟩ : E_K)).cardinalMk_le_trdeg
  have hrest_lt : Fintype.card RestIdx < Fintype.card ι := by
    have := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have h1 : Fintype.card {i : α // i = i₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun y ↦ Subtype.ext y.2⟩
    rw [Fintype.card_subtype_compl (fun i : α ↦ i = i₀), h1, ← hcard]; omega
  exact absurd (Nat.cast_le.mp (htr_ge.trans htr_le)) (not_le_of_gt hrest_lt)

/-- An `F`-linear combination of `F`-algebraically independent reals with a nonzero coefficient
cannot vanish. -/
theorem sum_mul_ne_zero_of_algInd {F : Type} [Field F] [Algebra F ℝ] {n : ℕ} {a : Fin n → ℝ}
    (ha : AlgebraicIndependent F a) {s : Fin n → ℝ} (hs_F : ∀ r, ∃ c : F, algebraMap F ℝ c = s r)
    {r₀ : Fin n} (hr₀ : s r₀ ≠ 0) : ∑ r : Fin n, a r * s r ≠ 0 := by
  classical
  choose c hc using hs_F; intro hsum
  have hlin : ∑ r : Fin n, c r • a r = 0 := by simpa [Algebra.smul_def, hc, mul_comm] using hsum
  exact hr₀ (by
    rw [← hc r₀, Fintype.linearIndependent_iff.mp ha.linearIndependent c hlin r₀, map_zero])

/-! ### Field Rationality of CPL Splines and ReLU Network Outputs -/

private lemma abs_mem_field (F : IntermediateField ℚ ℝ) {a : ℝ} (ha : a ∈ F) : |a| ∈ F :=
  (le_total 0 a).elim (fun h ↦ by rwa [abs_of_nonneg h])
    (fun h ↦ by rw [abs_of_nonpos h]; exact neg_mem ha)

private lemma relu_mem_field (F : IntermediateField ℚ ℝ) {a : ℝ} (ha : a ∈ F) : relu a ∈ F :=
  (le_total 0 a).elim (fun h ↦ by rwa [relu_of_nonneg h])
    (fun h ↦ by rw [relu_of_nonpos h]; exact zero_mem F)

/-- Every entry of a sign-normalized vector `c : Fin n → ℝ` lies in any field `F :
IntermediateField ℚ ℝ`. -/
theorem signVector_mem_field (F : IntermediateField ℚ ℝ) {n : ℕ} {c : Fin n → ℝ}
    (hc : IsSignVector c) (j : Fin n) : c j ∈ F := by
  rcases isSignVector_iff.mp hc j with h | h | h <;> rw [h]
  exacts [neg_mem (one_mem F), zero_mem F, one_mem F]

/-- Predicate expressing that `f : ℝ → ℝ` is represented as a CPL spline whose affine coefficients,
knots, and weights all lie in a subfield `F : IntermediateField ℚ ℝ`. -/
def IsFieldSpline (F : IntermediateField ℚ ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (q₁ q₀ : ℝ) (z w : Fin N → ℝ),
    StrictMono z ∧ q₁ ∈ F ∧ q₀ ∈ F ∧ (∀ i, z i ∈ F) ∧ (∀ i, w i ∈ F) ∧ f = cplSplineEval q₁ q₀ z w

theorem isFieldSpline_def (F : IntermediateField ℚ ℝ) (f : ℝ → ℝ) :
    IsFieldSpline F f = (∃ (N : ℕ) (q₁ q₀ : ℝ) (z w : Fin N → ℝ),
      StrictMono z ∧ q₁ ∈ F ∧ q₀ ∈ F ∧ (∀ i, z i ∈ F) ∧ (∀ i, w i ∈ F) ∧
        f = cplSplineEval q₁ q₀ z w) := by rfl

/-- A finite sum of shifted ReLUs with coefficients and knots in `F` defines an `IsFieldSpline F`.
-/
theorem isFieldSpline_of_sum {ι : Type*} [Fintype ι] (F : IntermediateField ℚ ℝ)
    {q₁ q₀ : ℝ} (hq₁ : q₁ ∈ F) (hq₀ : q₀ ∈ F) {z w : ι → ℝ} (hz : ∀ i, z i ∈ F)
    (hw : ∀ i, w i ∈ F) :
    IsFieldSpline F (fun t ↦ q₁ * t + q₀ + ∑ i : ι, w i * relu (t - z i)) := by
  obtain ⟨N, _, z', w', hz', hrange, hw', heq⟩ :=
    exists_cplSplineEval_of_finset_sum Finset.univ q₁ q₀ z w
  refine ⟨N, q₁, q₀, z', w', hz', hq₁, hq₀, fun u ↦ ?_, fun u ↦ hw' u ▸ sum_mem fun _ _ ↦ hw _, heq⟩
  have hu : z' u ∈ Set.range z' := ⟨u, rfl⟩
  rw [hrange, Finset.mem_coe, Finset.mem_image] at hu; rcases hu with ⟨i, _, hi⟩; exact hi ▸ hz i

/-- Composition with ReLU preserves `IsFieldSpline F`. -/
theorem IsFieldSpline.relu_comp {F : IntermediateField ℚ ℝ} {f : ℝ → ℝ}
    (hf : IsFieldSpline F f) : IsFieldSpline F (fun t ↦ relu (f t)) := by
  rcases hf with ⟨N, q₁, q₀, z, w, hz_mono, hq₁, hq₀, hz, hw, rfl⟩
  have hsl (ν : Fin (N + 1)) : splineSlope q₁ w ν ∈ F :=
    splineSlope_def q₁ w ν ▸ add_mem hq₁ (sum_mem fun k _ ↦ hw k)
  have hint (ν : Fin (N + 1)) : splineIntercept q₀ z w ν ∈ F :=
    splineIntercept_def q₀ z w ν ▸ sub_mem hq₀ (sum_mem fun k _ ↦ mul_mem (hw k) (hz k))
  have hfun : (fun t ↦ relu (cplSplineEval q₁ q₀ z w t)) = fun t ↦
      reluCompSlope q₁ * t + reluCompIntercept q₁ q₀ + ∑ i : Fin N ⊕ Fin (N + 1),
        Sum.elim (reluCompOldWeight q₁ q₀ z w) (reluCompNewWeight q₁ q₀ z w) i *
          relu (t - Sum.elim z (reluCompZeroKnot q₁ q₀ z w) i) := by
    ext t; rw [relu_comp_cplSplineEval q₁ q₀ hz_mono w t, Fintype.sum_sum_type]; simp [add_assoc]
  rw [hfun]
  refine isFieldSpline_of_sum F
    (by rw [reluCompSlope_def]; exact neg_mem (relu_mem_field F (neg_mem hq₁)))
    (by rw [reluCompIntercept_def]; split_ifs; exacts [hq₀, relu_mem_field F hq₀, zero_mem F])
    (by rintro (k | ν); · exact hz k
        · simp only [Sum.elim_inr]; rw [reluCompZeroKnot_def]; split_ifs
          exacts [div_mem (neg_mem (hint ν)) (hsl ν), zero_mem F])
    (by rintro (k | ν)
        · simp only [Sum.elim_inl]; rw [reluCompOldWeight_def]; dsimp only; split_ifs
          exacts [hw k, add_mem (relu_mem_field F (hsl k.succ))
            (relu_mem_field F (neg_mem (hsl k.castSucc))), zero_mem F]
        · simp only [Sum.elim_inr]; rw [reluCompNewWeight_def]; split_ifs
          · by_cases h2 : reluCompZeroKnot q₁ q₀ z w ν ∈ knotCell z ν
            · rw [Set.indicator_of_mem h2]; exact abs_mem_field F (hsl ν)
            · rw [Set.indicator_of_notMem h2]; exact zero_mem F
          · exact zero_mem F)

/-- An `F`-affine combination of `IsFieldSpline F` functions is again `IsFieldSpline F`. -/
theorem IsFieldSpline.affine_sum {ι : Type*} [Fintype ι] {F : IntermediateField ℚ ℝ}
    {c b : ℝ} (hc : c ∈ F) (hb : b ∈ F) {A : ι → ℝ} (hA : ∀ j, A j ∈ F)
    {g : ι → ℝ → ℝ} (hg : ∀ j, IsFieldSpline F (g j)) :
    IsFieldSpline F (fun t ↦ c * t + b + ∑ j : ι, A j * g j t) := by
  choose N q₁ q₀ z w _ hq₁ hq₀ hz hw hgeq using hg
  have hfun : (fun t ↦ c * t + b + ∑ j : ι, A j * g j t) = fun t ↦
      (c + ∑ j : ι, A j * q₁ j) * t + (b + ∑ j : ι, A j * q₀ j) +
        ∑ p : (Σ j : ι, Fin (N j)), (A p.1 * w p.1 p.2) * relu (t - z p.1 p.2) := by
    ext t; simp_rw [hgeq, cplSplineEval_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      ← mul_assoc]
    rw [Fintype.sum_sigma]; linarith [(Finset.sum_mul Finset.univ (fun j ↦ A j * q₁ j) t).symm]
  rw [hfun]
  exact isFieldSpline_of_sum F (add_mem hc (sum_mem fun j _ ↦ mul_mem (hA j) (hq₁ j)))
    (add_mem hb (sum_mem fun j _ ↦ mul_mem (hA j) (hq₀ j)))
    (fun p ↦ hz p.1 p.2) (fun p ↦ mul_mem (hA p.1) (hw p.1 p.2))

/-- Every active breakpoint of an `IsFieldSpline F` function belongs to `F`. -/
theorem IsFieldSpline.activeBreakpoint_mem {F : IntermediateField ℚ ℝ} {f : ℝ → ℝ}
    (hf : IsFieldSpline F f) {u : ℝ} (hu : u ∈ activeBreakpointSet f) : u ∈ F := by
  rcases hf with ⟨_, q₁, q₀, z, w, hz_mono, _, _, hz, _, rfl⟩
  rw [activeBreakpointSet_cplSplineEval q₁ q₀ hz_mono.injective w] at hu
  rcases hu with ⟨k, _, rfl⟩; exact hz k

/-- Every slope jump of an `IsFieldSpline F` function belongs to `F`. -/
theorem IsFieldSpline.slopeJump_mem {F : IntermediateField ℚ ℝ} {f : ℝ → ℝ}
    (hf : IsFieldSpline F f) (u : ℝ) : slopeJump f u ∈ F := by
  rcases hf with ⟨_, _, _, _, w, _, _, _, _, hw, rfl⟩
  rw [slopeJump_cplSplineEval]; exact sum_mem fun k _ ↦ hw k

/-- If an `IsFieldSpline F` function equals `Q₁ * t + Q₀` below `B`, then `Q₁ ∈ F` and `Q₀ ∈ F`.
-/
theorem IsFieldSpline.asymptotic_mem {F : IntermediateField ℚ ℝ} {f : ℝ → ℝ}
    (hf : IsFieldSpline F f) {Q₁ Q₀ B : ℝ} (haff : ∀ t < B, f t = Q₁ * t + Q₀) :
    Q₁ ∈ F ∧ Q₀ ∈ F := by
  rcases hf with ⟨N, r₁, r₀, z, w, hz_mono, hr₁, hr₀, _, _, rfl⟩
  let B₀ : ℝ := if h : 0 < N then min B (z ⟨0, h⟩) else B
  have hB₀_le : B₀ ≤ B := by dsimp only [B₀]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hB₀_z (k : Fin N) : B₀ ≤ z k := by
    have hpos : 0 < N := Nat.zero_lt_of_lt k.isLt; simp only [B₀, hpos, ↓reduceDIte]
    exact (min_le_right B (z ⟨0, hpos⟩)).trans (hz_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have he t (ht : t < B₀) : r₁ * t + r₀ = Q₁ * t + Q₀ := by
    rw [← cplSplineEval_eq_affine_below r₁ r₀ z w fun k ↦ by linarith [hB₀_z k],
      haff t (lt_of_lt_of_le ht hB₀_le)]
  have h1 := he (B₀ - 1) (by linarith); have h2 := he (B₀ - 2) (by linarith)
  have hQ₁ : Q₁ = r₁ := by linarith
  exact ⟨hQ₁ ▸ hr₁, (show Q₀ = r₀ by rw [hQ₁] at h1; linarith) ▸ hr₀⟩

/-- Slope jump at a knot `z i₀` of an affine linear combination of injective shifted ReLUs. -/
theorem slopeJump_affine_sum_relu {ι : Type*} [Fintype ι] (q₁ q₀ : ℝ) {z : ι → ℝ}
    (hz : Function.Injective z) (w : ι → ℝ) (i₀ : ι) :
    slopeJump (fun t ↦ q₁ * t + q₀ + ∑ i : ι, w i * relu (t - z i)) (z i₀) = w i₀ := by
  let e := Fintype.equivFin ι
  have heq : (fun t ↦ q₁ * t + q₀ + ∑ i : ι, w i * relu (t - z i)) =
      cplSplineEval q₁ q₀ (z ∘ e.symm) (w ∘ e.symm) := by
    ext t; rw [cplSplineEval_apply, ← Equiv.sum_comp e.symm fun i ↦ w i * relu (t - z i)]; rfl
  rw [heq, show z i₀ = (z ∘ e.symm) (e i₀) by simp,
    slopeJump_cplSplineEval_knot q₁ q₀ (hz.comp e.symm.injective)]
  simp

/-- Any normalized two-hidden-layer ReLU evaluation with parameters in `F` is an `IsFieldSpline F`.
-/
theorem isFieldSpline_twoHidden {n₁ n₂ : ℕ} (F : IntermediateField ℚ ℝ)
    {c₃ b₃ : ℝ} (hc₃ : c₃ ∈ F) (hb₃ : b₃ ∈ F) {b₁ : Fin n₁ → ℝ} (hb₁ : ∀ k, b₁ k ∈ F)
    {A₂ : Matrix (Fin n₂) (Fin n₁) ℝ} (hA₂ : ∀ j k, A₂ j k ∈ F) {A₃ c₂ b₂ : Fin n₂ → ℝ}
    (hA₃ : ∀ j, A₃ j ∈ F) (hc₂ : IsSignVector c₂) (hb₂ : ∀ j, b₂ j ∈ F) :
    IsFieldSpline F (twoHiddenEval c₃ b₃ (fun _ ↦ 1) b₁ A₂ A₃ c₂ b₂) := by
  have heq : twoHiddenEval c₃ b₃ (fun _ ↦ 1) b₁ A₂ A₃ c₂ b₂ = fun t ↦ c₃ * t + b₃ +
      ∑ j : Fin n₂, A₃ j * relu (c₂ j * t + b₂ j + ∑ k : Fin n₁, A₂ j k * relu (t - (-b₁ k))) := by
    ext t; rw [twoHiddenEval_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; simp only [one_mul, sub_neg_eq_add]; ring
  rw [heq]
  exact IsFieldSpline.affine_sum hc₃ hb₃ hA₃ fun j ↦ (isFieldSpline_of_sum F
    (signVector_mem_field F hc₂ j) (hb₂ j) (fun k ↦ neg_mem (hb₁ k)) (fun k ↦ hA₂ j k)).relu_comp

/-- Active-breakpoint characterization for an affine sum of `IsFieldSpline F` summands in terms of
their slope jumps. -/
theorem activeBreakpoint_affine_sum_iff {ι : Type*} [Fintype ι] {F : IntermediateField ℚ ℝ}
    (c b : ℝ) (A : ι → ℝ) {g : ι → ℝ → ℝ} (hg : ∀ j, IsFieldSpline F (g j)) (z : ℝ) :
    z ∈ activeBreakpointSet (fun t ↦ c * t + b + ∑ j : ι, A j * g j t) ↔
      ∑ j : ι, A j * slopeJump (g j) z ≠ 0 := by
  have hg_top j : IsFieldSpline ⊤ (g j) :=
    let ⟨N, q₁, q₀, y, w, hy, _, _, _, _, h⟩ := hg j
    ⟨N, q₁, q₀, y, w, hy, trivial, trivial, fun _ ↦ trivial, fun _ ↦ trivial, h⟩
  rcases IsFieldSpline.affine_sum (F := ⊤) trivial trivial (fun _ ↦ trivial) hg_top with
    ⟨_, q₁, q₀, y, w, _, _, _, _, _, heq⟩
  rw [mem_activeBreakpointSet_iff, heq, isActiveBreakpoint_cplSplineEval_iff_slopeJump, ← heq]
  choose _ q₁' q₀' y' w' _ _ _ _ _ hgeq using hg
  have hd_aff : HasDerivAt (fun t : ℝ ↦ c * t + b) c z := by
    simpa [mul_one] using ((hasDerivAt_id z).const_mul c).add_const b
  have hR := hd_aff.hasDerivWithinAt.fun_add (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
    (by rw [hgeq j, rightSlope_cplSplineEval]; exact hasDerivWithinAt_Ioi_cplSplineEval _ _ _ _ z :
      HasDerivWithinAt (g j) (rightSlope (g j) z) (Set.Ioi z) z).const_mul (A j))
  have hL := hd_aff.hasDerivWithinAt.fun_add (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦
    (by rw [hgeq j, leftSlope_cplSplineEval]; exact hasDerivWithinAt_Iio_cplSplineEval _ _ _ _ z :
      HasDerivWithinAt (g j) (leftSlope (g j) z) (Set.Iio z) z).const_mul (A j))
  rw [slopeJump_def, rightSlope_def, leftSlope_def, hR.derivWithin (uniqueDiffWithinAt_Ioi z),
    hL.derivWithin (uniqueDiffWithinAt_Iio z)]
  simp only [slopeJump_def, mul_sub, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]

/-! ### Theorem 3.16: Two-Hidden-Layer Parameter Independence -/

/-- **Theorem 3.16, Part 1**: Every function
$f_3 \in \mathcal{Y}_{n_1,n_2}$ admits the normalized representation `\label{twol3a}` with
$n_1 n_2 + 2 n_2 + n_1 + 2$ real coordinates (`TwoHiddenRealCoord n₁ n₂`) and one sign vector
$\mathbf{c}^{(2)} \in \{-1, 0, 1\}^{n_2}$. -/
theorem twoHiddenSpace_eq_coordSpace (n₁ n₂ : ℕ) :
    twoHiddenSpace n₁ n₂ = twoHiddenRestrictedSpace n₁ n₂ ∅ 0 := by
  refine Set.Subset.antisymm (fun f hf ↦ ?_) (twoHiddenRestrictedSpace_subset n₁ n₂ ∅ 0)
  rw [twoHiddenSpace_eq_signNormalizedSpace] at hf
  rcases hf with ⟨c₃, b₃, x, A₂, A₃, c₂, b₂, _, hc₂, rfl⟩
  let θ : TwoHiddenRealCoord n₁ n₂ → ℝ := fun
    | .inl false => c₃ | .inl true => b₃ | .inr (.inl k) => -x k
    | .inr (.inr (.inl p)) => A₂ p.1 p.2 | .inr (.inr (.inr (.inl j))) => A₃ j
    | .inr (.inr (.inr (.inr j))) => b₂ j
  refine mem_twoHiddenRestrictedSpace_iff.mpr ⟨θ, c₂, hc₂, fun _ h ↦ False.elim h, ?_⟩
  ext t; simp [twoHiddenNormEval_apply, twoHiddenCoordEval_apply, θ, sub_eq_add_neg]

private lemma exists_twoHidden_notMem_two_le {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂)
    {S : Set (TwoHiddenRealCoord n₁ n₂)} (hS : S.Nonempty) (θ₀ : TwoHiddenRealCoord n₁ n₂ → ℝ) :
    ∃ f₃ ∈ twoHiddenSpace n₁ n₂, f₃ ∉ twoHiddenRestrictedSpace n₁ n₂ S θ₀ := by
  classical
  rcases hS with ⟨i₀, hi₀⟩
  let Idx := Bool ⊕ Fin n₁ ⊕ (Fin n₂ × Fin (n₁ + 1)) ⊕ Fin n₂
  let B : Idx → ℝ × ℝ
    | .inl _ => (1, 2) | .inr (.inl k) => (2 * (k.val : ℝ) + 1, 2 * (k.val : ℝ) + 2)
    | .inr (.inr (.inl (j, ν))) => Fin.cases (-(2 * (j.val : ℝ) + 2), -(2 * (j.val : ℝ) + 1))
        (fun k ↦ (2 * (k.val : ℝ) + 2 + ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2),
          2 * (k.val : ℝ) + 2 + ((j.val : ℝ) + 2) / ((n₂ : ℝ) + 2))) ν
    | .inr (.inr (.inr j)) => if Even (j.val + 1) then (1, 2) else (-2, -1)
  obtain ⟨η, hη_mem, hη_ind⟩ := exists_algInd_Ioo_singleton (θ₀ i₀) (B := B) fun u ↦ by
    rcases u with b | k | ⟨j, ν⟩ | j <;> dsimp only [B]
    · norm_num
    · linarith
    · refine Fin.cases (by simp only [Fin.cases_zero]; linarith) (fun k ↦ ?_) ν
      simp only [Fin.cases_succ]
      linarith [div_lt_div_of_pos_right (a := (j.val : ℝ) + 1) (b := (j.val : ℝ) + 2)
        (by linarith) (by positivity : (0 : ℝ) < (n₂ : ℝ) + 2)]
    · split_ifs <;> norm_num
  let c₃ := η (.inl false); let b₃ := η (.inl true); let x : Fin n₁ → ℝ := fun k ↦ η (.inr (.inl k))
  let x₂ : Fin n₂ → Fin (n₁ + 1) → ℝ := fun j ν ↦ η (.inr (.inr (.inl (j, ν))))
  let A₃ : Fin n₂ → ℝ := fun j ↦ η (.inr (.inr (.inr j)))
  have hx : StrictMono x := strictMono_Ioo_two_mul fun k ↦ hη_mem (.inr (.inl k))
  have hcell j ν : x₂ j ν ∈ knotCell x ν := by
    rw [mem_knotCell_iff]; refine Fin.cases ?_ (fun k ↦ ?_) ν
    · refine ⟨fun m hm ↦ by simp at hm, fun m _ ↦ ?_⟩
      have h1 := (hη_mem (.inr (.inr (.inl (j, 0))))).2
      have h2 := (hη_mem (.inr (.inl m))).1; simp only [B, Fin.cases_zero] at h1 h2
      linarith [show (0 : ℝ) ≤ j.val from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ m.val from Nat.cast_nonneg _]
    · have hj := hη_mem (.inr (.inr (.inl (j, k.succ)))); simp only [B, Fin.cases_succ] at hj
      have hpos : (0 : ℝ) < (n₂ : ℝ) + 2 := by positivity
      have hlt1 : ((j.val : ℝ) + 2) / ((n₂ : ℝ) + 2) < 1 := by
        rw [div_lt_one hpos]; linarith [show (j.val : ℝ) < n₂ by exact_mod_cast j.isLt]
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · have : (m.val : ℝ) ≤ k.val := by exact_mod_cast Nat.le_of_lt_succ hm
        linarith [(hη_mem (.inr (.inl m))).2, hj.1,
          div_pos (by positivity : (0 : ℝ) < (j.val : ℝ) + 1) hpos]
      · have : (k.val : ℝ) + 1 ≤ m.val := by exact_mod_cast hm
        linarith [(hη_mem (.inr (.inl m))).1, hj.2]
  have hdist ν j₁ j₂ (heq : x₂ j₁ ν = x₂ j₂ ν) : j₁ = j₂ :=
    (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (hη_ind.injective heq))))).1
  have hA₃_sign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin n₂, Real.sign (A₃ j) = s * (-1 : ℝ) ^ (j.val + 1) := ⟨1, Or.inl rfl, fun j ↦ by
    have hj := hη_mem (.inr (.inr (.inr j))); dsimp only [B] at hj
    by_cases hev : Even (j.val + 1) <;> simp only [hev, ↓reduceIte] at hj
    · rw [Real.sign_of_pos (by linarith [hj.1]), hev.neg_one_pow, mul_one]
    · rw [Real.sign_of_neg (by linarith [hj.2]),
        (Nat.not_even_iff_odd.mp hev).neg_one_pow, one_mul]⟩
  have hthm := constructedTwoHidden_maximal_breakpoints hn₂ c₃ b₃ hx hcell hdist hA₃_sign
  let c₂ := constructedTwoHiddenC2 n₂; let b₂ := constructedTwoHiddenB2 x₂
  let A₂ := constructedTwoHiddenA2 x x₂; let f₃ := twoHiddenNormEval c₃ b₃ x A₂ A₃ c₂ b₂
  refine ⟨f₃, hthm.1.1, fun hf_res ↦ ?_⟩
  rcases mem_twoHiddenRestrictedSpace_iff.mp hf_res with ⟨θ, c₂', hc₂', hθ_fix, hf_eq⟩
  let F := IntermediateField.adjoin ℚ (Set.range θ)
  have hθ i : θ i ∈ F := IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  have hf_field : IsFieldSpline F f₃ := by
    rw [hf_eq, twoHiddenCoordEval_def]
    exact isFieldSpline_twoHidden F (hθ _) (hθ _) (fun _ ↦ hθ _) (fun _ _ ↦ hθ _)
      (fun _ ↦ hθ _) hc₂' (fun _ ↦ hθ _)
  have hx_mem k : x k ∈ F := hf_field.activeBreakpoint_mem (hthm.2.2.2.2.2.1 ▸ Or.inl ⟨k, rfl⟩)
  have hx₂_mem j ν : x₂ j ν ∈ F :=
    hf_field.activeBreakpoint_mem (hthm.2.2.2.2.2.1 ▸ Or.inr ⟨j, ν, rfl⟩)
  have hA₃_mem (j : Fin n₂) : A₃ j ∈ F := by
    let z_all := Sum.elim x (fun p : Fin n₂ × Fin (n₁ + 1) ↦ x₂ p.1 p.2)
    let w_all := Sum.elim (twoHiddenSplineAlpha1 x A₂ A₃ c₂ b₂)
      (fun p : Fin n₂ × Fin (n₁ + 1) ↦ twoHiddenSplineAlpha2 x A₂ A₃ c₂ b₂ p.1 p.2)
    have hz_inj : Function.Injective z_all := by
      simpa only [z_all, hthm.1.2] using
        (maximal_breakpoints_twoHiddenNormEval hx hthm.2.2.2.2.2.2).2.2.1
    have hf₃_sum : f₃ = fun t ↦ twoHiddenSplineQ1 c₃ A₃ c₂ * t + twoHiddenSplineQ0 b₃ A₃ c₂ b₂ +
        ∑ i, w_all i * relu (t - z_all i) := by
      ext t; have hmo2 : f₃ t = _ := hthm.2.1 t
      rw [hmo2, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [w_all, z_all, c₂, b₂, A₂, add_assoc]
    have hjmp := slopeJump_affine_sum_relu (twoHiddenSplineQ1 c₃ A₃ c₂)
      (twoHiddenSplineQ0 b₃ A₃ c₂ b₂) hz_inj w_all (.inr (j, 0))
    rw [← hf₃_sum] at hjmp
    exact (hjmp.trans (by simpa [w_all] using (hthm.2.2.1.1 j).1)) ▸ hf_field.slopeJump_mem (x₂ j 0)
  have hQ_mem : twoHiddenSplineQ1 c₃ A₃ c₂ ∈ F ∧ twoHiddenSplineQ0 b₃ A₃ c₂ b₂ ∈ F :=
    hf_field.asymptotic_mem (B := -(2 * (n₂ : ℝ) + 2)) fun t ht ↦ by
      have htx (k : Fin n₁) : relu (t - x k) = 0 := relu_of_nonpos (by
        linarith [(hη_mem (.inr (.inl k))).1, show (0 : ℝ) ≤ k.val from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _])
      have htx₂ (j : Fin n₂) (ν : Fin (n₁ + 1)) : relu (t - x₂ j ν) = 0 := relu_of_nonpos (by
        refine Fin.cases ?_ (fun k ↦ ?_) ν
        · have hj := (hη_mem (.inr (.inr (.inl (j, 0))))).1; simp only [B, Fin.cases_zero] at hj
          linarith [show (j.val : ℝ) < n₂ by exact_mod_cast j.isLt]
        · have hj := (hη_mem (.inr (.inr (.inl (j, k.succ))))).1
          simp only [B, Fin.cases_succ] at hj
          have hdiv : (0 : ℝ) < ((j.val : ℝ) + 1) / ((n₂ : ℝ) + 2) := by positivity
          linarith [show (0 : ℝ) ≤ k.val from Nat.cast_nonneg _,
            show (0 : ℝ) ≤ (n₂ : ℝ) from Nat.cast_nonneg _])
      have hmo2 : f₃ t = _ := hthm.2.1 t
      rw [hmo2]; simp only [htx, htx₂, mul_zero, Finset.sum_const_zero, add_zero]; rfl
  have hc₃_mem : c₃ ∈ F := by
    have hq₁ := hQ_mem.1; rw [hthm.2.2.2.2.1.1] at hq₁
    have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ j) ∈ F :=
      sum_mem fun j _ ↦ hA₃_mem j
    simpa [sub_add_cancel] using add_mem hq₁ hs
  have hb₃_mem : b₃ ∈ F := by
    have hq₀ := hQ_mem.2; rw [hthm.2.2.2.2.1.2] at hq₀
    have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin n₂ ↦ Even (j.val + 1)), A₃ j * x₂ j 0) ∈ F :=
      sum_mem fun j _ ↦ mul_mem (hA₃_mem j) (hx₂_mem j 0)
    simpa [add_sub_cancel_right] using sub_mem hq₀ hs
  have hcard : Fintype.card (TwoHiddenRealCoord n₁ n₂) = Fintype.card Idx := by
    rw [card_twoHiddenRealCoord]
    simp only [Idx, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]; ring
  refine not_forall_mem_adjoin_of_fixed hη_ind hcard (hθ_fix i₀ hi₀) ?_
  rintro (b | k | ⟨j, ν⟩ | j)
  exacts [Bool.casesOn b hc₃_mem hb₃_mem, hx_mem k, hx₂_mem j ν, hA₃_mem j]

private lemma exists_twoHidden_notMem_one {n₁ : ℕ} {S : Set (TwoHiddenRealCoord n₁ 1)}
    (hS : S.Nonempty) (θ₀ : TwoHiddenRealCoord n₁ 1 → ℝ) :
    ∃ f₃ ∈ twoHiddenSpace n₁ 1, f₃ ∉ twoHiddenRestrictedSpace n₁ 1 S θ₀ := by
  classical
  rcases hS with ⟨i₀, hi₀⟩
  let Idx := Bool ⊕ Unit ⊕ Fin n₁ ⊕ Fin n₁ ⊕ Unit
  let B : Idx → ℝ × ℝ
    | .inl _ => (1, 2) | .inr (.inl ()) => (-2, -1)
    | .inr (.inr (.inl k)) => (2 * (k.val : ℝ) + 1, 2 * (k.val : ℝ) + 2)
    | .inr (.inr (.inr _)) => (1, 2)
  obtain ⟨η, hη_mem, hη_ind⟩ := exists_algInd_Ioo_singleton (θ₀ i₀) (B := B)
    fun u ↦ by rcases u with b | ⟨⟩ | k | k | ⟨⟩ <;> dsimp only [B] <;> linarith
  let c₃ := η (.inl false); let b₃ := η (.inl true); let z₀ := η (.inr (.inl ()))
  let x : Fin n₁ → ℝ := fun k ↦ η (.inr (.inr (.inl k)))
  let a₂ : Fin n₁ → ℝ := fun k ↦ η (.inr (.inr (.inr (.inl k))))
  let a₃ := η (.inr (.inr (.inr (.inr ()))))
  have ha₃_pos : 1 < a₃ := (hη_mem (.inr (.inr (.inr (.inr ()))))).1
  have ha₂_pos (k : Fin n₁) : 1 < a₂ k := (hη_mem (.inr (.inr (.inr (.inl k))))).1
  have hx : StrictMono x := strictMono_Ioo_two_mul fun k ↦ hη_mem (.inr (.inr (.inl k)))
  let y : Fin (n₁ + 1) → ℝ := Fin.cons z₀ x
  let w : Fin (n₁ + 1) → ℝ := Fin.cons a₃ fun k ↦ a₃ * a₂ k
  have hy_mono : StrictMono y := fun i j ↦ Fin.cases
    (Fin.cases (fun h ↦ False.elim (lt_irrefl _ h)) (fun k _ ↦ by
      simp only [y, Fin.cons_zero, Fin.cons_succ]
      linarith [(hη_mem (.inr (.inl ()))).2, (hη_mem (.inr (.inr (.inl k)))).1,
        show (0 : ℝ) ≤ k.val from Nat.cast_nonneg _]) j)
    (fun i' ↦ Fin.cases (fun h ↦ False.elim (Nat.not_lt_zero _ h))
      (fun j' hij ↦ by simp only [y, Fin.cons_succ]; exact hx (Fin.succ_lt_succ_iff.mp hij)) j) i
  have hw_ne : ∀ i : Fin (n₁ + 1), w i ≠ 0 :=
    Fin.cases (by simp only [w, Fin.cons_zero]; linarith) fun k ↦ by
      simp only [w, Fin.cons_succ]; exact mul_ne_zero (by linarith) (by linarith [ha₂_pos k])
  let f₃ := twoHiddenEval c₃ b₃ (fun _ ↦ 1) (-x) (Matrix.of fun (_ : Fin 1) k ↦ a₂ k)
    (fun _ : Fin 1 ↦ a₃) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ -z₀)
  have hf₃_cpl : f₃ = cplSplineEval c₃ b₃ y w := by
    ext t; dsimp only [f₃]
    rw [twoHiddenEval_apply, cplSplineEval_apply, Fin.sum_univ_one, Fin.sum_univ_succ]
    simp only [Matrix.of_apply, one_mul, Pi.neg_apply, ← sub_eq_add_neg, y, w, Fin.cons_zero,
      Fin.cons_succ]
    have hrelu_eq : relu ((∑ k : Fin n₁, a₂ k * relu (t - x k)) + t - z₀) =
        relu (t - z₀) + ∑ k : Fin n₁, a₂ k * relu (t - x k) := by
      by_cases htz : t ≤ z₀
      · have hkx (k : Fin n₁) : relu (t - x k) = 0 := relu_of_nonpos (by
          linarith [(hη_mem (.inr (.inl ()))).2, (hη_mem (.inr (.inr (.inl k)))).1,
            show (0 : ℝ) ≤ k.val from Nat.cast_nonneg _])
        simp_rw [hkx, mul_zero, Finset.sum_const_zero, zero_add]
        rw [relu_of_nonpos (by linarith), add_zero]
      · push Not at htz
        have hsum_nn : 0 ≤ ∑ k : Fin n₁, a₂ k * relu (t - x k) :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (by linarith [ha₂_pos k]) (relu_nonneg _)
        rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]; ring
    rw [hrelu_eq, mul_add, Finset.mul_sum]; simp only [← mul_assoc]
  refine ⟨f₃, mem_twoHiddenSpace_iff.mpr ⟨_, _, _, _, _, _, _, _, rfl⟩, fun hf_res ↦ ?_⟩
  rcases mem_twoHiddenRestrictedSpace_iff.mp hf_res with ⟨θ, c₂', hc₂', hθ_fix, hf_eq⟩
  let F := IntermediateField.adjoin ℚ (Set.range θ)
  have hθ i : θ i ∈ F := IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  have hf_field : IsFieldSpline F f₃ := by
    rw [hf_eq, twoHiddenCoordEval_def]
    exact isFieldSpline_twoHidden F (hθ _) (hθ _) (fun _ ↦ hθ _) (fun _ _ ↦ hθ _)
      (fun _ ↦ hθ _) hc₂' (fun _ ↦ hθ _)
  have hy_mem i : y i ∈ F := hf_field.activeBreakpoint_mem <| by
    rw [hf₃_cpl, activeBreakpointSet_cplSplineEval c₃ b₃ hy_mono.injective w]
    exact ⟨i, hw_ne i, rfl⟩
  have hw_mem i : w i ∈ F := by
    have hjmp := slopeJump_cplSplineEval_knot c₃ b₃ hy_mono.injective w i
    simpa [hf₃_cpl, hjmp] using hf_field.slopeJump_mem (y i)
  have hQ_mem : c₃ ∈ F ∧ b₃ ∈ F := hf_field.asymptotic_mem (B := z₀) fun t ht ↦ hf₃_cpl ▸
    cplSplineEval_eq_affine_below c₃ b₃ y w fun i ↦
      (le_of_lt ht).trans (by simpa [y] using hy_mono.monotone (Fin.zero_le i))
  have ha₃_mem : a₃ ∈ F := by simpa [w] using hw_mem 0
  have ha₂_mem k : a₂ k ∈ F := by
    have hmul : a₃ * a₂ k ∈ F := by simpa [w] using hw_mem k.succ
    simpa [mul_div_cancel_left₀ (a₂ k) (by linarith : a₃ ≠ 0)] using div_mem hmul ha₃_mem
  have hcard : Fintype.card (TwoHiddenRealCoord n₁ 1) = Fintype.card Idx := by
    rw [card_twoHiddenRealCoord]
    simp only [Idx, Fintype.card_sum, Fintype.card_bool, Fintype.card_unique,
      Fintype.card_fin]; ring
  refine not_forall_mem_adjoin_of_fixed hη_ind hcard (hθ_fix i₀ hi₀) ?_
  rintro (b | ⟨⟩ | k | k | ⟨⟩)
  exacts [Bool.casesOn b hQ_mem.1 hQ_mem.2, by simpa [y] using hy_mem 0,
    by simpa [y] using hy_mem k.succ, ha₂_mem k, ha₃_mem]

/-- **Theorem 3.16, Part 2**: For $n_2 \ge 1$, the
$n_1 n_2 + 2 n_2 + n_1 + 2$ real parameters of `\label{twol3a}` are independent: fixing any
nonempty subset `S` of real coordinates to prescribed values `θ₀` strictly shrinks
$\mathcal{Y}_{n_1,n_2}$. -/
theorem twoHiddenRestrictedSpace_ssubset {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂)
    {S : Set (TwoHiddenRealCoord n₁ n₂)} (hS : S.Nonempty)
    (θ₀ : TwoHiddenRealCoord n₁ n₂ → ℝ) :
    twoHiddenRestrictedSpace n₁ n₂ S θ₀ ⊂ twoHiddenSpace n₁ n₂ := by
  refine ⟨twoHiddenRestrictedSpace_subset n₁ n₂ S θ₀, fun hsup ↦ ?_⟩
  rcases (by omega : n₂ = 1 ∨ 2 ≤ n₂) with rfl | hn₂_ge
  · exact (exists_twoHidden_notMem_one hS θ₀).elim fun _ h ↦ h.2 (hsup h.1)
  · exact (exists_twoHidden_notMem_two_le hn₂_ge hS θ₀).elim fun _ h ↦ h.2 (hsup h.1)

end Papers.arxiv_2207_14609


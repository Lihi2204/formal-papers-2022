module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.HigherOrder
public import Papers.arxiv_2211_17058.FieldFirstOrderDefs

/-!
# Higher-Order Jet Spaces, Total Derivatives, and Herglotz Operators

Shared geometric carriers and variational definitions for Section 4 of *The Herglotz variational
principle for dissipative field theories* (`arXiv:2211.17058`), proved under standard Lean axioms:

1. **Multi-indices and higher-order jet spaces (`§4`)**: bounded multi-indices `JetMultiIndex` with
   computable `Fintype` and bridge to `Manifold.MultiIndex`, symmetric `k`-th order jet space
   `JetSpace`, continuous linear order projections `jetProj`, and prolongations `jetProlong`.
2. **Total derivatives and Herglotz operators (`§4`)**: total derivative `totalDeriv` (`D_μ`),
   Herglotz operator `herglotzOp` (`D^ℒ_μ`), closed action dependence `HasClosedActionDependenceHO`,
   and multi-index iterated Herglotz operator `iteratedHerglotzOp` (`D^ℒ_I`).
3. **Higher-order vakonomic principle and field equations (`§4`)**: constraint `constraintPhiHO`,
   augmented Lagrangian `augmentedLagrangianHO`, unguarded and normal vakonomic principles
   `IsUnguardedHigherOrderVakonomicField` and `IsHigherOrderVakonomicField`, and higher-order
   Herglotz field equations `IsHigherOrderHerglotzFieldSolution`.

## Main declarations

* `Papers.arxiv_2211_17058.JetMultiIndex`, `Papers.arxiv_2211_17058.JetSpace`,
  `Papers.arxiv_2211_17058.jetProj`, `Papers.arxiv_2211_17058.jetProlong`.
* `Papers.arxiv_2211_17058.totalDeriv`, `Papers.arxiv_2211_17058.herglotzOp`,
  `Papers.arxiv_2211_17058.iteratedHerglotzOp`, `Papers.arxiv_2211_17058.herglotzSectionOp`.
* `Papers.arxiv_2211_17058.HasClosedActionDependenceHO`,
  `Papers.arxiv_2211_17058.IsHigherOrderVakonomicField`,
  `Papers.arxiv_2211_17058.IsHigherOrderHerglotzFieldSolution`.

## Source correspondence

* Section 4 (`main.tex:856-938`): `JetMultiIndex`, `JetSpace`,
  `totalDeriv`, `herglotzOp`, `iteratedHerglotzOp`, `HasClosedActionDependenceHO`,
  `IsUnguardedHigherOrderVakonomicField`, `IsHigherOrderVakonomicField`,
  `IsHigherOrderHerglotzFieldSolution`.

## Formalization Notes

* Section 4: as in Section 3.3, when variations vanish on the entire
  boundary `∂D`, the abnormal multiplier `λ ≡ 1` reduces `L_λ` to `z^μ_μ`; the repaired normal
  vakonomic principle (`IsHigherOrderVakonomicField`) requires `∃ x ∈ D, λ x ≠ 1`.
-/

public section

namespace Papers.arxiv_2211_17058

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Multi-Indices and Iterated Operators -/

/-- Multi-indices `I : Fin m → ℕ` of order `0 ≤ |I| = ∑_μ I_μ ≤ k` (`main.tex:856`). -/
abbrev JetMultiIndex (m k : ℕ) : Type :=
  { I : Fin m → ℕ // ∑ μ : Fin m, I μ ≤ k }

namespace JetMultiIndex

/-- Equivalence between `JetMultiIndex m k` and bounded `Fin (k + 1)`-valued multi-indices. -/
def equivBounded (m k : ℕ) :
    JetMultiIndex m k ≃ { f : Fin m → Fin (k + 1) // ∑ μ : Fin m, (f μ : ℕ) ≤ k } where
  toFun I := ⟨fun μ ↦ ⟨I.1 μ, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ μ)).trans I.2)⟩, I.2⟩
  invFun f := ⟨fun μ ↦ (f.1 μ : ℕ), f.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext <| funext fun _ ↦ Fin.ext rfl

/-- Computable finite enumeration of `JetMultiIndex m k`. -/
instance instFintype (m k : ℕ) : Fintype (JetMultiIndex m k) :=
  Fintype.ofEquiv _ (equivBounded m k).symm

/-- Total order `|I| = ∑_μ I_μ` of a jet multi-index. -/
def order {m k : ℕ} (I : JetMultiIndex m k) : ℕ :=
  ∑ μ : Fin m, I.1 μ

@[simp, grind =]
theorem order_apply {m k : ℕ} (I : JetMultiIndex m k) :
    I.order = ∑ μ : Fin m, I.1 μ := by rfl

/-- Zero multi-index `0 = (0, …, 0)` of order `0`. -/
def zero (m k : ℕ) : JetMultiIndex m k :=
  ⟨0, by simp⟩

@[simp, grind =]
theorem zero_val (m k : ℕ) : (zero m k).1 = 0 := by rfl

/-- Unit multi-index `1_μ = Pi.single μ 1` for `1 ≤ k`. -/
def single {m k : ℕ} (hk : 1 ≤ k) (μ : Fin m) : JetMultiIndex m k :=
  ⟨Pi.single μ 1, by simpa using hk⟩

@[simp, grind =]
theorem single_val {m k : ℕ} (hk : 1 ≤ k) (μ : Fin m) :
    (single hk μ).1 = Pi.single μ 1 := by rfl

/-- Inclusion of `JetMultiIndex m k` into `JetMultiIndex m l` for `k ≤ l`. -/
def mono {m k l : ℕ} (hkl : k ≤ l) (I : JetMultiIndex m k) : JetMultiIndex m l :=
  ⟨I.1, I.2.trans hkl⟩

@[simp, grind =]
theorem mono_val {m k l : ℕ} (hkl : k ≤ l) (I : JetMultiIndex m k) :
    (I.mono hkl).1 = I.1 := by rfl

/-- Increment `I + 1_μ` in `JetMultiIndex m (k + 1)` of `I : JetMultiIndex m k`. -/
def step {m k : ℕ} (I : JetMultiIndex m k) (μ : Fin m) : JetMultiIndex m (k + 1) :=
  ⟨I.1 + Pi.single μ 1, by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact Nat.add_le_add_right I.2 1⟩

@[simp, grind =]
theorem step_val {m k : ℕ} (I : JetMultiIndex m k) (μ : Fin m) :
    (I.step μ).1 = I.1 + Pi.single μ 1 := by rfl

/-- Inclusion of positive-order `Manifold.MultiIndex m k` into `JetMultiIndex m k`. -/
def ofManifoldMultiIndex {m k : ℕ} (α : Manifold.MultiIndex m k) : JetMultiIndex m k :=
  ⟨α.1, α.2.2⟩

end JetMultiIndex

/-- Iterated operator product `∏_{μ : Fin m} (A_μ)^{I_μ}` (`main.tex:886`). -/
def iteratedOp {α : Type*} {m : ℕ} (A : Fin m → α → α) (I : Fin m → ℕ) (x : α) : α :=
  Fin.foldr m (fun μ acc ↦ (A μ)^[I μ] acc) x

theorem iteratedOp_def {α : Type*} {m : ℕ} (A : Fin m → α → α) (I : Fin m → ℕ) (x : α) :
    iteratedOp A I x = Fin.foldr m (fun μ acc ↦ (A μ)^[I μ] acc) x := by rfl

@[simp, grind =]
theorem iteratedOp_zero {α : Type*} {m : ℕ} (A : Fin m → α → α) (x : α) :
    iteratedOp A 0 x = x := by
  rw [iteratedOp_def]
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldr_succ]
    exact ih (fun i ↦ A i.succ)

/-- Multi-index partial derivative `∂^I f := (∏_μ ∂_μ^{I_μ}) f` on `Fin m → ℝ`. -/
noncomputable def multiPartial {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Fin m → ℕ) (f : (Fin m → ℝ) → F) : (Fin m → ℝ) → F :=
  iteratedOp dirDeriv I f

theorem multiPartial_def {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Fin m → ℕ) (f : (Fin m → ℝ) → F) :
    multiPartial I f = iteratedOp dirDeriv I f := by rfl

@[simp, grind =]
theorem multiPartial_zero {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin m → ℝ) → F) :
    multiPartial (0 : Fin m → ℕ) f = f :=
  iteratedOp_zero dirDeriv f

/-! ### 2. Higher-Order Jet Spaces, Total Derivatives, and Herglotz Operators -/

/-- Symmetric `k`-th order jet space `J^k(E ×_M Λ^{m-1} M)` over `Fin m → ℝ` (`main.tex:856`). -/
abbrev JetSpace (m : ℕ) (U : Type*) (k : ℕ) : Type _ :=
  (Fin m → ℝ) × (JetMultiIndex m k → U) × (Fin m → JetMultiIndex m k → ℝ)

/-- `r`-th order Herglotz Lagrangian `L(x, (u_I)_{|I| ≤ r}, z)` (`main.tex:864, 892`). -/
abbrev HigherOrderLagrangian (m : ℕ) (U : Type*) (r : ℕ) : Type _ :=
  (Fin m → ℝ) × (JetMultiIndex m r → U) × (Fin m → ℝ) → ℝ

section PureHigherOrderDefs

variable {m : ℕ} {U : Type*}

/-- Evaluation of `L : HigherOrderLagrangian m U r` on `JetSpace m U r`. -/
def evalHOLagrangian {r : ℕ} (L : HigherOrderLagrangian m U r) (p : JetSpace m U r) : ℝ :=
  L (p.1, p.2.1, fun ν ↦ p.2.2 ν (JetMultiIndex.zero m r))

@[simp, grind =]
theorem evalHOLagrangian_apply {r : ℕ} (L : HigherOrderLagrangian m U r) (p : JetSpace m U r) :
    evalHOLagrangian L p = L (p.1, p.2.1, fun ν ↦ p.2.2 ν (JetMultiIndex.zero m r)) := by rfl

/-- Partial derivative `∂L / ∂z^ν : ℝ` of an `r`-th order Lagrangian on `JetSpace m U r`. -/
noncomputable def partialZHO {r : ℕ} (L : HigherOrderLagrangian m U r) (p : JetSpace m U r)
    (ν : Fin m) : ℝ :=
  deriv (fun s ↦ L (p.1, p.2.1,
    Function.update (fun τ ↦ p.2.2 τ (JetMultiIndex.zero m r)) ν s))
    (p.2.2 ν (JetMultiIndex.zero m r))

@[simp, grind =]
theorem partialZHO_apply {r : ℕ} (L : HigherOrderLagrangian m U r) (p : JetSpace m U r)
    (ν : Fin m) :
    partialZHO L p ν =
      deriv (fun s ↦ L (p.1, p.2.1,
        Function.update (fun τ ↦ p.2.2 τ (JetMultiIndex.zero m r)) ν s))
        (p.2.2 ν (JetMultiIndex.zero m r)) := by rfl

/-- Higher-order constraint function `ϕ = z^μ_μ - L` (`main.tex:890-892`) for `1 ≤ r`. -/
def constraintPhiHO {r : ℕ} (hr : 1 ≤ r) (L : HigherOrderLagrangian m U r)
    (p : JetSpace m U r) : ℝ :=
  (∑ μ : Fin m, p.2.2 μ (JetMultiIndex.single hr μ)) - evalHOLagrangian L p

@[simp, grind =]
theorem constraintPhiHO_apply {r : ℕ} (hr : 1 ≤ r) (L : HigherOrderLagrangian m U r)
    (p : JetSpace m U r) :
    constraintPhiHO hr L p =
      (∑ μ : Fin m, p.2.2 μ (JetMultiIndex.single hr μ)) - evalHOLagrangian L p := by rfl

/-- Augmented higher-order Lagrangian `L_λ = L + λ(z^μ_μ - L)` (`main.tex:910`). -/
def augmentedLagrangianHO {r : ℕ} (hr : 1 ≤ r) (L : HigherOrderLagrangian m U r)
    (lam : (Fin m → ℝ) → ℝ) (p : JetSpace m U r) : ℝ :=
  evalHOLagrangian L p + lam p.1 * constraintPhiHO hr L p

@[simp, grind =]
theorem augmentedLagrangianHO_apply {r : ℕ} (hr : 1 ≤ r) (L : HigherOrderLagrangian m U r)
    (lam : (Fin m → ℝ) → ℝ) (p : JetSpace m U r) :
    augmentedLagrangianHO hr L lam p = evalHOLagrangian L p + lam p.1 * constraintPhiHO hr L p := by
  rfl

end PureHigherOrderDefs

/-- Canonical ordered list of coordinate indices expanding `I : Fin m → ℕ` (`I_0` copies of `0`,
…, `I_{m-1}` copies of `m - 1`), matching `Fin.foldr` order in `iteratedOp`. -/
def multiIndexToList {m : ℕ} (I : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun μ ↦ List.replicate (I μ) μ

theorem multiIndexToList_def {m : ℕ} (I : Fin m → ℕ) :
    multiIndexToList I = (List.finRange m).flatMap fun μ ↦ List.replicate (I μ) μ := by rfl

theorem multiIndexToList_length {m : ℕ} (I : Fin m → ℕ) :
    (multiIndexToList I).length = ∑ μ : Fin m, I μ := by
  simp [multiIndexToList, List.length_flatMap, Fin.sum_univ_def]

theorem jetMultiIndex_len_le {m r : ℕ} (I : JetMultiIndex m r) :
    r + (multiIndexToList I.1).length ≤ 2 * r := by
  rw [multiIndexToList_length, two_mul]
  exact Nat.add_le_add_left I.2 r

section NormedHigherOrderDefs

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Continuous linear jet-order projection `π^l_k : J^l → J^k` (`k ≤ l`). -/
def jetProj {k l : ℕ} (hkl : k ≤ l) : JetSpace m U l →L[ℝ] JetSpace m U k where
  toFun p := (p.1, fun I ↦ p.2.1 (I.mono hkl), fun ν I ↦ p.2.2 ν (I.mono hkl))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk <|
    (continuous_pi fun I ↦ (continuous_apply (I.mono hkl)).comp continuous_snd.fst).prodMk
      (continuous_pi fun ν ↦ continuous_pi fun I ↦
        (continuous_apply (I.mono hkl)).comp ((continuous_apply ν).comp continuous_snd.snd))

@[simp, grind =]
theorem jetProj_apply {k l : ℕ} (hkl : k ≤ l) (p : JetSpace m U l) :
    jetProj hkl p = (p.1, fun I ↦ p.2.1 (I.mono hkl), fun ν I ↦ p.2.2 ν (I.mono hkl)) := by rfl

/-- `k`-th jet prolongation `j^k ρ(x)` of a field-action section `ρ = (σ, ζ)`. -/
noncomputable def jetProlong (k : ℕ) (ρ : FieldSection m U) (x : Fin m → ℝ) : JetSpace m U k :=
  (x, fun I ↦ multiPartial I.1 ρ.1 x, fun ν I ↦ multiPartial I.1 (fun y ↦ ρ.2 y ν) x)

@[simp, grind =]
theorem jetProlong_fst (k : ℕ) (ρ : FieldSection m U) (x : Fin m → ℝ) :
    (jetProlong k ρ x).1 = x := by rfl

@[simp, grind =]
theorem jetProlong_u (k : ℕ) (ρ : FieldSection m U) (x : Fin m → ℝ) (I : JetMultiIndex m k) :
    (jetProlong k ρ x).2.1 I = multiPartial I.1 ρ.1 x := by rfl

@[simp, grind =]
theorem jetProlong_z (k : ℕ) (ρ : FieldSection m U) (x : Fin m → ℝ) (ν : Fin m)
    (I : JetMultiIndex m k) :
    (jetProlong k ρ x).2.2 ν I = multiPartial I.1 (fun y ↦ ρ.2 y ν) x := by rfl

theorem jetProj_jetProlong {k l : ℕ} (hkl : k ≤ l) (ρ : FieldSection m U) (x : Fin m → ℝ) :
    jetProj hkl (jetProlong l ρ x) = jetProlong k ρ x := by rfl

/-- Homogeneous continuous linear part of the total-derivative tangent vector on `JetSpace`. -/
def totalTangentLinear {k : ℕ} (μ : Fin m) : JetSpace m U (k + 1) →L[ℝ] JetSpace m U k where
  toFun p := (0, fun J ↦ p.2.1 (J.step μ), fun ν J ↦ p.2.2 ν (J.step μ))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_const.prodMk <|
    (continuous_pi fun J ↦ (continuous_apply (J.step μ)).comp continuous_snd.fst).prodMk
      (continuous_pi fun ν ↦ continuous_pi fun J ↦
        (continuous_apply (J.step μ)).comp ((continuous_apply ν).comp continuous_snd.snd))

/-- Total-derivative direction vector `(e_μ, u_{J + 1_μ}, z^ν_{J + 1_μ}) ∈ JetSpace m U k`. -/
def totalTangent {k : ℕ} (μ : Fin m) (p : JetSpace m U (k + 1)) : JetSpace m U k :=
  ((Pi.single μ 1 : Fin m → ℝ), (0 : JetMultiIndex m k → U),
    (0 : Fin m → JetMultiIndex m k → ℝ)) + totalTangentLinear μ p

@[simp, grind =]
theorem totalTangent_apply {k : ℕ} (μ : Fin m) (p : JetSpace m U (k + 1)) :
    totalTangent μ p =
      (Pi.single μ 1, fun J ↦ p.2.1 (J.step μ), fun ν J ↦ p.2.2 ν (J.step μ)) := by
  simp [totalTangent, totalTangentLinear]

/-- **Total derivative** `D_μ : C^∞(J^k) → C^∞(J^{k+1})` (`main.tex:574, 860`). -/
noncomputable def totalDeriv {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin m) (f : JetSpace m U k → F) (p : JetSpace m U (k + 1)) : F :=
  fderiv ℝ f (jetProj (Nat.le_succ k) p) (totalTangent μ p)

theorem totalDeriv_def {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin m) (f : JetSpace m U k → F) :
    totalDeriv μ f = fun p ↦ fderiv ℝ f (jetProj (Nat.le_succ k) p) (totalTangent μ p) := by rfl

@[simp, grind =]
theorem totalDeriv_apply {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin m) (f : JetSpace m U k → F) (p : JetSpace m U (k + 1)) :
    totalDeriv μ f p = fderiv ℝ f (jetProj (Nat.le_succ k) p) (totalTangent μ p) := by rfl

/-- Partial derivative `∂L / ∂u_I : U →L[ℝ] ℝ` of an `r`-th order Lagrangian. -/
noncomputable def partialUHO {r : ℕ} (L : HigherOrderLagrangian m U r) (p : JetSpace m U r)
    (I : JetMultiIndex m r) : U →L[ℝ] ℝ :=
  fderiv ℝ (fun w ↦ L (p.1, Function.update p.2.1 I w,
    fun ν ↦ p.2.2 ν (JetMultiIndex.zero m r))) (p.2.1 I)

@[simp, grind =]
theorem partialUHO_apply {r : ℕ} (L : HigherOrderLagrangian m U r) (p : JetSpace m U r)
    (I : JetMultiIndex m r) :
    partialUHO L p I =
      fderiv ℝ (fun w ↦ L (p.1, Function.update p.2.1 I w,
        fun ν ↦ p.2.2 ν (JetMultiIndex.zero m r))) (p.2.1 I) := by rfl

/-- **Herglotz operator** `D^ℒ_μ F = D_μ F - (∂L / ∂z^μ) • F` (`main.tex:866-873`). -/
noncomputable def herglotzOp {r k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : r ≤ k + 1) (L : HigherOrderLagrangian m U r) (μ : Fin m)
    (G : JetSpace m U k → F) (p : JetSpace m U (k + 1)) : F :=
  totalDeriv μ G p - partialZHO L (jetProj hk p) μ • G (jetProj (Nat.le_succ k) p)

theorem herglotzOp_def {r k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : r ≤ k + 1) (L : HigherOrderLagrangian m U r) (μ : Fin m)
    (G : JetSpace m U k → F) :
    herglotzOp hk L μ G =
      fun p ↦ totalDeriv μ G p - partialZHO L (jetProj hk p) μ • G (jetProj (Nat.le_succ k) p) := by
  rfl

@[simp, grind =]
theorem herglotzOp_apply {r k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : r ≤ k + 1) (L : HigherOrderLagrangian m U r) (μ : Fin m)
    (G : JetSpace m U k → F) (p : JetSpace m U (k + 1)) :
    herglotzOp hk L μ G p =
      totalDeriv μ G p - partialZHO L (jetProj hk p) μ • G (jetProj (Nat.le_succ k) p) := by rfl

/-- **Closed action dependence** `D_μ(∂L / ∂z^ν) = D_ν(∂L / ∂z^μ)` on `J^{r+1}`
(`\label{dfn:ClosedLag}`, `main.tex:820-826`). -/
def HasClosedActionDependenceHO {r : ℕ} (L : HigherOrderLagrangian m U r) : Prop :=
  ∀ (p : JetSpace m U (r + 1)) (μ ν : Fin m),
    totalDeriv μ (fun q ↦ partialZHO L q ν) p = totalDeriv ν (fun q ↦ partialZHO L q μ) p

@[simp, grind =]
theorem hasClosedActionDependenceHO_iff {r : ℕ} (L : HigherOrderLagrangian m U r) :
    HasClosedActionDependenceHO L ↔
      ∀ (p : JetSpace m U (r + 1)) (μ ν : Fin m),
        totalDeriv μ (fun q ↦ partialZHO L q ν) p =
          totalDeriv ν (fun q ↦ partialZHO L q μ) p := by rfl

/-- Closed action dependence of an `r`-th order Lagrangian along a section `ρ` on `D`. -/
def HasClosedActionDependenceAlongHO {r : ℕ} (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) : Prop :=
  ∀ x ∈ D, ∀ μ ν : Fin m,
    dirDeriv ν (fun y ↦ partialZHO L (jetProlong r ρ y) μ) x =
      dirDeriv μ (fun y ↦ partialZHO L (jetProlong r ρ y) ν) x

@[simp, grind =]
theorem hasClosedActionDependenceAlongHO_iff {r : ℕ} (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) :
    HasClosedActionDependenceAlongHO D L ρ ↔
      ∀ x ∈ D, ∀ μ ν : Fin m,
        dirDeriv ν (fun y ↦ partialZHO L (jetProlong r ρ y) μ) x =
          dirDeriv μ (fun y ↦ partialZHO L (jetProlong r ρ y) ν) x := by rfl

/-- Jet-space list iteration of `herglotzOp` along a sequence of indices `idxs : List (Fin m)`. -/
noncomputable def herglotzOpList {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HigherOrderLagrangian m U r) :
    (idxs : List (Fin m)) → {k : ℕ} → (r ≤ k + 1) → (JetSpace m U k → F) →
      (JetSpace m U (k + idxs.length) → F)
  | [], _, _, G => fun p ↦ G (jetProj (by omega) p)
  | μ :: rest, k, hk, G =>
      let G' := herglotzOpList L rest hk G
      fun p ↦ herglotzOp (by omega) L μ G' (jetProj (by simp) p)

@[simp, grind =]
theorem herglotzOpList_nil {r k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HigherOrderLagrangian m U r) (hk : r ≤ k + 1) (G : JetSpace m U k → F)
    (p : JetSpace m U (k + ([] : List (Fin m)).length)) :
    herglotzOpList L [] hk G p = G (jetProj (by omega) p) := by rfl

@[simp, grind =]
theorem herglotzOpList_cons {r k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HigherOrderLagrangian m U r) (μ : Fin m) (rest : List (Fin m))
    (hk : r ≤ k + 1) (G : JetSpace m U k → F)
    (p : JetSpace m U (k + (μ :: rest).length)) :
    herglotzOpList L (μ :: rest) hk G p =
      herglotzOp (by omega) L μ (herglotzOpList L rest hk G) (jetProj (by simp) p) := by rfl

/-- **Multi-index Herglotz operator** `D^ℒ_I = ∏_{μ=1}^m (D^ℒ_μ)^{I_μ}` (`main.tex:886`) acting on
`JetSpace m U r → F` and evaluated at `p : JetSpace m U (2 * r)` for `|I| ≤ r`. -/
noncomputable def iteratedHerglotzOp {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HigherOrderLagrangian m U r) (I : JetMultiIndex m r)
    (G : JetSpace m U r → F)
    (hlen : r + (multiIndexToList I.1).length ≤ 2 * r)
    (p : JetSpace m U (2 * r)) : F :=
  herglotzOpList L (multiIndexToList I.1) (Nat.le_succ r) G (jetProj hlen p)

theorem iteratedHerglotzOp_def {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HigherOrderLagrangian m U r) (I : JetMultiIndex m r)
    (G : JetSpace m U r → F)
    (hlen : r + (multiIndexToList I.1).length ≤ 2 * r) :
    iteratedHerglotzOp L I G hlen =
      fun p ↦ herglotzOpList L (multiIndexToList I.1) (Nat.le_succ r) G (jetProj hlen p) := by
  rfl

@[simp, grind =]
theorem iteratedHerglotzOp_apply {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HigherOrderLagrangian m U r) (I : JetMultiIndex m r)
    (G : JetSpace m U r → F)
    (hlen : r + (multiIndexToList I.1).length ≤ 2 * r)
    (p : JetSpace m U (2 * r)) :
    iteratedHerglotzOp L I G hlen p =
      herglotzOpList L (multiIndexToList I.1) (Nat.le_succ r) G (jetProj hlen p) := by rfl

/-- Pullback of `D^ℒ_μ` along a section `ρ`: `G ↦ ∂_μ G - (∂L / ∂z^μ ∘ j^r ρ) • G`. -/
noncomputable def herglotzSectionOp {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) (μ : Fin m)
    (G : (Fin m → ℝ) → F) (x : Fin m → ℝ) : F :=
  dirDeriv μ G x - partialZHO L (jetProlong r ρ x) μ • G x

@[simp, grind =]
theorem herglotzSectionOp_apply {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) (μ : Fin m)
    (G : (Fin m → ℝ) → F) (x : Fin m → ℝ) :
    herglotzSectionOp L ρ μ G x = dirDeriv μ G x - partialZHO L (jetProlong r ρ x) μ • G x := by
  rfl

/-- Constrained smooth sections `Ω` for an `r`-th order Lagrangian (`main.tex:895`). -/
def ConstrainedFieldSectionsHO {r : ℕ} (hr : 1 ≤ r) (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) : Prop :=
  ContDiffOn ℝ ∞ ρ.1 D ∧ ContDiffOn ℝ ∞ ρ.2 D ∧
    ∀ x ∈ D, constraintPhiHO hr L (jetProlong r ρ x) = 0

@[simp, grind =]
theorem constrainedFieldSectionsHO_iff {r : ℕ} (hr : 1 ≤ r) (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) :
    ConstrainedFieldSectionsHO hr D L ρ ↔
      ContDiffOn ℝ ∞ ρ.1 D ∧ ContDiffOn ℝ ∞ ρ.2 D ∧
        ∀ x ∈ D, constraintPhiHO hr L (jetProlong r ρ x) = 0 := by rfl

/-- Pointwise Lie derivative `(j^r ρ)^*(ℒ_{ξ^r} L)(x)` along the `r`-jet prolongation `ξ^r`. -/
noncomputable def lieDerivLagrangianHO {r : ℕ} (L : HigherOrderLagrangian m U r)
    (ρ ξ : FieldSection m U) (x : Fin m → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ evalHOLagrangian L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0

@[simp, grind =]
theorem lieDerivLagrangianHO_apply {r : ℕ} (L : HigherOrderLagrangian m U r)
    (ρ ξ : FieldSection m U) (x : Fin m → ℝ) :
    lieDerivLagrangianHO L ρ ξ x =
      deriv (fun s : ℝ ↦ evalHOLagrangian L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0 := by
  rfl

/-- Pointwise Lie derivative `(j^r ρ)^*(ℒ_{ξ^r} L_λ)(x)` of `L_λ` along `ξ^r`. -/
noncomputable def lieDerivAugmentedHO {r : ℕ} (hr : 1 ≤ r) (L : HigherOrderLagrangian m U r)
    (lam : (Fin m → ℝ) → ℝ) (ρ ξ : FieldSection m U) (x : Fin m → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ augmentedLagrangianHO hr L lam
    (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0

@[simp, grind =]
theorem lieDerivAugmentedHO_apply {r : ℕ} (hr : 1 ≤ r) (L : HigherOrderLagrangian m U r)
    (lam : (Fin m → ℝ) → ℝ) (ρ ξ : FieldSection m U) (x : Fin m → ℝ) :
    lieDerivAugmentedHO hr L lam ρ ξ x =
      deriv (fun s : ℝ ↦ augmentedLagrangianHO hr L lam
        (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0 := by rfl

/-- Unconstrained stationarity of the `r`-th order augmented action `𝒜_λ` (`main.tex:922`). -/
def IsMultiplierStationaryHO {r : ℕ} (hr : 1 ≤ r) (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) (lam : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
    ∫ x in D, lieDerivAugmentedHO hr L lam ρ ξ x = 0

@[simp, grind =]
theorem isMultiplierStationaryHO_iff {r : ℕ} (hr : 1 ≤ r) (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) (lam : (Fin m → ℝ) → ℝ) :
    IsMultiplierStationaryHO hr D L ρ lam ↔
      ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
        ∫ x in D, lieDerivAugmentedHO hr L lam ρ ξ x = 0 := by rfl

/-- Literal unguarded Definition 4.2 (`\label{dfn:LagMultfieldHO}` with `ξ|_{∂D} = 0`). -/
def IsUnguardedHigherOrderVakonomicField {r : ℕ} (hr : 1 ≤ r) (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) : Prop :=
  ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
    (∀ x ∈ D, deriv (fun s : ℝ ↦
      constraintPhiHO hr L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0 = 0) →
    ∫ x in D, lieDerivLagrangianHO L ρ ξ x = 0

@[simp, grind =]
theorem isUnguardedHigherOrderVakonomicField_iff {r : ℕ} (hr : 1 ≤ r) (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) :
    IsUnguardedHigherOrderVakonomicField hr D L ρ ↔
      ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
        (∀ x ∈ D, deriv (fun s : ℝ ↦
          constraintPhiHO hr L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) 0 = 0) →
        ∫ x in D, lieDerivLagrangianHO L ρ ξ x = 0 := by rfl

/-- **Higher-order vakonomic Herglotz variational principle** (`\label{dfn:LagMultfieldHO}`,
repaired to require a normal smooth Lagrange multiplier `∃ x ∈ D, λ x ≠ 1`). -/
def IsHigherOrderVakonomicField {r : ℕ} (hr : 1 ≤ r) (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) : Prop :=
  ∃ lam : (Fin m → ℝ) → ℝ, ContDiffOn ℝ ∞ lam D ∧ (∃ x ∈ D, lam x ≠ 1) ∧
    IsMultiplierStationaryHO hr D L ρ lam

@[simp, grind =]
theorem isHigherOrderVakonomicField_iff {r : ℕ} (hr : 1 ≤ r) (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) :
    IsHigherOrderVakonomicField hr D L ρ ↔
      ∃ lam : (Fin m → ℝ) → ℝ, ContDiffOn ℝ ∞ lam D ∧ (∃ x ∈ D, lam x ≠ 1) ∧
        IsMultiplierStationaryHO hr D L ρ lam := by rfl

/-- **Higher-order Herglotz field equations** (`main.tex:929-930`):
`∑_{|I| ≤ r} (-1)^{|I|} D^ℒ_I (∂L / ∂u_I) = 0` evaluated along `j^{2r} ρ` on `D`. -/
def IsHigherOrderHerglotzFieldSolution {r : ℕ} (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) : Prop :=
  ∀ x ∈ D,
    (∑ I : JetMultiIndex m r,
      ((-1 : ℝ) ^ I.order) •
        iteratedHerglotzOp L I (fun p ↦ partialUHO L p I) (jetMultiIndex_len_le I)
          (jetProlong (2 * r) ρ x)) = 0

@[simp, grind =]
theorem isHigherOrderHerglotzFieldSolution_iff {r : ℕ} (D : Set (Fin m → ℝ))
    (L : HigherOrderLagrangian m U r) (ρ : FieldSection m U) :
    IsHigherOrderHerglotzFieldSolution D L ρ ↔
      ∀ x ∈ D,
        (∑ I : JetMultiIndex m r,
          ((-1 : ℝ) ^ I.order) •
            iteratedHerglotzOp L I (fun p ↦ partialUHO L p I) (jetMultiIndex_len_le I)
              (jetProlong (2 * r) ρ x)) = 0 := by rfl

end NormedHigherOrderDefs

end Papers.arxiv_2211_17058

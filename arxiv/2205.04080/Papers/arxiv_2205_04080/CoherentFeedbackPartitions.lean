module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.CoherentFeedback

/-!
# Coherent Feedback Instantiations, Remark 8.1, and Performance Variables

Subsection 8.1 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*,
`arXiv:2205.04080v1`, formalized under standard Lean axioms: `BosonicSLH` partition constructors
into `FeedbackPlant` and `CausalFeedbackController`, Remark 8.1 algebraic-loop elimination,
concrete two-cavity and Section 8.2 instantiations, closed-loop performance variables
(`syn_performance`), and the cavity-cooling number identity.

## Main declarations & Source correspondence
- Sec 8.1 (`dec31-2`–`dec31-9`, `syn_performance`, Remark 8.1, L2853–3096): `toFeedbackPlant`,
  `toCausalFeedbackController`, `toFeedbackPlant_def`, `quadTransform_toFeedbackPlant`,
  `toCausalFeedbackController_def`, `toCausalFeedbackController_Dkp1_eq_zero`,
  `quadTransform_toCausalFeedbackController`, `closedLoop_remark81_elimination`, `twoCavityPlant`,
  `twoCavityController`, `twoCavityCausal_closedLoop_verified`, `sec82PlantSLH`,
  `sec82ControllerSLH`, `sec82_feedback_instantiation`, `closedLoopPerfVar`,
  `quadClosedLoopPerfVar`, `quadClosedLoopPerfVar_eq`, `star_annihil_mul_annihil_eq_quadrature`.
-/

public section
namespace Papers.arxiv_2205_04080
open Matrix
open scoped InnerProductSpace Matrix ComplexOrder

section LocalHelpers

private lemma matrix_of_coe' {m n α : Type*} (M : Matrix m n α) (i : m) (j : n) :
    Matrix.of (M : m → n → α) i j = M i j := rfl
private lemma matAct_apply' {M r c : Type*} [AddCommGroup M] [Module ℂ M] [Fintype c]
    (X : Matrix r c ℂ) (v : c → M) (i : r) : matAct X v i = ∑ j : c, X i j • v j := rfl
private lemma quadTransform_def' {r c : Type*} [Fintype r] [DecidableEq r] [Fintype c]
    [DecidableEq c] (X : Matrix (r ⊕ r) (c ⊕ c) ℂ) :
    quadTransform X = quadratureUnitary r * X * (quadratureUnitary c)ᴴ := rfl
private lemma quadBlockDiag2_def' (a b : Type*) [DecidableEq a] [DecidableEq b] :
    quadBlockDiag2 a b = fromBlocks (quadratureUnitary a) 0 0 (quadratureUnitary b) := rfl
private lemma matAct_add_left_ex {M r c : Type*} [AddCommGroup M] [Module ℂ M] [Fintype c]
    (X Y : Matrix r c ℂ) (v : c → M) : matAct (X + Y) v = matAct X v + matAct Y v := by
  ext; simp [matAct_apply', add_smul, Finset.sum_add_distrib]
private lemma matAct_add_right_ex {M r c : Type*} [AddCommGroup M] [Module ℂ M] [Fintype c]
    (X : Matrix r c ℂ) (u v : c → M) : matAct X (u + v) = matAct X u + matAct X v := by
  ext; simp [matAct_apply', smul_add, Finset.sum_add_distrib]
private lemma matAct_zero_ex {M r c : Type*} [AddCommGroup M] [Module ℂ M] [Fintype c]
    (v : c → M) : matAct (0 : Matrix r c ℂ) v = 0 := by ext; simp [matAct_apply']
private lemma matAct_mul_ex {M r s c : Type*} [AddCommGroup M] [Module ℂ M] [Fintype s]
    [Fintype c] (X : Matrix r s ℂ) (Y : Matrix s c ℂ) (v : c → M) :
    matAct (X * Y) v = matAct X (matAct Y v) := by
  ext; simp only [matAct_apply', Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm
private lemma matAct_fromBlocks_ex {M r₁ r₂ c₁ c₂ : Type*} [AddCommGroup M] [Module ℂ M]
    [Fintype c₁] [Fintype c₂] (A : Matrix r₁ c₁ ℂ) (B : Matrix r₁ c₂ ℂ)
    (C : Matrix r₂ c₁ ℂ) (D : Matrix r₂ c₂ ℂ) (u : c₁ → M) (v : c₂ → M) :
    matAct (fromBlocks A B C D) (Sum.elim u v) =
      Sum.elim (matAct A u + matAct B v) (matAct C u + matAct D v) := by
  ext (_ | _) <;> simp [matAct_apply', Fintype.sum_sum_type]
private lemma matAct_fromCols_ex {M r c₁ c₂ : Type*} [AddCommGroup M] [Module ℂ M] [Fintype c₁]
    [Fintype c₂] (A : Matrix r c₁ ℂ) (B : Matrix r c₂ ℂ) (u : c₁ → M) (v : c₂ → M) :
    matAct (fromCols A B) (Sum.elim u v) = matAct A u + matAct B v := by
  ext; simp [matAct_apply', Fintype.sum_sum_type]
private lemma inv_sqrt_two_sq_ex :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  simpa using congrArg ((↑) : ℝ → ℂ) (show (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)])
private lemma quadTransform_submatrix_ex {r₀ r c₀ c : Type*} [Fintype r₀] [DecidableEq r₀]
    [Fintype r] [DecidableEq r] [Fintype c₀] [DecidableEq c₀] [Fintype c] [DecidableEq c]
    (f : r → r₀) (g : c → c₀) (X : Matrix (r₀ ⊕ r₀) (c₀ ⊕ c₀) ℂ) :
    quadTransform (X.submatrix (Sum.map f f) (Sum.map g g)) =
      (quadTransform X).submatrix (Sum.map f f) (Sum.map g g) := by
  ext (i | i) (j | j) <;> simp [quadTransform_def', quadratureUnitary_def, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.one_apply, apply_ite] <;> ring
private lemma quadTransform_submatrix_id_left {r c₀ c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c₀] [DecidableEq c₀] [Fintype c] [DecidableEq c]
    (g : c → c₀) (X : Matrix (r ⊕ r) (c₀ ⊕ c₀) ℂ) :
    quadTransform (X.submatrix id (Sum.map g g)) =
      (quadTransform X).submatrix id (Sum.map g g) := by
  have hid : (Sum.map (id : r → r) id : r ⊕ r → r ⊕ r) = id := by ext (x | x) <;> rfl
  simpa [hid] using quadTransform_submatrix_ex (id : r → r) g X
private lemma quadTransform_submatrix_id_right {r₀ r c : Type*} [Fintype r₀] [DecidableEq r₀]
    [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]
    (f : r → r₀) (X : Matrix (r₀ ⊕ r₀) (c ⊕ c) ℂ) :
    quadTransform (X.submatrix (Sum.map f f) id) =
      (quadTransform X).submatrix (Sum.map f f) id := by
  have hid : (Sum.map (id : c → c) id : c ⊕ c → c ⊕ c) = id := by ext (x | x) <;> rfl
  simpa [hid] using quadTransform_submatrix_ex f (id : c → c) X

end LocalHelpers

/-! ### Subsection 8.1: `BosonicSLH` Partitions, Remark 8.1, and Performance Variables -/

section FeedbackPartitions
section PartitionDefs
variable {ι_p μ_p κ_p1 κ_p2 κ_p3 κ_pk ι_k μ_k κ_k2 κ_k3 : Type*}
  [Fintype ι_p] [DecidableEq ι_p] [Fintype μ_p] [DecidableEq μ_p] [Fintype κ_p1] [DecidableEq κ_p1]
  [Fintype κ_p2] [DecidableEq κ_p2] [Fintype κ_p3] [DecidableEq κ_p3] [Fintype κ_pk]
  [DecidableEq κ_pk] [Fintype ι_k] [DecidableEq ι_k] [Fintype μ_k] [DecidableEq μ_k]
  [Fintype κ_k2] [DecidableEq κ_k2] [Fintype κ_k3] [DecidableEq κ_k3]

/-- Extract a three-input `FeedbackPlant` from a `BosonicSLH` model over partitioned input
channels `(κ_p1 ⊕ κ_p2) ⊕ κ_p3` and controller-bound output channels `out_pk`. -/
noncomputable def toFeedbackPlant (P : BosonicSLH ι_p ((κ_p1 ⊕ κ_p2) ⊕ κ_p3) μ_p)
    (out_pk : κ_pk → (κ_p1 ⊕ κ_p2) ⊕ κ_p3) : FeedbackPlant ι_p μ_p κ_p1 κ_p2 κ_p3 κ_pk where
  Ap := sysA P; Ep := sysE P
  Bp1 := (sysB P).submatrix id (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
  Bp2 := (sysB P).submatrix id (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr))
  Bp3 := (sysB P).submatrix id (Sum.map Sum.inr Sum.inr)
  Cpk := (sysC P).submatrix (Sum.map out_pk out_pk) id
  Dpk1 := (sysD P).submatrix (Sum.map out_pk out_pk)
    (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
  Dpk2 := (sysD P).submatrix (Sum.map out_pk out_pk)
    (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr))
  Dpk3 := (sysD P).submatrix (Sum.map out_pk out_pk) (Sum.map Sum.inr Sum.inr)

/-- Field equations for `toFeedbackPlant P out_pk`. -/
theorem toFeedbackPlant_def (P : BosonicSLH ι_p ((κ_p1 ⊕ κ_p2) ⊕ κ_p3) μ_p)
    (out_pk : κ_pk → (κ_p1 ⊕ κ_p2) ⊕ κ_p3) :
    (toFeedbackPlant P out_pk).Ap = sysA P ∧ (toFeedbackPlant P out_pk).Ep = sysE P ∧
    (toFeedbackPlant P out_pk).Bp1 = (sysB P).submatrix id
      (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)) ∧
    (toFeedbackPlant P out_pk).Bp2 = (sysB P).submatrix id
      (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ∧
    (toFeedbackPlant P out_pk).Bp3 = (sysB P).submatrix id (Sum.map Sum.inr Sum.inr) ∧
    (toFeedbackPlant P out_pk).Cpk = (sysC P).submatrix (Sum.map out_pk out_pk) id ∧
    (toFeedbackPlant P out_pk).Dpk1 = (sysD P).submatrix (Sum.map out_pk out_pk)
      (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)) ∧
    (toFeedbackPlant P out_pk).Dpk2 = (sysD P).submatrix (Sum.map out_pk out_pk)
      (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ∧
    (toFeedbackPlant P out_pk).Dpk3 =
      (sysD P).submatrix (Sum.map out_pk out_pk) (Sum.map Sum.inr Sum.inr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Quadrature blocks of `toFeedbackPlant P out_pk` equal the corresponding `quadTransform`
submatrices of `quadA P, quadB P, quadC P, quadD P, quadE P`. -/
theorem quadTransform_toFeedbackPlant (P : BosonicSLH ι_p ((κ_p1 ⊕ κ_p2) ⊕ κ_p3) μ_p)
    (out_pk : κ_pk → (κ_p1 ⊕ κ_p2) ⊕ κ_p3) :
    quadTransform (toFeedbackPlant P out_pk).Ap = quadA P ∧
    quadTransform (toFeedbackPlant P out_pk).Ep = quadE P ∧
    quadTransform (toFeedbackPlant P out_pk).Bp1 = (quadB P).submatrix id
      (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)) ∧
    quadTransform (toFeedbackPlant P out_pk).Bp2 = (quadB P).submatrix id
      (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ∧
    quadTransform (toFeedbackPlant P out_pk).Bp3 =
      (quadB P).submatrix id (Sum.map Sum.inr Sum.inr) ∧
    quadTransform (toFeedbackPlant P out_pk).Cpk =
      (quadC P).submatrix (Sum.map out_pk out_pk) id ∧
    quadTransform (toFeedbackPlant P out_pk).Dpk1 = (quadD P).submatrix (Sum.map out_pk out_pk)
      (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)) ∧
    quadTransform (toFeedbackPlant P out_pk).Dpk2 = (quadD P).submatrix (Sum.map out_pk out_pk)
      (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ∧
    quadTransform (toFeedbackPlant P out_pk).Dpk3 =
      (quadD P).submatrix (Sum.map out_pk out_pk) (Sum.map Sum.inr Sum.inr) :=
  ⟨rfl, rfl, quadTransform_submatrix_id_left (Sum.inl ∘ Sum.inl) (sysB P),
    quadTransform_submatrix_id_left (Sum.inl ∘ Sum.inr) (sysB P),
    quadTransform_submatrix_id_left (Sum.inr : κ_p3 → _) (sysB P),
    quadTransform_submatrix_id_right out_pk (sysC P),
    quadTransform_submatrix_ex out_pk (Sum.inl ∘ Sum.inl) (sysD P),
    quadTransform_submatrix_ex out_pk (Sum.inl ∘ Sum.inr) (sysD P),
    quadTransform_submatrix_ex out_pk (Sum.inr : κ_p3 → _) (sysD P)⟩

/-- Extract a `CausalFeedbackController` from a `BosonicSLH` model on `(κ_pk ⊕ κ_k2) ⊕ κ_k3`
with plant-bound output selector `out_kp`. -/
noncomputable def toCausalFeedbackController (K : BosonicSLH ι_k ((κ_pk ⊕ κ_k2) ⊕ κ_k3) μ_k)
    (out_kp : κ_p3 → (κ_pk ⊕ κ_k2) ⊕ κ_k3) :
    CausalFeedbackController ι_k μ_k κ_pk κ_k2 κ_k3 κ_p3 where
  Ak := sysA K; Ek := sysE K
  Bk1 := (sysB K).submatrix id (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl))
  Bk2 := (sysB K).submatrix id (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr))
  Bk3 := (sysB K).submatrix id (Sum.map Sum.inr Sum.inr)
  Ckp := (sysC K).submatrix (Sum.map out_kp out_kp) id
  Dkp2 := (sysD K).submatrix (Sum.map out_kp out_kp)
    (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr))
  Dkp3 := (sysD K).submatrix (Sum.map out_kp out_kp) (Sum.map Sum.inr Sum.inr)

/-- Field equations for `toCausalFeedbackController K out_kp`. -/
theorem toCausalFeedbackController_def (K : BosonicSLH ι_k ((κ_pk ⊕ κ_k2) ⊕ κ_k3) μ_k)
    (out_kp : κ_p3 → (κ_pk ⊕ κ_k2) ⊕ κ_k3) :
    (toCausalFeedbackController K out_kp).Ak = sysA K ∧
    (toCausalFeedbackController K out_kp).Ek = sysE K ∧
    (toCausalFeedbackController K out_kp).Bk1 = (sysB K).submatrix id
      (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)) ∧
    (toCausalFeedbackController K out_kp).Bk2 = (sysB K).submatrix id
      (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ∧
    (toCausalFeedbackController K out_kp).Bk3 = (sysB K).submatrix id (Sum.map Sum.inr Sum.inr) ∧
    (toCausalFeedbackController K out_kp).Ckp = (sysC K).submatrix (Sum.map out_kp out_kp) id ∧
    (toCausalFeedbackController K out_kp).Dkp2 = (sysD K).submatrix (Sum.map out_kp out_kp)
      (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ∧
    (toCausalFeedbackController K out_kp).Dkp3 =
      (sysD K).submatrix (Sum.map out_kp out_kp) (Sum.map Sum.inr Sum.inr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [Fintype κ_p3] [DecidableEq κ_p3] in
/-- Causality vanishing of the in-loop feedthrough block `Dkp1` for `toCausalFeedbackController`. -/
theorem toCausalFeedbackController_Dkp1_eq_zero (K : BosonicSLH ι_k ((κ_pk ⊕ κ_k2) ⊕ κ_k3) μ_k)
    (out_kp : κ_p3 → (κ_pk ⊕ κ_k2) ⊕ κ_k3)
    (hcausal : ∀ r s, K.S (out_kp r) (Sum.inl (Sum.inl s)) = 0) :
    (sysD K).submatrix (Sum.map out_kp out_kp)
      (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)) = 0 := by
  ext (r | r) (s | s) <;> simp [sysD_def, doubledUp_def, conjMat_apply, hcausal r s]

/-- Quadrature blocks of `toCausalFeedbackController K out_kp` agree with submatrices of
`quadA K, quadB K, quadC K, quadD K, quadE K`. -/
theorem quadTransform_toCausalFeedbackController (K : BosonicSLH ι_k ((κ_pk ⊕ κ_k2) ⊕ κ_k3) μ_k)
    (out_kp : κ_p3 → (κ_pk ⊕ κ_k2) ⊕ κ_k3) :
    quadTransform (toCausalFeedbackController K out_kp).Ak = quadA K ∧
    quadTransform (toCausalFeedbackController K out_kp).Ek = quadE K ∧
    quadTransform (toCausalFeedbackController K out_kp).Bk1 = (quadB K).submatrix id
      (Sum.map (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)) ∧
    quadTransform (toCausalFeedbackController K out_kp).Bk2 = (quadB K).submatrix id
      (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ∧
    quadTransform (toCausalFeedbackController K out_kp).Bk3 =
      (quadB K).submatrix id (Sum.map Sum.inr Sum.inr) ∧
    quadTransform (toCausalFeedbackController K out_kp).Ckp =
      (quadC K).submatrix (Sum.map out_kp out_kp) id ∧
    quadTransform (toCausalFeedbackController K out_kp).Dkp2 = (quadD K).submatrix
      (Sum.map out_kp out_kp) (Sum.map (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) ∧
    quadTransform (toCausalFeedbackController K out_kp).Dkp3 =
      (quadD K).submatrix (Sum.map out_kp out_kp) (Sum.map Sum.inr Sum.inr) :=
  ⟨rfl, rfl, quadTransform_submatrix_id_left (Sum.inl ∘ Sum.inl) (sysB K),
    quadTransform_submatrix_id_left (Sum.inl ∘ Sum.inr) (sysB K),
    quadTransform_submatrix_id_left (Sum.inr : κ_k3 → _) (sysB K),
    quadTransform_submatrix_id_right out_kp (sysC K),
    quadTransform_submatrix_ex out_kp (Sum.inl ∘ Sum.inr) (sysD K),
    quadTransform_submatrix_ex out_kp (Sum.inr : κ_k3 → _) (sysD K)⟩

/-- Remark 8.1 algebraic loop-free elimination: when `P.Dpk3 = 0`, an arbitrary controller
feedthrough `Dkp1` eliminates cleanly with no algebraic loop, reducing to `closedLoopSysA`
when `Dkp1 = 0`. -/
theorem closedLoop_remark81_elimination {M : Type*} [AddCommGroup M] [Module ℂ M]
    (P : FeedbackPlant ι_p μ_p κ_p1 κ_p2 κ_p3 κ_pk)
    (K : CausalFeedbackController ι_k μ_k κ_pk κ_k2 κ_k3 κ_p3) (hDpk3 : P.Dpk3 = 0)
    (Dkp1 : Matrix (κ_p3 ⊕ κ_p3) (κ_pk ⊕ κ_pk) ℂ) (B12 : Matrix (ι_p ⊕ ι_p) (ι_k ⊕ ι_k) ℂ)
    (B21 : Matrix (ι_k ⊕ ι_k) (ι_p ⊕ ι_p) ℂ) (ap_dt : ι_p ⊕ ι_p → M) (ak_dt : ι_k ⊕ ι_k → M)
    (vp_dt : μ_p ⊕ μ_p → M) (vk_dt : μ_k ⊕ μ_k → M) (wp_dt dBp2 : κ_p2 ⊕ κ_p2 → M)
    (wk_dt dBk3 : κ_k3 ⊕ κ_k3 → M) (dBp1 : κ_p1 ⊕ κ_p1 → M) (dBk2 : κ_k2 ⊕ κ_k2 → M) :
    let dBk1 := matAct P.Cpk ap_dt + matAct P.Dpk1 dBp1 + matAct P.Dpk2 (dBp2 + wp_dt)
    let dBp3 := controllerFeedbackOut K ak_dt dBk2 dBk3 wk_dt + matAct Dkp1 dBk1
    let dap := matAct P.Ap ap_dt + matAct B12 ak_dt + matAct P.Ep vp_dt +
      matAct P.Bp1 dBp1 + matAct P.Bp2 (dBp2 + wp_dt) + matAct P.Bp3 dBp3
    let dak := matAct K.Ak ak_dt + matAct B21 ap_dt + matAct K.Ek vk_dt +
      matAct K.Bk1 dBk1 + matAct K.Bk2 dBk2 + matAct K.Bk3 (dBk3 + wk_dt)
    Sum.elim dap dak =
      matAct (fromBlocks (P.Ap + P.Bp3 * Dkp1 * P.Cpk) (P.Bp3 * K.Ckp + B12)
        (K.Bk1 * P.Cpk + B21) K.Ak) (Sum.elim ap_dt ak_dt) +
      matAct (fromBlocks (P.Bp2 + P.Bp3 * Dkp1 * P.Dpk2) (P.Bp3 * K.Dkp3)
        (K.Bk1 * P.Dpk2) K.Bk3) (Sum.elim wp_dt wk_dt) +
      matAct (closedLoopSysE P K) (Sum.elim vp_dt vk_dt) +
      matAct (fromBlocks
        (fromCols (P.Bp1 + P.Bp3 * Dkp1 * P.Dpk1) (P.Bp2 + P.Bp3 * Dkp1 * P.Dpk2))
        (fromCols (P.Bp3 * K.Dkp2) (P.Bp3 * K.Dkp3))
        (fromCols (K.Bk1 * P.Dpk1) (K.Bk1 * P.Dpk2)) (fromCols K.Bk2 K.Bk3))
        (Sum.elim (Sum.elim dBp1 dBp2) (Sum.elim dBk2 dBk3)) ∧
    plantFeedbackOut P ap_dt dBp1 dBp2 wp_dt dBp3 = dBk1 ∧
    (Dkp1 = 0 → fromBlocks (P.Ap + P.Bp3 * Dkp1 * P.Cpk) (P.Bp3 * K.Ckp + B12)
      (K.Bk1 * P.Cpk + B21) K.Ak = closedLoopSysA P K B12 B21) := by
  have hE : closedLoopSysE P K = fromBlocks P.Ep 0 0 K.Ek := rfl
  have hcfo' : ∀ (a : ι_k ⊕ ι_k → M) (b : κ_k2 ⊕ κ_k2 → M) (c d : κ_k3 ⊕ κ_k3 → M),
      controllerFeedbackOut K a b c d =
        matAct K.Ckp a + matAct K.Dkp2 b + matAct K.Dkp3 (c + d) := fun _ _ _ _ ↦ rfl
  have hpfo : ∀ (a : ι_p ⊕ ι_p → M) (b : κ_p1 ⊕ κ_p1 → M) (c d : κ_p2 ⊕ κ_p2 → M)
      (e : κ_p3 ⊕ κ_p3 → M), plantFeedbackOut P a b c d e =
        matAct P.Cpk a + matAct P.Dpk1 b + matAct P.Dpk2 (c + d) + matAct P.Dpk3 e :=
    fun _ _ _ _ _ ↦ rfl
  have hA : closedLoopSysA P K B12 B21 =
      fromBlocks P.Ap (P.Bp3 * K.Ckp + B12) (K.Bk1 * P.Cpk + B21)
        (K.Ak + K.Bk1 * P.Dpk3 * K.Ckp) := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [hE, hcfo', matAct_fromBlocks_ex, matAct_fromCols_ex, matAct_add_left_ex,
      matAct_add_right_ex, matAct_zero_ex, ← matAct_mul_ex, Matrix.mul_assoc]
    ext (_ | _) <;> simp only [Pi.add_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr] <;> abel
  · simp only [hpfo, hDpk3, matAct_zero_ex, add_zero]
  · intro hD0; subst hD0
    simp only [hA, hDpk3, Matrix.zero_mul, Matrix.mul_zero, add_zero]

end PartitionDefs

/-- Concrete 2-cavity plant `BosonicSLH` over `(Fin 1 ⊕ Fin 1) ⊕ Fin 1`. -/
noncomputable def twoCavityPlant (ω_p γ_1 γ_2 : ℝ) :
    BosonicSLH (Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 0) where
  Ωminus := Matrix.of !![(ω_p : ℂ)]; Ωplus := 0; Cplus := 0; S := 1; K := 0
  Cminus := Matrix.of fun i _ ↦ match i with
    | Sum.inl (Sum.inl 0) => (Real.sqrt γ_1 : ℂ) | _ => (Real.sqrt γ_2 : ℂ)
  hΩminus := by ext i j; fin_cases i; fin_cases j; simp [matrix_of_coe']
  hΩplus := rfl
  hS_mul := by simp
  hS_conj_mul := by simp

private def twoCavityS : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) | Sum.inl (Sum.inr _), Sum.inr _
    | Sum.inr _, Sum.inl (Sum.inl _) => 1 | _, _ => 0

private lemma twoCavityS_mul_conj : twoCavityS * twoCavitySᴴ = 1 := by
  ext ((i | i) | i) ((j | j) | j) <;> fin_cases i <;> fin_cases j <;>
    simp [twoCavityS, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma twoCavityS_conj_mul : twoCavitySᴴ * twoCavityS = 1 := by
  ext ((i | i) | i) ((j | j) | j) <;> fin_cases i <;> fin_cases j <;>
    simp [twoCavityS, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Concrete causal controller `BosonicSLH` with `S (inl (inl 0)) (inl (inl 0)) = 0` (`Dkp1 = 0`).
-/
noncomputable def twoCavityController (ω_k γ_k : ℝ) :
    BosonicSLH (Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 0) where
  Ωminus := Matrix.of !![(ω_k : ℂ)]; Ωplus := 0; Cplus := 0; S := twoCavityS; K := 0
  Cminus := Matrix.of fun i _ ↦ match i with
    | Sum.inr 0 => 0 | _ => (Real.sqrt γ_k : ℂ)
  hΩminus := by ext i j; fin_cases i; fin_cases j; simp [matrix_of_coe']
  hΩplus := rfl; hS_mul := twoCavityS_mul_conj; hS_conj_mul := twoCavityS_conj_mul

/-- Verification of causality (`Dkp1 = 0`), `closedLoop_inLoop_elimination`, and quadrature
intertwining on the concrete 2-cavity causal coherent feedback network. -/
theorem twoCavityCausal_closedLoop_verified {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ω_p γ_1 γ_2 ω_k γ_k : ℝ) (B12 B21 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
    (ap_dt ak_dt : Fin 1 ⊕ Fin 1 → M) (vp_dt vk_dt : Fin 0 ⊕ Fin 0 → M)
    (wp_dt dBp2 wk_dt dBk3 dBp1 dBk2 : Fin 1 ⊕ Fin 1 → M) :
    let P := toFeedbackPlant (twoCavityPlant ω_p γ_1 γ_2)
      (fun _ : Fin 1 ↦ Sum.inl (Sum.inl (0 : Fin 1)))
    let K := toCausalFeedbackController (twoCavityController ω_k γ_k)
      (fun _ : Fin 1 ↦ Sum.inl (Sum.inl (0 : Fin 1)))
    (∀ s : Fin 1, (twoCavityController ω_k γ_k).S (Sum.inl (Sum.inl 0))
      (Sum.inl (Sum.inl s)) = 0) ∧
    (let dBp3 := controllerFeedbackOut K ak_dt dBk2 dBk3 wk_dt
     let dBk1 := plantFeedbackOut P ap_dt dBp1 dBp2 wp_dt dBp3
     let dap := matAct P.Ap ap_dt + matAct B12 ak_dt + matAct P.Ep vp_dt +
       matAct P.Bp1 dBp1 + matAct P.Bp2 (dBp2 + wp_dt) + matAct P.Bp3 dBp3
     let dak := matAct K.Ak ak_dt + matAct B21 ap_dt + matAct K.Ek vk_dt +
       matAct K.Bk1 dBk1 + matAct K.Bk2 dBk2 + matAct K.Bk3 (dBk3 + wk_dt)
     Sum.elim dap dak = matAct (closedLoopSysA P K B12 B21) (Sum.elim ap_dt ak_dt) +
       matAct (closedLoopSysBw P K) (Sum.elim wp_dt wk_dt) +
       matAct (closedLoopSysE P K) (Sum.elim vp_dt vk_dt) +
       matAct (closedLoopSysG P K) (Sum.elim (Sum.elim dBp1 dBp2) (Sum.elim dBk2 dBk3))) ∧
    (closedLoopQuadA P K B12 B21 = quadBlockDiag2 (Fin 1) (Fin 1) *
      closedLoopSysA P K B12 B21 * (quadBlockDiag2 (Fin 1) (Fin 1))ᴴ) ∧
    (closedLoopQuadG P K = quadBlockDiag2 (Fin 1) (Fin 1) *
      closedLoopSysG P K * (quadBlockDiag4 (Fin 1) (Fin 1) (Fin 1) (Fin 1))ᴴ) ∧
    (closedLoopQuadB P K = quadBlockDiag2 (Fin 1) (Fin 1) *
      closedLoopSysBw P K * (quadBlockDiag2 (Fin 1) (Fin 1))ᴴ) ∧
    (closedLoopQuadE P K = quadBlockDiag2 (Fin 1) (Fin 1) *
      closedLoopSysE P K * (quadBlockDiag2 (Fin 0) (Fin 0))ᴴ) ∧
    (closedLoopQuadC (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) 0 =
      quadratureUnitary (Fin 1) * closedLoopSysC (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) 0 *
        (quadBlockDiag2 (Fin 1) (Fin 1))ᴴ) :=
  ⟨fun s ↦ by fin_cases s; rfl,
   closedLoop_inLoop_elimination _ _ B12 B21 ap_dt ak_dt vp_dt vk_dt wp_dt dBp2 wk_dt dBk3
     dBp1 dBk2,
   closedLoopQuadA_eq_intertwine _ _ B12 B21, closedLoopQuadG_eq_intertwine _ _,
   closedLoopQuadBEC_eq_intertwine _ _ 0 0⟩

private def sec82PlantChanEquiv : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 3 where
  toFun | Sum.inl (Sum.inl _) => 0 | Sum.inl (Sum.inr _) => 1 | Sum.inr _ => 2
  invFun | ⟨0, _⟩ => Sum.inl (Sum.inl 0) | ⟨1, _⟩ => Sum.inl (Sum.inr 0) | ⟨2, _⟩ => Sum.inr 0
  left_inv | Sum.inl (Sum.inl ⟨0, _⟩) | Sum.inl (Sum.inr ⟨0, _⟩) | Sum.inr ⟨0, _⟩ => rfl
  right_inv | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

private def sec82MembraneChanEquiv : (Fin 1 ⊕ Fin 1) ⊕ Fin 0 ≃ Fin 2 where
  toFun | Sum.inl (Sum.inl _) => 0 | Sum.inl (Sum.inr _) => 1 | Sum.inr x => Fin.elim0 x
  invFun | ⟨0, _⟩ => Sum.inl (Sum.inl 0) | ⟨1, _⟩ => Sum.inl (Sum.inr 0)
  left_inv | Sum.inl (Sum.inl ⟨0, _⟩) | Sum.inl (Sum.inr ⟨0, _⟩) => rfl | Sum.inr x => Fin.elim0 x
  right_inv | ⟨0, _⟩ | ⟨1, _⟩ => rfl

/-- Reindexed Subsection 8.2 plant `BosonicSLH` over `(Fin 1 ⊕ Fin 1) ⊕ Fin 1`. -/
noncomputable def sec82PlantSLH (γ_s Γ_s Ω_s κ_ext : ℝ) :
    BosonicSLH (Fin 2) ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 0) :=
  let P := cascadeBosonicSLH γ_s Γ_s Ω_s κ_ext
  { Ωminus := P.Ωminus, Ωplus := P.Ωplus, S := 1, K := 0
    Cminus := P.Cminus.submatrix sec82PlantChanEquiv id
    Cplus := P.Cplus.submatrix sec82PlantChanEquiv id
    hΩminus := P.hΩminus, hΩplus := P.hΩplus, hS_mul := by simp, hS_conj_mul := by simp }

/-- Reindexed Subsection 8.2 membrane controller `BosonicSLH` over `(Fin 1 ⊕ Fin 1) ⊕ Fin 0`. -/
noncomputable def sec82ControllerSLH (γ_m Γ_m Ω_m : ℝ) :
    BosonicSLH (Fin 1) ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) (Fin 0) :=
  let M := membraneBosonicSLH γ_m Γ_m Ω_m
  { Ωminus := M.Ωminus, Ωplus := M.Ωplus, S := 1, K := 0
    Cminus := M.Cminus.submatrix sec82MembraneChanEquiv id
    Cplus := M.Cplus.submatrix sec82MembraneChanEquiv id
    hΩminus := M.hΩminus, hΩplus := M.hΩplus, hS_mul := by simp, hS_conj_mul := by simp }

/-- Subsection 8.2 Remark 8.1 verification: selecting `out_pk _ := inl (inr 0)` gives `Dpk3 = 0`
and `Dpk2 = 1`, while selecting `out_kp _ := inl (inl 0)` gives `K.Ckp` entry `-(2 * √Γ_m)`. -/
theorem sec82_feedback_instantiation (γ_s Γ_s Ω_s κ_ext γ_m Γ_m Ω_m : ℝ) :
    let P := toFeedbackPlant (sec82PlantSLH γ_s Γ_s Ω_s κ_ext)
      (fun _ : Fin 1 ↦ Sum.inl (Sum.inr (0 : Fin 1)))
    let K := toCausalFeedbackController (sec82ControllerSLH γ_m Γ_m Ω_m)
      (fun _ : Fin 1 ↦ Sum.inl (Sum.inl (0 : Fin 1)))
    P.Dpk3 = 0 ∧ P.Dpk2 = 1 ∧ K.Dkp2 = 0 ∧
    (quadTransform K.Ckp) (Sum.inr 0) (Sum.inl 0) = -(2 * (Real.sqrt Γ_m : ℂ)) := by
  intro P K; refine ⟨?_, ?_, ?_, ?_⟩
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [P, toFeedbackPlant, sysD_def, sec82PlantSLH, doubledUp_def, Matrix.one_apply]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [P, toFeedbackPlant, sysD_def, sec82PlantSLH, doubledUp_def, Matrix.one_apply]
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [K, toCausalFeedbackController, sysD_def, sec82ControllerSLH, doubledUp_def,
        Matrix.one_apply]
  · have hC : K.Ckp = (sysC (membraneBosonicSLH γ_m Γ_m Ω_m)).submatrix
        (Sum.map (sec82MembraneChanEquiv ∘ fun _ : Fin 1 ↦ Sum.inl (Sum.inl (0 : Fin 1)))
          (sec82MembraneChanEquiv ∘ fun _ : Fin 1 ↦ Sum.inl (Sum.inl (0 : Fin 1)))) id := by
      ext (r | r) (s | s) <;>
        simp [K, toCausalFeedbackController, sec82ControllerSLH, sysC_def, doubledUp_def,
          conjMat_apply]
    rw [hC, quadTransform_submatrix_id_right, quadTransform_def',
      show quadratureUnitary (Fin 2) * sysC (membraneBosonicSLH γ_m Γ_m Ω_m) *
        (quadratureUnitary (Fin 1))ᴴ = quadC (membraneBosonicSLH γ_m Γ_m Ω_m) by rfl,
      (membraneBosonicSLH_quadDCBA γ_m Γ_m Ω_m).2.1]
    simp [sec82MembraneChanEquiv, matrix_of_coe']

end FeedbackPartitions

/-! ### Subsection 8.1: Performance Variables (`syn_performance`) and Cavity Cooling -/

section PerformanceVariables
section PerfDefs
variable {M ι_p ι_k κ_p2 κ_k3 κ_z : Type*} [AddCommGroup M] [Module ℂ M] [Fintype ι_p]
  [Fintype ι_k] [Fintype κ_p2] [Fintype κ_k3]

/-- Closed-loop bosonic performance variable vector
$\breve{\mathbf{z}}(t) = [\mathcal{C}_p, \mathcal{C}_k] [\breve{\mathbf{a}}_p;
\breve{\mathbf{a}}_k] + \mathcal{D}_z \breve{\mathbf{w}}(t)$ (`syn_performance`, L2975). -/
def closedLoopPerfVar (Cp : Matrix (κ_z ⊕ κ_z) (ι_p ⊕ ι_p) ℂ)
    (Ck : Matrix (κ_z ⊕ κ_z) (ι_k ⊕ ι_k) ℂ)
    (Dz : Matrix (κ_z ⊕ κ_z) ((κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3)) ℂ)
    (ap : ι_p ⊕ ι_p → M) (ak : ι_k ⊕ ι_k → M)
    (w : (κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3) → M) : κ_z ⊕ κ_z → M :=
  matAct (closedLoopSysC Cp Ck) (Sum.elim ap ak) + matAct Dz w

/-- Definition lemma for `closedLoopPerfVar`. -/
theorem closedLoopPerfVar_def (Cp : Matrix (κ_z ⊕ κ_z) (ι_p ⊕ ι_p) ℂ)
    (Ck : Matrix (κ_z ⊕ κ_z) (ι_k ⊕ ι_k) ℂ)
    (Dz : Matrix (κ_z ⊕ κ_z) ((κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3)) ℂ)
    (ap : ι_p ⊕ ι_p → M) (ak : ι_k ⊕ ι_k → M)
    (w : (κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3) → M) :
    closedLoopPerfVar Cp Ck Dz ap ak w =
      matAct (closedLoopSysC Cp Ck) (Sum.elim ap ak) + matAct Dz w := by rfl

variable [DecidableEq ι_p] [DecidableEq ι_k] [DecidableEq κ_p2] [DecidableEq κ_k3]
  [Fintype κ_z] [DecidableEq κ_z]

/-- Closed-loop quadrature performance variable vector
$\tilde{\mathbf{z}}(t) = \mathbb{C}_{\mathrm{cl}} \mathbf{x}(t) + \mathbb{D}_{\mathrm{cl}}
\tilde{\mathbf{w}}(t)$ (`dec31-9`). -/
noncomputable def quadClosedLoopPerfVar (Cp : Matrix (κ_z ⊕ κ_z) (ι_p ⊕ ι_p) ℂ)
    (Ck : Matrix (κ_z ⊕ κ_z) (ι_k ⊕ ι_k) ℂ)
    (Dz : Matrix (κ_z ⊕ κ_z) ((κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3)) ℂ)
    (x : (ι_p ⊕ ι_p) ⊕ (ι_k ⊕ ι_k) → M)
    (w_q : (κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3) → M) : κ_z ⊕ κ_z → M :=
  matAct (closedLoopQuadC Cp Ck) x + matAct (closedLoopQuadD Dz) w_q

/-- Definition lemma for `quadClosedLoopPerfVar`. -/
theorem quadClosedLoopPerfVar_def (Cp : Matrix (κ_z ⊕ κ_z) (ι_p ⊕ ι_p) ℂ)
    (Ck : Matrix (κ_z ⊕ κ_z) (ι_k ⊕ ι_k) ℂ)
    (Dz : Matrix (κ_z ⊕ κ_z) ((κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3)) ℂ)
    (x : (ι_p ⊕ ι_p) ⊕ (ι_k ⊕ ι_k) → M)
    (w_q : (κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3) → M) :
    quadClosedLoopPerfVar Cp Ck Dz x w_q =
      matAct (closedLoopQuadC Cp Ck) x + matAct (closedLoopQuadD Dz) w_q := by rfl

/-- Quadrature equivalence $\tilde{\mathbf{z}} = V_{\kappa_z} \breve{\mathbf{z}}$ for the
closed-loop performance variable vector (`syn_performance`–`dec31-9`). -/
theorem quadClosedLoopPerfVar_eq (Cp : Matrix (κ_z ⊕ κ_z) (ι_p ⊕ ι_p) ℂ)
    (Ck : Matrix (κ_z ⊕ κ_z) (ι_k ⊕ ι_k) ℂ)
    (Dz : Matrix (κ_z ⊕ κ_z) ((κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3)) ℂ)
    (ap : ι_p ⊕ ι_p → M) (ak : ι_k ⊕ ι_k → M)
    (w : (κ_p2 ⊕ κ_p2) ⊕ (κ_k3 ⊕ κ_k3) → M) :
    let x := matAct (quadBlockDiag2 ι_p ι_k) (Sum.elim ap ak)
    let w_q := matAct (quadBlockDiag2 κ_p2 κ_k3) w
    quadClosedLoopPerfVar Cp Ck Dz x w_q =
      matAct (quadratureUnitary κ_z) (closedLoopPerfVar Cp Ck Dz ap ak w) := by
  have hD_def : closedLoopQuadD Dz = quadratureUnitary κ_z * Dz * (quadBlockDiag2 κ_p2 κ_k3)ᴴ :=
    rfl
  have hC : closedLoopQuadC Cp Ck * quadBlockDiag2 ι_p ι_k =
      quadratureUnitary κ_z * closedLoopSysC Cp Ck := by
    have hU : (quadBlockDiag2 ι_p ι_k)ᴴ * quadBlockDiag2 ι_p ι_k = 1 := by
      simp [quadBlockDiag2_def', fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
    have hCEq := (closedLoopQuadBEC_eq_intertwine (⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ :
        FeedbackPlant ι_p ι_p ι_p ι_p ι_p ι_p) (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ :
        CausalFeedbackController ι_k ι_k ι_p ι_p ι_p ι_p) Cp Ck).2.2
    rw [hCEq, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hD : closedLoopQuadD Dz * quadBlockDiag2 κ_p2 κ_k3 = quadratureUnitary κ_z * Dz := by
    have hU : (quadBlockDiag2 κ_p2 κ_k3)ᴴ * quadBlockDiag2 κ_p2 κ_k3 = 1 := by
      simp [quadBlockDiag2_def', fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
    rw [hD_def, Matrix.mul_assoc, hU, Matrix.mul_one]
  dsimp only; rw [quadClosedLoopPerfVar_def, closedLoopPerfVar_def, ← matAct_mul_ex,
    ← matAct_mul_ex, hC, hD, matAct_mul_ex, matAct_mul_ex, ← matAct_add_right_ex]

end PerfDefs

/-- General $\ast$-algebra cavity-cooling identity (L2983): if `q, p` are self-adjoint elements of
a complex $\ast$-algebra `A` satisfying `[q, p] = \imath \cdot 1`, then
$\mathbf{a}^\ast \mathbf{a} = \frac{1}{2}(\mathbf{q}^2 + \mathbf{p}^2 - 1)$ for
$\mathbf{a} = \frac{1}{\sqrt{2}}(\mathbf{q} + \imath \mathbf{p})$. -/
theorem star_annihil_mul_annihil_eq_quadrature {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (q p : A) (hq : star q = q) (hp : star p = p)
    (hccr : q * p - p * q = Complex.I • (1 : A)) :
    let a := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q + Complex.I • p)
    star a * a = (1 / 2 : ℂ) • (q * q + p * p - (1 : A)) := by
  intro a
  have ha_star : star a = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q - Complex.I • p) := by
    simp only [a, star_smul, star_add, hq, hp, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  rw [ha_star, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_sqrt_two_sq_ex]
  have hexp : (q - Complex.I • p) * (q + Complex.I • p) =
      q * q + p * p + Complex.I • (q * p - p * q) := by
    rw [sub_mul, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
      smul_sub]; simp only [sub_eq_add_neg]; abel
  rw [hexp, hccr, smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg]

end PerformanceVariables
end Papers.arxiv_2205_04080

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugba Pakel, Tugce Pekacar Calci, Sait
   Halicioglu, Abdullah Harmanci, Burcu Ungor, "The Natural partial order on modules",
   arXiv:2210.00456, https://arxiv.org/abs/2210.00456. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2210_00456.SemigroupAndRingOrders

/-!
# Compatibility Rules, Counterexamples, and Idempotent Inequalities for the Mitsch Order

Formalization of the scalar-multiplication, addition, integer-multiple, and idempotent
results in Section 4 of *The Natural partial order on modules* (`arXiv:2210.00456`), covering:
- the upper-triangular ring $\begin{pmatrix} \mathbb{Z} & \mathbb{Z}_6 \\ 0 & \mathbb{Z}_6
  \end{pmatrix}$ via `Algebra.MoritaPairing.MatrixRing` over `PUnit`, showing that `mitschLE` need
  not be preserved under left multiplication (`compatEx_not_mitschLE_mul_left`);
- unit, central, and right/left duo compatibility criteria (`mitschLE_iff_mul_unit_end`,
  `mitschLE_iff_forall_isUnit_end`, `mitschLE_iff_smul_unit_ring`,
  `mitschLE_iff_forall_isUnit_ring`, `mitschLE_smul_of_mem_center`, `mitschLE_end_of_mem_center`,
  `mitschLE_smul_of_isRightDuoRing`, `mitschLE_end_of_isLeftDuoRing`);
- addition incompatibility in $M_2(\mathbb{Q})$ (`addEx_not_mitschLE_add`) and integer-multiple
  characterizations (`mitschLE_iff_forall_zsmul_both`, `mitschLE_of_forall_zsmul_left`,
  `zsmul_left_counterexample`, `not_mitschLE_imp_forall_zsmul_left`,
  `forall_zsmul_left_mitschLE_iff`);
- idempotent endomorphism inequalities for fully invariant cyclic submodules and duo modules
  (`mitschLE_end_of_isIdempotentElem_of_isFullyInvariant`,
  `Module.IsDuo.mitschLE_end_of_isIdempotentElem`), alongside counterexamples, universal disproofs,
  and sharp repairs over $U_2(\mathbb{Z}_2)$ for right idempotent multiplication
  (`mitschLE_smul_of_isIdempotentElem_of_mem_center`,
  `mitschLE_smul_of_isIdempotentElem_of_commRing`).
-/

public section

namespace Papers.arxiv_2210_00456

section CompatibilityCounterexampleAndRules

/-- Upper-triangular Morita context $\begin{pmatrix} R & V \\ 0 & S \end{pmatrix}$ associated to
an $(R, S)$-bimodule ${}_R V_S$ with zero lower-left component `PUnit` and trivial pairings. -/
@[expose]
def upperTriMoritaContext (R S V : Type*) [Ring R] [Ring S] [AddCommGroup V]
    [Module R V] [Module Sᵐᵒᵖ V] :
    Algebra.MoritaPairing ℤ R S V PUnit where
  fstPairing := 0
  sndPairing := 0
  fstPairing_smul_left _ _ _ := (mul_zero _).symm
  fstPairing_smul_right _ _ _ := (zero_mul _).symm
  fstPairing_balance _ _ _ := rfl
  sndPairing_smul_left _ _ _ := (mul_zero _).symm
  sndPairing_smul_right _ _ _ := (zero_mul _).symm
  sndPairing_balance _ _ _ := rfl
  fstPairing_smul_eq_sndPairing p p' _ := (zero_smul R p').trans (zero_smul Sᵐᵒᵖ p).symm
  sndPairing_smul_eq_fstPairing _ _ _ := rfl

/-- The upper-triangular ring $\begin{pmatrix} \mathbb{Z} & \mathbb{Z}_6 \\ 0 & \mathbb{Z}_6
\end{pmatrix}$ used in the scalar-multiplication incompatibility counterexample. -/
abbrev UpperTriZMod6 : Type :=
  (upperTriMoritaContext ℤ (ZMod 6) (ZMod 6)).MatrixRing

/-- The element $m_1 = \begin{pmatrix} 2 & \bar{2} \\ 0 & \bar{3} \end{pmatrix} \in
\mathrm{UpperTriZMod6}$. -/
@[expose]
def compatExM₁ : UpperTriZMod6 := ⟨2, 2, PUnit.unit, 3⟩

/-- The element $m_2 = \begin{pmatrix} 2 & \bar{0} \\ 0 & \bar{1} \end{pmatrix} \in
\mathrm{UpperTriZMod6}$. -/
@[expose]
def compatExM₂ : UpperTriZMod6 := ⟨2, 0, PUnit.unit, 1⟩

/-- The element $a = \begin{pmatrix} 1 & \bar{1} \\ 0 & \bar{3} \end{pmatrix} \in
\mathrm{UpperTriZMod6}$. -/
@[expose]
def compatExA : UpperTriZMod6 := ⟨1, 1, PUnit.unit, 3⟩

/-- The element $f = \begin{pmatrix} 1 & \bar{2} \\ 0 & \bar{3} \end{pmatrix} \in
\mathrm{UpperTriZMod6}$. -/
@[expose]
def compatExF : UpperTriZMod6 := ⟨1, 2, PUnit.unit, 3⟩

/-- The element $g = \begin{pmatrix} 2 & \bar{0} \\ 0 & \bar{3} \end{pmatrix} \in
\mathrm{UpperTriZMod6}$. -/
@[expose]
def compatExG : UpperTriZMod6 := ⟨2, 0, PUnit.unit, 3⟩

/-- In `UpperTriZMod6`, $m_1 \le_M m_2$ via $m_1 = m_2 a = f m_2$ and $m_1 = f m_1$. -/
theorem compatEx_mitschLE : mitschLE UpperTriZMod6 compatExM₁ compatExM₂ := by
  refine mitschLE_iff.mpr
    ⟨(endOpSelfRingEquiv UpperTriZMod6).symm compatExF, compatExA, ?_, ?_, ?_⟩
  · change compatExM₁ = compatExM₂ * compatExA
    ext <;> decide
  · rw [endOpSelfRingEquiv_symm_apply]
    ext <;> decide
  · rw [endOpSelfRingEquiv_symm_apply]
    ext <;> decide

/-- In `UpperTriZMod6`, $g m_1 \not\le_M g m_2$, showing that `mitschLE` is not compatible with
left scalar multiplication in general. -/
theorem compatEx_not_mitschLE_mul_left :
    ¬ mitschLE UpperTriZMod6 (compatExG * compatExM₁) (compatExG * compatExM₂) := by
  intro h
  obtain ⟨x, _, hxm₂, _, _⟩ := ringMitschLE_iff.mp (mitschLE_self_iff_ringMitschLE.mp h)
  have htr := congrArg Algebra.MoritaPairing.MatrixRing.tr hxm₂
  rw [Algebra.MoritaPairing.MatrixRing.mul_tr x (compatExG * compatExM₂)] at htr
  have hgm₁tr : (compatExG * compatExM₁).tr = (4 : ZMod 6) := by decide
  have hgm₂tr : (compatExG * compatExM₂).tr = (0 : ZMod 6) := by decide
  have hgm₂br : (compatExG * compatExM₂).br = (3 : ZMod 6) := by decide
  rw [hgm₁tr, hgm₂tr, hgm₂br, smul_zero, zero_add] at htr
  have hmul : (3 : ZMod 6) * x.tr = 4 := by
    change (4 : ZMod 6) = x.tr * 3 at htr
    rw [mul_comm] at htr
    exact htr.symm
  have hno : ∀ y : ZMod 6, (3 : ZMod 6) * y ≠ 4 := by decide
  exact hno x.tr hmul

section CompatibilityProperties

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

private lemma mitschLE_mul_unit_end {m₁ m₂ : M} {g : Module.End Rᵐᵒᵖ M}
    (hg : IsUnit g) (h : mitschLE R m₁ m₂) : mitschLE R (g m₁) (g m₂) := by
  obtain ⟨u, rfl⟩ := hg
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  have huinv : ∀ x : M, (u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val ((u : Module.End Rᵐᵒᵖ M) x) = x :=
    fun x ↦ DFunLike.congr_fun u.inv_mul x
  refine mitschLE_iff.mpr
    ⟨(u : Module.End Rᵐᵒᵖ M) * f * (u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val, a, ?_, ?_, ?_⟩
  · rw [hm₂a, map_smul]
  · change (u : Module.End Rᵐᵒᵖ M) m₁ =
      (u : Module.End Rᵐᵒᵖ M) (f ((u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val ((u : Module.End Rᵐᵒᵖ M) m₂)))
    rw [huinv, ← hm₂f]
  · change (u : Module.End Rᵐᵒᵖ M) m₁ =
      (u : Module.End Rᵐᵒᵖ M) (f ((u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val ((u : Module.End Rᵐᵒᵖ M) m₁)))
    rw [huinv, ← hm₁f]

/-- For every unit $g \in \mathrm{End}_R(M)$, $m_1 \le_M m_2$ if and only if
$g(m_1) \le_M g(m_2)$. -/
theorem mitschLE_iff_mul_unit_end {m₁ m₂ : M} {g : Module.End Rᵐᵒᵖ M} (hg : IsUnit g) :
    mitschLE R m₁ m₂ ↔ mitschLE R (g m₁) (g m₂) := by
  refine ⟨mitschLE_mul_unit_end hg, fun h ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hg
  have h' := mitschLE_mul_unit_end (u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).isUnit h
  have hu : ∀ x : M, (u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val ((u : Module.End Rᵐᵒᵖ M) x) = x :=
    fun x ↦ DFunLike.congr_fun u.inv_mul x
  rwa [hu m₁, hu m₂] at h'

/-- Universal form of endomorphism-unit invariance: $m_1 \le_M m_2$ if and only if
$g(m_1) \le_M g(m_2)$ for every unit $g \in \mathrm{End}_R(M)$. -/
theorem mitschLE_iff_forall_isUnit_end {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔ ∀ g : Module.End Rᵐᵒᵖ M, IsUnit g → mitschLE R (g m₁) (g m₂) :=
  ⟨fun h g hg ↦ (mitschLE_iff_mul_unit_end hg).mp h, fun h ↦ by simpa using h 1 isUnit_one⟩

private lemma mitschLE_smul_unit_ring {m₁ m₂ : M} {b : R} (hb : IsUnit b)
    (h : mitschLE R m₁ m₂) :
    mitschLE R (MulOpposite.op b • m₁) (MulOpposite.op b • m₂) := by
  obtain ⟨u, rfl⟩ := hb
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  refine mitschLE_iff.mpr ⟨f, (u⁻¹ : Rˣ).val * a * (u : Rˣ).val, ?_, ?_, ?_⟩
  · calc
      MulOpposite.op (u : R) • m₁ = MulOpposite.op (u : R) • (MulOpposite.op a • m₂) := by
        rw [hm₂a]
      _ = MulOpposite.op (a * (u : R)) • m₂ := by rw [← mul_smul, ← MulOpposite.op_mul]
      _ = MulOpposite.op ((u : R) * ((u⁻¹ : Rˣ).val * a * (u : Rˣ).val)) • m₂ := by
        simp [mul_assoc]
      _ = MulOpposite.op ((u⁻¹ : Rˣ).val * a * (u : Rˣ).val) • (MulOpposite.op (u : R) • m₂) :=
        by rw [MulOpposite.op_mul, mul_smul]
  · rw [map_smul, ← hm₂f]
  · rw [map_smul, ← hm₁f]

/-- For every unit $b \in R$, $m_1 \le_M m_2$ if and only if
$m_1 \cdot b \le_M m_2 \cdot b$. -/
theorem mitschLE_iff_smul_unit_ring {m₁ m₂ : M} {b : R} (hb : IsUnit b) :
    mitschLE R m₁ m₂ ↔ mitschLE R (MulOpposite.op b • m₁) (MulOpposite.op b • m₂) := by
  refine ⟨mitschLE_smul_unit_ring hb, fun h ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hb
  have h' := mitschLE_smul_unit_ring (u⁻¹ : Rˣ).isUnit h
  have hu₁ : MulOpposite.op ((u⁻¹ : Rˣ) : R) • (MulOpposite.op (u : R) • m₁) = m₁ := by
    rw [← mul_smul, ← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one, one_smul]
  have hu₂ : MulOpposite.op ((u⁻¹ : Rˣ) : R) • (MulOpposite.op (u : R) • m₂) = m₂ := by
    rw [← mul_smul, ← MulOpposite.op_mul, Units.mul_inv, MulOpposite.op_one, one_smul]
  rwa [hu₁, hu₂] at h'

/-- Universal form of ring-unit invariance: $m_1 \le_M m_2$ if and only if
$m_1 \cdot b \le_M m_2 \cdot b$ for every unit $b \in R$. -/
theorem mitschLE_iff_forall_isUnit_ring {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔
      ∀ b : R, IsUnit b → mitschLE R (MulOpposite.op b • m₁) (MulOpposite.op b • m₂) :=
  ⟨fun h b hb ↦ (mitschLE_iff_smul_unit_ring hb).mp h, fun h ↦ by simpa using h 1 isUnit_one⟩

/-- If $m_1 \le_M m_2$ and $b \in C(R)$, then $m_1 \cdot b \le_M m_2 \cdot b$. -/
theorem mitschLE_smul_of_mem_center {m₁ m₂ : M} {b : R} (hb : b ∈ Subring.center R)
    (h : mitschLE R m₁ m₂) :
    mitschLE R (MulOpposite.op b • m₁) (MulOpposite.op b • m₂) := by
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  have hcomm : a * b = b * a := Subring.mem_center_iff.mp hb a
  refine mitschLE_iff.mpr ⟨f, a, ?_, ?_, ?_⟩
  · calc
      MulOpposite.op b • m₁ = MulOpposite.op b • (MulOpposite.op a • m₂) := by rw [hm₂a]
      _ = MulOpposite.op (a * b) • m₂ := by rw [← mul_smul, ← MulOpposite.op_mul]
      _ = MulOpposite.op (b * a) • m₂ := by rw [hcomm]
      _ = MulOpposite.op a • (MulOpposite.op b • m₂) := by rw [MulOpposite.op_mul, mul_smul]
  · rw [map_smul, ← hm₂f]
  · rw [map_smul, ← hm₁f]

/-- If $m_1 \le_M m_2$ and $g \in C(\mathrm{End}_R(M))$, then $g(m_1) \le_M g(m_2)$. -/
theorem mitschLE_end_of_mem_center {m₁ m₂ : M} {g : Module.End Rᵐᵒᵖ M}
    (hg : g ∈ Subring.center (Module.End Rᵐᵒᵖ M)) (h : mitschLE R m₁ m₂) :
    mitschLE R (g m₁) (g m₂) := by
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  have hcomm : f * g = g * f := Subring.mem_center_iff.mp hg f
  refine mitschLE_iff.mpr ⟨f, a, ?_, ?_, ?_⟩
  · rw [hm₂a, map_smul]
  · change g m₁ = (f * g) m₂; rw [hcomm]; change g m₁ = g (f m₂); rw [← hm₂f]
  · change g m₁ = (f * g) m₁; rw [hcomm]; change g m₁ = g (f m₁); rw [← hm₁f]

/-- If $m_1 \le_M m_2$ and $R$ is a right duo ring, then $m_1 \cdot b \le_M m_2 \cdot b$ for
all $b \in R$. -/
theorem mitschLE_smul_of_isRightDuoRing (hR : IsRightDuoRing R) {m₁ m₂ : M} (b : R)
    (h : mitschLE R m₁ m₂) :
    mitschLE R (MulOpposite.op b • m₁) (MulOpposite.op b • m₂) := by
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  obtain ⟨c, hc⟩ := (isRightDuoRing_iff R).mp hR a b
  refine mitschLE_iff.mpr ⟨f, c, ?_, ?_, ?_⟩
  · calc
      MulOpposite.op b • m₁ = MulOpposite.op b • (MulOpposite.op a • m₂) := by rw [hm₂a]
      _ = MulOpposite.op (a * b) • m₂ := by rw [← mul_smul, ← MulOpposite.op_mul]
      _ = MulOpposite.op (b * c) • m₂ := by rw [hc]
      _ = MulOpposite.op c • (MulOpposite.op b • m₂) := by rw [MulOpposite.op_mul, mul_smul]
  · rw [map_smul, ← hm₂f]
  · rw [map_smul, ← hm₁f]

/-- If $m_1 \le_M m_2$ and $S = \mathrm{End}_R(M)$ is a left duo ring, then $g(m_1) \le_M g(m_2)$
for all $g \in S$. -/
theorem mitschLE_end_of_isLeftDuoRing (hS : IsLeftDuoRing (Module.End Rᵐᵒᵖ M)) {m₁ m₂ : M}
    (g : Module.End Rᵐᵒᵖ M) (h : mitschLE R m₁ m₂) : mitschLE R (g m₁) (g m₂) := by
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  obtain ⟨h', hh'⟩ := (isLeftDuoRing_iff (Module.End Rᵐᵒᵖ M)).mp hS f g
  refine mitschLE_iff.mpr ⟨h', a, ?_, ?_, ?_⟩
  · rw [hm₂a, map_smul]
  · change g m₁ = (h' * g) m₂; rw [← hh']; change g m₁ = g (f m₂); rw [← hm₂f]
  · change g m₁ = (h' * g) m₁; rw [← hh']; change g m₁ = g (f m₁); rw [← hm₁f]

end CompatibilityProperties

end CompatibilityCounterexampleAndRules

section AdditionCounterexampleAndZSmul

/-- The matrix $m_1 = \begin{pmatrix} 2 & 5 \\ 0 & 0 \end{pmatrix} \in M_2(\mathbb{Q})$. -/
@[expose]
def addExM₁ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 2 | 0, 1 => 5 | _, _ => 0

/-- The matrix $m_2 = \begin{pmatrix} 1 & 5 \\ 1 & 0 \end{pmatrix} \in M_2(\mathbb{Q})$. -/
@[expose]
def addExM₂ : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 0, 1 => 5 | 1, 0 => 1 | _, _ => 0

/-- The matrix $a = \begin{pmatrix} 0 & 0 \\ 2/5 & 1 \end{pmatrix} \in M_2(\mathbb{Q})$. -/
@[expose]
def addExA : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 1, 0 => 2 / 5 | 1, 1 => 1 | _, _ => 0

/-- The matrix $f = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix} \in M_2(\mathbb{Q})$. -/
@[expose]
def addExF : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | _, _ => 0

private lemma addEx_mul_right : addExM₂ * addExA = addExM₁ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, addExM₁, addExM₂, addExA]; norm_num

private lemma addEx_mul_left : addExF * addExM₂ = addExM₁ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, addExM₁, addExM₂, addExF]; norm_num

private lemma addEx_mul_self : addExF * addExM₁ = addExM₁ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, addExM₁, addExF]

/-- In $M_2(\mathbb{Q})$, $m_1 \le_M m_2$. -/
theorem addEx_mitschLE :
    mitschLE (Matrix (Fin 2) (Fin 2) ℚ) addExM₁ addExM₂ := by
  refine mitschLE_iff.mpr
    ⟨(endOpSelfRingEquiv (Matrix (Fin 2) (Fin 2) ℚ)).symm addExF, addExA,
      addEx_mul_right.symm, ?_, ?_⟩
  · rw [endOpSelfRingEquiv_symm_apply]; exact addEx_mul_left.symm
  · rw [endOpSelfRingEquiv_symm_apply]; exact addEx_mul_self.symm

/-- In $M_2(\mathbb{Q})$, $0 \le_M m_2$. -/
theorem addEx_zero_mitschLE :
    mitschLE (Matrix (Fin 2) (Fin 2) ℚ) 0 addExM₂ :=
  mitschLE_zero_left addExM₂

/-- In $M_2(\mathbb{Q})$, $m_1 \not\le_M m_2 + m_2$, showing that `mitschLE` is not compatible
with addition even when $m_1 \le_M m_2$ and $0 \le_M m_2$. -/
theorem addEx_not_mitschLE_add :
    ¬ mitschLE (Matrix (Fin 2) (Fin 2) ℚ) addExM₁ (addExM₂ + addExM₂) := by
  intro h
  obtain ⟨_, b, _, haddb, _, hm₁b⟩ :=
    ringMitschLE_iff_mul_right.mp (mitschLE_self_iff_ringMitschLE.mp h)
  have e00 : ((addExM₂ + addExM₂) * b) 0 0 = addExM₁ 0 0 := congrFun₂ haddb.symm 0 0
  have e10 : ((addExM₂ + addExM₂) * b) 1 0 = addExM₁ 1 0 := congrFun₂ haddb.symm 1 0
  have em00 : (addExM₁ * b) 0 0 = addExM₁ 0 0 := congrFun₂ hm₁b.symm 0 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, addExM₁, addExM₂,
    Matrix.of_apply] at e00 e10 em00
  linarith

section ZSmulProperties

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- An inequality $m_1 \le_M m_2$ holds in $M$ if and only if $n \cdot m_1 \le_M n \cdot m_2$
for all $n \in \mathbb{Z}$. -/
theorem mitschLE_iff_forall_zsmul_both {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔ ∀ n : ℤ, mitschLE R (n • m₁) (n • m₂) := by
  constructor
  · intro h n
    obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
    refine mitschLE_iff.mpr ⟨f, a, ?_, ?_, ?_⟩
    · rw [hm₂a, smul_comm n (MulOpposite.op a) m₂]
    · rw [map_zsmul]; exact congrArg (n • ·) hm₂f
    · rw [map_zsmul]; exact congrArg (n • ·) hm₁f
  · intro h
    simpa only [one_zsmul] using h 1

/-- If $n \cdot m_1 \le_M m_2$ for all $n \in \mathbb{Z}$, then $m_1 \le_M m_2$. -/
theorem mitschLE_of_forall_zsmul_left {m₁ m₂ : M}
    (h : ∀ n : ℤ, mitschLE R (n • m₁) m₂) : mitschLE R m₁ m₂ := by
  simpa only [one_zsmul] using h 1

/-- Counterexample to the left integer-multiple implication in `arXiv:2210.00456`: over
$R = M = \mathbb{Z}$, $1 \le_M 1$ holds yet $2 \cdot 1 \not\le_M 1$. -/
theorem zsmul_left_counterexample :
    mitschLE ℤ (1 : ℤ) (1 : ℤ) ∧ ¬ mitschLE ℤ ((2 : ℤ) • (1 : ℤ)) (1 : ℤ) := by
  refine ⟨mitschLE_iff.mpr ⟨1, 1, rfl, rfl, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨x, _, hx1, _, hx2⟩ := ringMitschLE_iff.mp (mitschLE_self_iff_ringMitschLE.mp h)
  change (2 : ℤ) = x * 1 at hx1
  change (2 : ℤ) = x * 2 at hx2
  omega

/-- Universal disproof of the left integer-multiple implication in `arXiv:2210.00456`:
$m_1 \le_M m_2$ does not in general imply $n \cdot m_1 \le_M m_2$ for all $n \in \mathbb{Z}$. -/
theorem not_mitschLE_imp_forall_zsmul_left :
    ¬ (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] (m₁ m₂ : M),
      mitschLE R m₁ m₂ → ∀ n : ℤ, mitschLE R (n • m₁) m₂) := by
  intro h
  exact zsmul_left_counterexample.2 (h ℤ ℤ 1 1 zsmul_left_counterexample.1 2)

/-- Exact characterization of left integer-multiple comparability: $n \cdot m_1 \le_M m_2$ holds
for all $n \in \mathbb{Z}$ if and only if $m_1 \le_M m_2$ and $(2 : \mathbb{Z}) \cdot m_1 = 0$.
-/
theorem forall_zsmul_left_mitschLE_iff {m₁ m₂ : M} :
    (∀ n : ℤ, mitschLE R (n • m₁) m₂) ↔ mitschLE R m₁ m₂ ∧ (2 : ℤ) • m₁ = 0 := by
  constructor
  · intro h
    have h₁ : mitschLE R m₁ m₂ := mitschLE_of_forall_zsmul_left h
    have h₂ : mitschLE R ((2 : ℤ) • m₁) m₂ := h 2
    refine ⟨h₁, ?_⟩
    obtain ⟨_, b, hm₂b, _, hm₁b⟩ := mitschLE_iff_mul_right.mp h₁
    obtain ⟨f, _, _, hm₂f, hm₂ff⟩ := mitschLE_iff.mp h₂
    have hfm₁ : f m₁ = (2 : ℤ) • m₁ := by
      calc
        f m₁ = f (MulOpposite.op b • m₂) := by rw [hm₂b]
        _ = MulOpposite.op b • f m₂ := map_smul f (MulOpposite.op b) m₂
        _ = MulOpposite.op b • ((2 : ℤ) • m₁) := by rw [← hm₂f]
        _ = (2 : ℤ) • (MulOpposite.op b • m₁) := smul_comm (MulOpposite.op b) (2 : ℤ) m₁
        _ = (2 : ℤ) • m₁ := by rw [← hm₁b]
    have h4 : (2 : ℤ) • m₁ = (4 : ℤ) • m₁ := by
      calc
        (2 : ℤ) • m₁ = f ((2 : ℤ) • m₁) := hm₂ff
        _ = (2 : ℤ) • f m₁ := map_zsmul f 2 m₁
        _ = (2 : ℤ) • ((2 : ℤ) • m₁) := by rw [hfm₁]
        _ = (4 : ℤ) • m₁ := by rw [← mul_smul]; norm_num
    have hsub : (4 : ℤ) • m₁ - (2 : ℤ) • m₁ = 0 := by rw [← h4, sub_self]
    rw [← sub_smul] at hsub
    simpa using hsub
  · rintro ⟨h₁, h20⟩ n
    have hn : n • m₁ = (n % 2) • m₁ := by
      calc
        n • m₁ = (2 * (n / 2) + n % 2) • m₁ := by rw [Int.mul_ediv_add_emod n 2]
        _ = (2 * (n / 2)) • m₁ + (n % 2) • m₁ := add_zsmul _ _ _
        _ = (n / 2) • ((2 : ℤ) • m₁) + (n % 2) • m₁ := by
          rw [mul_comm (2 : ℤ) (n / 2), mul_smul]
        _ = (n % 2) • m₁ := by rw [h20, smul_zero, zero_add]
    rw [hn]
    rcases Int.emod_two_eq_zero_or_one n with hmod | hmod
    · rw [hmod, zero_zsmul]
      exact mitschLE_zero_left m₂
    · rw [hmod, one_zsmul]
      exact h₁

end ZSmulProperties

end AdditionCounterexampleAndZSmul

section IdempotentInequalities

section PositivePartOne

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- If $m R$ is a fully invariant submodule of $M$ and $f \in \mathrm{End}_R(M)$ is idempotent,
then $f(m) \le_M m$. -/
theorem mitschLE_end_of_isIdempotentElem_of_isFullyInvariant {m : M}
    (hmR : (Submodule.span Rᵐᵒᵖ ({m} : Set M)).IsFullyInvariant)
    {f : Module.End Rᵐᵒᵖ M} (hf : IsIdempotentElem f) : mitschLE R (f m) m := by
  have hmem : f m ∈ Submodule.span Rᵐᵒᵖ ({m} : Set M) :=
    hmR f (Submodule.subset_span rfl)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  refine mitschLE_iff.mpr ⟨f, a.unop, ha.symm, rfl, ?_⟩
  change f m = (f * f) m
  rw [hf.eq]

/-- If $M$ is a duo right $R$-module, then $f(m) \le_M m$ for all $m \in M$ and every idempotent
$f \in \mathrm{End}_R(M)$. -/
theorem Module.IsDuo.mitschLE_end_of_isIdempotentElem (hM : Module.IsDuo Rᵐᵒᵖ M)
    (m : M) {f : Module.End Rᵐᵒᵖ M} (hf : IsIdempotentElem f) : mitschLE R (f m) m :=
  mitschLE_end_of_isIdempotentElem_of_isFullyInvariant
    ((Module.isDuo_iff.mp hM) (Submodule.span Rᵐᵒᵖ ({m} : Set M))) hf

end PositivePartOne

/-- The subring $U_2(\mathbb{Z}_2)$ of $2 \times 2$ upper-triangular matrices over
$\mathbb{Z}_2$. -/
@[expose]
def subringU2ZMod2 : Subring (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {A | A 1 0 = 0}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Matrix.add_apply, ha, hb, add_zero]
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [Matrix.neg_apply, ha, neg_zero]
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]

/-- Membership characterization for `subringU2ZMod2`. -/
@[simp]
theorem mem_subringU2ZMod2_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    A ∈ subringU2ZMod2 ↔ A 1 0 = 0 := Iff.rfl

/-- The matrix unit $E_{00} \in U_2(\mathbb{Z}_2)$. -/
@[expose]
def u2ExM : subringU2ZMod2 :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0), by simp⟩

/-- The idempotent matrix $E_{00} + E_{01} \in U_2(\mathbb{Z}_2)$. -/
@[expose]
def u2ExE : subringU2ZMod2 :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ if i = 0 then 1 else 0), by simp⟩

private lemma u2ExE_isIdempotentElem : IsIdempotentElem u2ExE := by
  ext i j
  change ((u2ExE : Matrix (Fin 2) (Fin 2) (ZMod 2)) *
    (u2ExE : Matrix (Fin 2) (Fin 2) (ZMod 2))) i j =
    (u2ExE : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [u2ExE]

private lemma u2Ex_not_mitschLE :
    ¬ mitschLE subringU2ZMod2 (MulOpposite.op u2ExE • u2ExM) u2ExM := by
  intro h
  obtain ⟨x, _, hxm, _, _⟩ := ringMitschLE_iff.mp (mitschLE_self_iff_ringMitschLE.mp h)
  have h01 := congrArg (fun M : subringU2ZMod2 ↦ M.1 0 1) hxm
  have hxm01 : (x * u2ExM : subringU2ZMod2).1 0 1 = 0 := by
    rw [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [u2ExM]
  have hme01 : (MulOpposite.op u2ExE • u2ExM : subringU2ZMod2).1 0 1 = 1 := by
    change (u2ExM * u2ExE : subringU2ZMod2).1 0 1 = 1
    rw [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [u2ExM, u2ExE]
  rw [h01, hxm01] at hme01
  exact zero_ne_one hme01

/-- Counterexample to the cyclic-epimorphism idempotent inequality in `arXiv:2210.00456`: for
$R = M = U_2(\mathbb{Z}_2)$ and $m = E_{00}$, the submodule $m R$ is a homomorphic image of $M$
and $e = E_{00} + E_{01}$ is idempotent, yet $m e \not\le_M m$. -/
theorem epi_duo_part2_counterexample :
    (∃ g : subringU2ZMod2 →ₗ[subringU2ZMod2ᵐᵒᵖ]
        Submodule.span subringU2ZMod2ᵐᵒᵖ ({u2ExM} : Set subringU2ZMod2),
        Function.Surjective g) ∧
      IsIdempotentElem u2ExE ∧
      ¬ mitschLE subringU2ZMod2 (MulOpposite.op u2ExE • u2ExM) u2ExM :=
  ⟨isOneEpiRetractable_self subringU2ZMod2 u2ExM, u2ExE_isIdempotentElem, u2Ex_not_mitschLE⟩

/-- Universal disproof of the cyclic-epimorphism idempotent inequality in `arXiv:2210.00456`:
surjectivity of an $R$-linear map $M \to m R$ and idempotence $e^2 = e \in R$ do not in
general imply $m \cdot e \le_M m$. -/
theorem not_surjective_cyclic_imp_smul_idempotent_mitschLE :
    ¬ (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] (m : M) (e : R),
      (∃ g : M →ₗ[Rᵐᵒᵖ] Submodule.span Rᵐᵒᵖ ({m} : Set M), Function.Surjective g) →
      IsIdempotentElem e →
      mitschLE R (MulOpposite.op e • m) m) := by
  intro h
  obtain ⟨hg, he, hnot⟩ := epi_duo_part2_counterexample
  exact hnot (h subringU2ZMod2 subringU2ZMod2 u2ExM u2ExE hg he)

/-- Counterexample to the $1$-epi-retractable idempotent corollary in `arXiv:2210.00456`: the
regular module $U_2(\mathbb{Z}_2)$ is $1$-epi-retractable and $e = E_{00} + E_{01}$ is
idempotent, yet $m e \not\le_M m$ for $m = E_{00}$. -/
theorem epi_duo_cor_part2_counterexample :
    IsOneEpiRetractable subringU2ZMod2 subringU2ZMod2 ∧
      IsIdempotentElem u2ExE ∧
      ¬ mitschLE subringU2ZMod2 (MulOpposite.op u2ExE • u2ExM) u2ExM :=
  ⟨isOneEpiRetractable_self subringU2ZMod2, u2ExE_isIdempotentElem, u2Ex_not_mitschLE⟩

/-- Universal disproof of the $1$-epi-retractable idempotent corollary in `arXiv:2210.00456`:
$1$-epi-retractability of $M$ and idempotence $e^2 = e \in R$ do not in general imply
$m \cdot e \le_M m$. -/
theorem not_isOneEpiRetractable_imp_smul_idempotent_mitschLE :
    ¬ (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M],
      IsOneEpiRetractable R M →
      ∀ (m : M) (e : R), IsIdempotentElem e → mitschLE R (MulOpposite.op e • m) m) := by
  intro h
  obtain ⟨hret, he, hnot⟩ := epi_duo_cor_part2_counterexample
  exact hnot (h subringU2ZMod2 subringU2ZMod2 hret u2ExM u2ExE he)

/-- Sharp characterization for right-idempotent inequalities: for any idempotent $e \in R$ and
$m \in M$, $m \cdot e \le_M m$ holds if and only if $m \cdot e \in S m$ where
$S = \mathrm{End}_R(M)$. -/
theorem isIdempotentElem_mitschLE_smul_iff {R M : Type*} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] {e : R} (he : IsIdempotentElem e) (m : M) :
    mitschLE R (MulOpposite.op e • m) m ↔
      MulOpposite.op e • m ∈ Submodule.span (Module.End Rᵐᵒᵖ M) ({m} : Set M) := by
  constructor
  · intro h
    exact span_end_le_of_mitschLE h (Submodule.subset_span rfl)
  · intro hmem
    obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hmem
    change f m = MulOpposite.op e • m at hf
    refine mitschLE_iff.mpr ⟨f, e, rfl, hf.symm, ?_⟩
    calc
      MulOpposite.op e • m = f m := hf.symm
      _ = MulOpposite.op (e * e) • m := by rw [he.eq, hf]
      _ = MulOpposite.op e • (MulOpposite.op e • m) := by rw [MulOpposite.op_mul, mul_smul]
      _ = MulOpposite.op e • f m := by rw [hf]
      _ = f (MulOpposite.op e • m) := (map_smul f (MulOpposite.op e) m).symm

/-- Sharp sufficient condition for right-idempotent inequalities: if $e \in C(R)$ is a central
idempotent, then $m \cdot e \le_M m$ for every $m \in M$. -/
theorem mitschLE_smul_of_isIdempotentElem_of_mem_center {R M : Type*} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] {e : R} (he : IsIdempotentElem e) (hcent : e ∈ Subring.center R) (m : M) :
    mitschLE R (MulOpposite.op e • m) m := by
  let f : Module.End Rᵐᵒᵖ M :=
    { toFun := fun x ↦ MulOpposite.op e • x
      map_add' := fun x y ↦ smul_add _ _ _
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        have hcomm : r.unop * e = e * r.unop := Subring.mem_center_iff.mp hcent r.unop
        calc
          MulOpposite.op e • (r • x) = (MulOpposite.op e * r) • x := (mul_smul _ _ _).symm
          _ = (MulOpposite.op e * MulOpposite.op r.unop) • x := by rw [MulOpposite.op_unop]
          _ = MulOpposite.op (r.unop * e) • x := by rw [← MulOpposite.op_mul]
          _ = MulOpposite.op (e * r.unop) • x := by rw [hcomm]
          _ = (MulOpposite.op r.unop * MulOpposite.op e) • x := by rw [MulOpposite.op_mul]
          _ = r • (MulOpposite.op e • x) := by rw [MulOpposite.op_unop, mul_smul] }
  refine (isIdempotentElem_mitschLE_smul_iff he m).mpr ?_
  rw [Submodule.mem_span_singleton]
  exact ⟨f, rfl⟩

/-- Over a commutative ring $R$, $m \cdot e \le_M m$ for every $m \in M$ and every idempotent
$e \in R$. -/
theorem mitschLE_smul_of_isIdempotentElem_of_commRing {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] {e : R} (he : IsIdempotentElem e) (m : M) :
    mitschLE R (MulOpposite.op e • m) m :=
  mitschLE_smul_of_isIdempotentElem_of_mem_center he
    (Subring.mem_center_iff.mpr fun r ↦ mul_comm r e) m

end IdempotentInequalities

end Papers.arxiv_2210_00456

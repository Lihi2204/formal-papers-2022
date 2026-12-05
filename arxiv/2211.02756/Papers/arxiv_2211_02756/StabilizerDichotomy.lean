module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.StabilizerDiagonality
public import Papers.arxiv_2211_02756.StabilizerEncoding
public import Papers.arxiv_2211_02756.TensorHomomorphisms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Stabilizer Vector-Enumerator Diagonal Dichotomy (Theorem 4.2)

Formalizes Theorem 4.2 (`\label{theorem:vector-diagonal}`) of Section 4 of ChunJun Cao and Brad
Lackey, *Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms (strictly
generalizing the statement by dropping the unused `d ≥ 2` distance assumption):

* `Papers.«arxiv-2211.02756».vectorEnum_stabilizerProjFin2_dichotomy`

## Source correspondence

* `enumerators_journal.tex`, Section 4 (`\label{section:vector}`),
  lines 424–437.

## Formalization notes

* Theorem 4.2 (lines 429–430) omits the `-1` sign on `e_{I,P} + e_{P,I}` when `-P ⊗_j I ∈ S`.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode

/-! ### Private algebraic, unitary, and reindexing helpers -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma zmod2_symp_orth_cases {u₀ v₀ u v : ZMod 2} (hne : u₀ ≠ 0 ∨ v₀ ≠ 0)
    (horth : u * v₀ + v * u₀ = 0) : (u = 0 ∧ v = 0) ∨ (u = u₀ ∧ v = v₀) := by
  rcases zmod2_cases u₀ with rfl | rfl <;> rcases zmod2_cases v₀ with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp_all [show (1 : ZMod 2) + 1 = 0 by decide]

private lemma complex_I_pow_mod4 (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by simp [show (4 : ℕ) = 2 * 2 from rfl]
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, h4, one_pow, mul_one]

private lemma complex_I_pow_val_add (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val := by
  rw [← pow_add, ZMod.val_add, complex_I_pow_mod4]

private lemma complex_I_pow_nat_eq_zmod4 (k : ℕ) :
    Complex.I ^ k = Complex.I ^ (k : ZMod 4).val := by
  rw [ZMod.val_natCast, complex_I_pow_mod4]

private lemma pm_smul_pauliHermOp_eq_phase {σ : Type*} [Fintype σ] (s : Bool) (a b : σ → ZMod 2) :
    (if s then (1 : ℂ) else -1) • Matrix.pauliHermOp a b =
      (Complex.I ^ (((if s then (0 : ZMod 4) else 2) +
        ((∑ i : σ, (a i * b i).val : ℕ) : ZMod 4)).val)) • Matrix.pauliOp a b := by
  rw [Matrix.pauliHermOp_eq_smul_pauliOp, smul_smul, complex_I_pow_nat_eq_zmod4,
    ← complex_I_pow_val_add]
  cases s <;> simp [show (2 : ZMod 4).val = 2 from rfl]

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := Equiv.sum_comp e fun x ↦ M x x

private lemma submatrix_one_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix f f = 1 := by ext; simp [Matrix.one_apply]

private lemma unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : U.1 * U.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_exists_ne_zero {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (U : Matrix.unitaryGroup α ℂ) : ∃ y x, U.1 y x ≠ 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty α›
  have h1 := congr_fun₂ (unitary_mul_conjTranspose U) y₀ y₀
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1; by_contra! hall
  rw [Finset.sum_eq_zero fun x _ ↦ by rw [hall y₀ x, zero_mul]] at h1; exact zero_ne_one h1

private def pmPauliUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] (s : Bool)
    (a b : σ → ZMod 2) : Matrix.unitaryGroup (σ → ZMod 2) ℂ :=
  ⟨(if s then (1 : ℂ) else -1) • Matrix.pauliHermOp a b,
    Matrix.mem_unitaryGroup_iff.mpr <| by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        (isHermitian_pauliHermOp _ _).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.pauliHermOp_mul_self]
      cases s <;> simp⟩

private def arrowEquiv {α β γ : Type*} (e : α ≃ β) : (α → γ) ≃ (β → γ) :=
  Equiv.arrowCongr e (Equiv.refl γ)

@[simp] private lemma arrowEquiv_apply {α β γ : Type*} (e : α ≃ β) (f : α → γ) :
    arrowEquiv e f = f ∘ e.symm := rfl

@[simp] private lemma arrowEquiv_symm_apply {α β γ : Type*} (e : α ≃ β) (g : β → γ) :
    (arrowEquiv e).symm g = g ∘ e := rfl

private def mapU {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) :
    Matrix.unitaryGroup (α → ZMod 2) ℂ ≃* Matrix.unitaryGroup (β → ZMod 2) ℂ where
  toFun U := ⟨U.1.submatrix (arrowEquiv e).symm (arrowEquiv e).symm,
    Matrix.mem_unitaryGroup_iff.mpr <| by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, unitary_mul_conjTranspose U, submatrix_one_equiv]⟩
  invFun V := ⟨V.1.submatrix (arrowEquiv e) (arrowEquiv e),
    Matrix.mem_unitaryGroup_iff.mpr <| by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, unitary_mul_conjTranspose V, submatrix_one_equiv]⟩
  left_inv U := Subtype.ext <| Matrix.ext fun y x ↦
    congr_arg₂ U.1 ((arrowEquiv e).symm_apply_apply y) ((arrowEquiv e).symm_apply_apply x)
  right_inv V := Subtype.ext <| Matrix.ext fun y x ↦
    congr_arg₂ V.1 ((arrowEquiv e).apply_symm_apply y) ((arrowEquiv e).apply_symm_apply x)
  map_mul' U V := Subtype.ext <| (Matrix.submatrix_mul_equiv U.1 V.1 _ _ _).symm

private lemma mapU_apply {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (U : Matrix.unitaryGroup (α → ZMod 2) ℂ) (y x : β → ZMod 2) :
    (mapU e U).1 y x = U.1 (y ∘ e) (x ∘ e) := rfl

private lemma mapU_mem_pauliGroup {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) {U : Matrix.unitaryGroup (α → ZMod 2) ℂ}
    (hU : U ∈ Matrix.pauliGroup α) : mapU e U ∈ Matrix.pauliGroup β := by
  obtain ⟨r, a, b, hmat⟩ := Matrix.mem_pauliGroup_iff.mp hU
  refine Matrix.mem_pauliGroup_iff.mpr ⟨r, a ∘ e.symm, b ∘ e.symm, Matrix.ext fun y x ↦ ?_⟩
  have hyx := congr_fun₂ hmat (y ∘ e) (x ∘ e)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.pauliOp_def, Matrix.piKronecker_apply,
    Function.comp_apply] at hyx ⊢
  rw [mapU_apply, hyx]; congr 1
  exact Fintype.prod_equiv e (fun s ↦ Matrix.weylHeisenberg (a s) (b s) (y (e s)) (x (e s)))
    (fun s' ↦ Matrix.weylHeisenberg (a (e.symm s')) (b (e.symm s')) (y s') (x s'))
    (fun s ↦ by simp)

private lemma mapU_negOneUnitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) : mapU e (negOneUnitary α) = negOneUnitary β :=
  Subtype.ext <| Matrix.ext fun y x ↦ by
    have h : (y ∘ e = x ∘ e) ↔ y = x :=
      ⟨fun h ↦ funext fun b ↦ by simpa using congrFun h (e.symm b), fun h ↦ h ▸ rfl⟩
    simp [mapU_apply, Matrix.one_apply, h]

private lemma isStabilizerSubgroup_mapU {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) {T : Subgroup (Matrix.unitaryGroup (α → ZMod 2) ℂ)}
    (hT : IsStabilizerSubgroup T) : IsStabilizerSubgroup (T.map (mapU e).toMonoidHom) := by
  refine ⟨fun _ ⟨_, hU, h⟩ ↦ h ▸ mapU_mem_pauliGroup e (hT.1 hU), ?_, ?_⟩
  · rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩; rw [← map_mul, ← map_mul, hT.2.1 U₁ hU₁ U₂ hU₂]
  · rintro ⟨U, hU, heq⟩
    exact hT.2.2 ((mapU e).injective (heq.trans (mapU_negOneUnitary e).symm) ▸ hU)

private lemma stabilizerProjFin2_mapU {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) {T : Subgroup (Matrix.unitaryGroup (α → ZMod 2) ℂ)}
    (hT : IsStabilizerSubgroup T) :
    stabilizerProjFin2 (T.map (mapU e).toMonoidHom) =
      (stabilizerProjFin2 T).submatrix (arrowEquiv e).symm (arrowEquiv e).symm := by
  have hT' := isStabilizerSubgroup_mapU e hT
  have hcard : Nat.card (T.map (mapU e).toMonoidHom) = Nat.card T := (Nat.card_congr <|
    Equiv.ofBijective (fun u : T ↦ (⟨mapU e u.1, u.1, u.2, rfl⟩ : T.map (mapU e).toMonoidHom))
      ⟨fun _ _ h ↦ Subtype.ext ((mapU e).injective (congrArg Subtype.val h)),
       fun ⟨_, u, hu, h⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext h⟩⟩).symm
  ext y x; simp only [stabilizerProjFin2_apply, Matrix.submatrix_apply,
    stabilizerProjector_eq_sum (stabilizer_set_finite hT'),
    stabilizerProjector_eq_sum (stabilizer_set_finite hT), Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, card_stabilizer_toFinset hT', card_stabilizer_toFinset hT, hcard]
  congr 1; refine Finset.sum_bij (fun V _ ↦ (mapU e).symm V) (fun V hV ↦ ?_)
    (fun _ _ _ _ h ↦ (mapU e).symm.injective h) (fun U hU ↦ ?_) (fun V _ ↦ ?_)
  · obtain ⟨U, hU, rfl⟩ := (stabilizer_set_finite hT').mem_toFinset.mp hV
    exact (stabilizer_set_finite hT).mem_toFinset.mpr
      (by simpa using show (mapU e).symm (mapU e U) ∈ T from by simpa using hU)
  · exact ⟨mapU e U, (stabilizer_set_finite hT').mem_toFinset.mpr
      ⟨U, (stabilizer_set_finite hT).mem_toFinset.mp hU, rfl⟩,
      (mapU e).symm_apply_apply U⟩
  · exact congr_arg₂ V.1 (funext fun s ↦ by simp [sitePiEquiv_apply])
      (funext fun s ↦ by simp [sitePiEquiv_apply])

private lemma vectorEnum_submatrix_aux {α β α₀ ι : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype ι] [DecidableEq ι] (e : α ≃ β) (op : ι → Matrix α₀ α₀ ℂ)
    (idIdx : ι) (j : α)
    (Φ : Matrix (α → α₀) (α → α₀) ℂ → Matrix (α → α₀) (α → α₀) ℂ → ℂ)
    (Ψ : Matrix (β → α₀) (β → α₀) ℂ → Matrix (β → α₀) (β → α₀) ℂ → ℂ)
    (hΦ : ∀ X Y, Ψ (X.submatrix (arrowEquiv e).symm (arrowEquiv e).symm)
      (Y.submatrix (arrowEquiv e).symm (arrowEquiv e).symm) = Φ X Y) (p p' : ι) :
    (∑ f : {s : β // s ≠ e j} → ι,
      Polynomial.C (Ψ (multiOp op (legInsert (e j) p f))ᴴ (multiOp op (legInsert (e j) p' f))) *
        Polynomial.X ^ opWeight idIdx f) =
    (∑ g : {s : α // s ≠ j} → ι,
      Polynomial.C (Φ (multiOp op (legInsert j p g))ᴴ (multiOp op (legInsert j p' g))) *
        Polynomial.X ^ opWeight idIdx g) := by
  let eOff : {s : α // s ≠ j} ≃ {s : β // s ≠ e j} :=
    ⟨fun s ↦ ⟨e s.1, fun h ↦ s.2 (e.injective h)⟩,
     fun t ↦ ⟨e.symm t.1, fun h ↦ t.2 (e.symm_apply_eq.mp h)⟩,
     fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩
  refine (Fintype.sum_equiv (arrowEquiv eOff) _ _ fun g ↦ ?_).symm
  have h1 (q : ι) : legInsert (e j) q (g ∘ eOff.symm) ∘ e = legInsert j q g := by
    ext a; by_cases ha : a = j
    · subst ha; simp [legInsert_self]
    · simp [ha, legInsert_of_ne, eOff]
  have hm (v : β → ι) :
      (multiOp op (v ∘ e)).submatrix (arrowEquiv e).symm (arrowEquiv e).symm = multiOp op v := by
    ext y x; simp only [Matrix.submatrix_apply, arrowEquiv_symm_apply, multiOp_apply,
      Function.comp_apply]
    exact Fintype.prod_equiv e (fun s ↦ op (v (e s)) (y (e s)) (x (e s)))
      (fun s' ↦ op (v s') (y s') (x s')) (fun _ ↦ rfl)
  rw [arrowEquiv_apply, opWeight_comp_equiv idIdx eOff.symm g]; congr 2
  rw [← hm (legInsert (e j) p (g ∘ eOff.symm)), ← hm (legInsert (e j) p' (g ∘ eOff.symm)),
    h1 p, h1 p', Matrix.conjTranspose_submatrix, hΦ]

private lemma vectorEnumA_submatrix_arrowEquiv {α β α₀ ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α₀] [Fintype ι] [DecidableEq ι] (e : α ≃ β)
    (op : ι → Matrix α₀ α₀ ℂ) (idIdx : ι) (j : α) (M₁ M₂ : Matrix (α → α₀) (α → α₀) ℂ) :
    vectorEnumA op idIdx (e j) (M₁.submatrix (arrowEquiv e).symm (arrowEquiv e).symm)
      (M₂.submatrix (arrowEquiv e).symm (arrowEquiv e).symm) = vectorEnumA op idIdx j M₁ M₂ :=
  Matrix.ext fun p p' ↦ by
    rw [vectorEnumA_apply, vectorEnumA_apply]
    exact vectorEnum_submatrix_aux e op idIdx j (fun A B ↦ (A * M₁).trace * (B * M₂).trace)
      (fun A B ↦ (A * M₁.submatrix (arrowEquiv e).symm (arrowEquiv e).symm).trace *
        (B * M₂.submatrix (arrowEquiv e).symm (arrowEquiv e).symm).trace)
      (fun A B ↦ by simp [Matrix.submatrix_mul_equiv, trace_submatrix_equiv]) p p'

private lemma vectorEnumB_submatrix_arrowEquiv {α β α₀ ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype α₀] [Fintype ι] [DecidableEq ι] (e : α ≃ β)
    (op : ι → Matrix α₀ α₀ ℂ) (idIdx : ι) (j : α) (M₁ M₂ : Matrix (α → α₀) (α → α₀) ℂ) :
    vectorEnumB op idIdx (e j) (M₁.submatrix (arrowEquiv e).symm (arrowEquiv e).symm)
      (M₂.submatrix (arrowEquiv e).symm (arrowEquiv e).symm) = vectorEnumB op idIdx j M₁ M₂ :=
  Matrix.ext fun p p' ↦ by
    rw [vectorEnumB_apply, vectorEnumB_apply]
    exact vectorEnum_submatrix_aux e op idIdx j (fun A B ↦ (A * M₁ * B * M₂).trace)
      (fun A B ↦ (A * M₁.submatrix (arrowEquiv e).symm (arrowEquiv e).symm * B *
        M₂.submatrix (arrowEquiv e).symm (arrowEquiv e).symm).trace)
      (fun A B ↦ by simp [Matrix.submatrix_mul_equiv, trace_submatrix_equiv]) p p'

/-! ### Theorem 4.2: vector-enumerator diagonal dichotomy -/

section Theorem46

private def pmSingleUnitary (s : Bool) (u v : ZMod 2) : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨(if s then (1 : ℂ) else -1) • Matrix.pauliHermSingle u v,
    Matrix.mem_unitaryGroup_iff.mpr <| by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        (isHermitian_pauliHermSingle _ _).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.pauliHermSingle_mul_self]
      cases s <;> simp⟩

private lemma pmSingleUnitary_sq (s : Bool) (u v : ZMod 2) :
    pmSingleUnitary s u v * pmSingleUnitary s u v = 1 :=
  Subtype.ext <| by
    simp only [Submonoid.coe_mul, pmSingleUnitary, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.pauliHermSingle_mul_self]
    cases s <;> simp

private lemma optionKronUnitary_inj_left {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U₁ U₂ : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (V : Matrix.unitaryGroup (ZMod 2) ℂ)
    (h : optionKronUnitary U₁ V = optionKronUnitary U₂ V) : U₁ = U₂ := by
  obtain ⟨r, c, hrc⟩ := unitary_exists_ne_zero V
  refine Subtype.ext (Matrix.ext fun y x ↦ mul_right_cancel₀ hrc ?_)
  simpa [optionKronUnitary_apply, Function.comp_def] using
    congr_fun₂ (congrArg Subtype.val h) (fun o ↦ Option.elim o r y) (fun o ↦ Option.elim o c x)

private lemma qubitPauliMat_mul_comm_or_anticomm (p q : Fin 2 × Fin 2) (hp : p ≠ (0, 0)) :
    (q = (0, 0) ∨ q = p) ∧ qubitPauliMat p * qubitPauliMat q = qubitPauliMat q * qubitPauliMat p ∨
    (q ≠ (0, 0) ∧ q ≠ p) ∧
      qubitPauliMat p * qubitPauliMat q = -(qubitPauliMat q * qubitPauliMat p) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hp
    | (left; refine ⟨by decide, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])
    | (right; refine ⟨by decide, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma qubitPauliMat_mul_self (p : Fin 2 × Fin 2) :
    qubitPauliMat p * qubitPauliMat p = 1 := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma qubitPauliMat_trace_mul (q r : Fin 2 × Fin 2) :
    (qubitPauliMat q * qubitPauliMat r).trace = if q = r then 2 else 0 := by
  rcases q with ⟨a, b⟩; rcases r with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ne_unit_false (s : {s : Unit // s ≠ ()}) : False := s.2 (Subsingleton.elim s.1 ())

private def emptyUnitFun : {s : Unit // s ≠ ()} → Fin 2 × Fin 2 :=
  fun s ↦ False.elim (ne_unit_false s)

private lemma eq_emptyUnitFun (f : {s : Unit // s ≠ ()} → Fin 2 × Fin 2) : f = emptyUnitFun :=
  funext fun s ↦ False.elim (ne_unit_false s)

private lemma opWeight_emptyUnitFun :
    opWeight ((0 : Fin 2), (0 : Fin 2)) emptyUnitFun = 0 :=
  opWeight_eq_zero_iff.mpr (funext fun s ↦ False.elim (ne_unit_false s))

private lemma unit_pauli_vectorEnumA (p : Fin 2 × Fin 2) (hp : p ≠ (0, 0)) (sgn : Bool) :
    let eps : ℂ := if sgn then 1 else -1
    let M : Matrix (Unit → Fin 2) (Unit → Fin 2) ℂ :=
      Matrix.of fun y x ↦ (2 : ℂ)⁻¹ *
        (qubitPauliMat (0, 0) (y ()) (x ()) + eps * qubitPauliMat p (y ()) (x ()))
    vectorEnumA qubitPauliMat (0, 0) () M M =
      Matrix.single (0, 0) (0, 0) 1 + Matrix.single p p 1 +
        eps • (Matrix.single (0, 0) p 1 + Matrix.single p (0, 0) 1) := by
  intro eps M
  let M' : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • (qubitPauliMat (0, 0) + eps • qubitPauliMat p)
  have hsing (a b q q' : Fin 2 × Fin 2) (v : Polynomial ℂ) :
      Matrix.single a b v q q' = if q = a ∧ q' = b then v else 0 := by
    simp [Matrix.single_apply, eq_comm]
  have htr (q : Fin 2 × Fin 2) :
      ((multiOp qubitPauliMat (legInsert () q emptyUnitFun))ᴴ * M).trace =
        if q = (0, 0) then 1 else if q = p then eps else 0 := by
    let eU : (Unit → Fin 2) ≃ Fin 2 :=
      ⟨fun f ↦ f (), fun a _ ↦ a, fun _ ↦ funext fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hm : ((multiOp qubitPauliMat (legInsert () q emptyUnitFun))ᴴ * M) =
        ((qubitPauliMat q * M').submatrix eU eU) := by
      ext y x
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, eU,
        Equiv.coe_fn_mk, multiOp_apply, Fintype.prod_unique, legInsert_self,
        M, Matrix.of_apply, M', Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have hH (z : Fin 2) :
          star (qubitPauliMat q z (y ())) = qubitPauliMat q (y ()) z :=
        congr_fun₂ (qubitPauliMat_isHermitian q).eq (y ()) z
      simp_rw [hH]
      exact Equiv.sum_comp eU (fun k : Fin 2 ↦
        qubitPauliMat q (y ()) k *
          (2⁻¹ * (qubitPauliMat (0, 0) k (x ()) + eps * qubitPauliMat p k (x ()))))
    rw [hm, trace_submatrix_equiv]
    simp only [M', Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
      qubitPauliMat_trace_mul, smul_eq_mul]
    by_cases hq0 : q = (0, 0)
    · subst hq0; simp [hp.symm]
    · by_cases hqp : q = p
      · subst hqp; simp [hp]; ring
      · simp [hq0, hqp]
  have htr' (r : Fin 2 × Fin 2) :
      (multiOp qubitPauliMat (legInsert () r emptyUnitFun) * M).trace =
        if r = (0, 0) then 1 else if r = p then eps else 0 := by
    have hH : (multiOp qubitPauliMat (legInsert () r emptyUnitFun))ᴴ =
        multiOp qubitPauliMat (legInsert () r emptyUnitFun) := by
      rw [multiOp_conjTranspose, multiOp_def]; congr 2; funext s
      exact (qubitPauliMat_isHermitian _).eq
    simpa [hH] using htr r
  refine Matrix.ext fun q q' ↦ ?_
  rw [vectorEnumA_apply, Finset.sum_eq_single emptyUnitFun
    (fun f _ hf ↦ absurd (eq_emptyUnitFun f) hf) (fun hm ↦ absurd (Finset.mem_univ _) hm),
    opWeight_emptyUnitFun, pow_zero, mul_one, htr q, htr' q']
  have heps2 : eps * eps = 1 := by dsimp [eps]; cases sgn <;> norm_num
  by_cases hq0 : q = (0, 0) <;> by_cases hqp : q = p <;>
    by_cases hq0' : q' = (0, 0) <;> by_cases hqp' : q' = p <;>
    simp [hq0, hqp, hq0', hqp', hp, hp.symm, heps2, hsing, Polynomial.smul_eq_C_mul]

private lemma unit_pauli_vectorEnumB (p : Fin 2 × Fin 2) (hp : p ≠ (0, 0)) (sgn : Bool) :
    let eps : ℂ := if sgn then 1 else -1
    let M : Matrix (Unit → Fin 2) (Unit → Fin 2) ℂ :=
      Matrix.of fun y x ↦ (2 : ℂ)⁻¹ *
        (qubitPauliMat (0, 0) (y ()) (x ()) + eps * qubitPauliMat p (y ()) (x ()))
    vectorEnumB qubitPauliMat (0, 0) () M M =
      Matrix.single (0, 0) (0, 0) 1 + Matrix.single p p 1 +
        eps • (Matrix.single (0, 0) p 1 + Matrix.single p (0, 0) 1) := by
  intro eps M
  let M' : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • (qubitPauliMat (0, 0) + eps • qubitPauliMat p)
  have hsing (a b q q' : Fin 2 × Fin 2) (v : Polynomial ℂ) :
      Matrix.single a b v q q' = if q = a ∧ q' = b then v else 0 := by
    simp [Matrix.single_apply, eq_comm]
  have heps2 : eps * eps = 1 := by dsimp [eps]; cases sgn <;> norm_num
  have hM'sq : M' * M' = M' := by
    have hmul : (1 + eps • qubitPauliMat p) * (1 + eps • qubitPauliMat p) =
        (2 : ℂ) • (1 + eps • qubitPauliMat p) := by
      have hp2 : (eps • qubitPauliMat p) * (eps • qubitPauliMat p) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, qubitPauliMat_mul_self, smul_smul, heps2, one_smul]
      calc (1 + eps • qubitPauliMat p) * (1 + eps • qubitPauliMat p)
          = (1 * 1 + 1 * (eps • qubitPauliMat p)) +
              ((eps • qubitPauliMat p) * 1 +
                (eps • qubitPauliMat p) * (eps • qubitPauliMat p)) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        _ = (1 + eps • qubitPauliMat p) + (eps • qubitPauliMat p + 1) := by
            rw [Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hp2]
        _ = (2 : ℂ) • (1 + eps • qubitPauliMat p) := by
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp only [M', show qubitPauliMat (0, 0) = 1 from rfl, Matrix.smul_mul, Matrix.mul_smul, hmul,
      smul_smul]
    norm_num
  have htrB (q q' : Fin 2 × Fin 2) :
      ((multiOp qubitPauliMat (legInsert () q emptyUnitFun))ᴴ * M *
        multiOp qubitPauliMat (legInsert () q' emptyUnitFun) * M).trace =
        ((if q = (0, 0) then 1 else if q = p then eps else 0) *
          (if q' = (0, 0) then 1 else if q' = p then eps else 0)) := by
    let eU : (Unit → Fin 2) ≃ Fin 2 :=
      ⟨fun f ↦ f (), fun a _ ↦ a, fun _ ↦ funext fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsub_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
        A.submatrix eU eU * B.submatrix eU eU = (A * B).submatrix eU eU := by
      ext y x; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eU (fun k : Fin 2 ↦ A (y ()) k * B k (x ()))
    have h1 : (multiOp qubitPauliMat (legInsert () q emptyUnitFun))ᴴ =
        (qubitPauliMat q).submatrix eU eU := by
      ext y x
      rw [Matrix.conjTranspose_apply, Matrix.submatrix_apply, multiOp_apply, Fintype.prod_unique]
      simpa [eU] using congr_fun₂ (qubitPauliMat_isHermitian q).eq (y ()) (x ())
    have h2 : M = M'.submatrix eU eU := by ext y x; simp [M, M', eU, mul_add]
    have h3 : multiOp qubitPauliMat (legInsert () q' emptyUnitFun) =
        (qubitPauliMat q').submatrix eU eU := by
      ext y x
      rw [Matrix.submatrix_apply, multiOp_apply, Fintype.prod_unique]
      simp [eU]
    have hm : ((multiOp qubitPauliMat (legInsert () q emptyUnitFun))ᴴ * M *
          multiOp qubitPauliMat (legInsert () q' emptyUnitFun) * M) =
        ((qubitPauliMat q * M' * qubitPauliMat q' * M').submatrix eU eU) := by
      rw [h1, h2, h3, hsub_mul, hsub_mul, hsub_mul]
    rw [hm, trace_submatrix_equiv]
    have hkill (r : Fin 2 × Fin 2) (hr0 : r ≠ (0, 0)) (hrp : r ≠ p) :
        M' * qubitPauliMat r * M' = 0 := by
      have hac := (qubitPauliMat_mul_comm_or_anticomm p r hp).resolve_left (by simp [hr0, hrp])
      have hcomm : (1 + eps • qubitPauliMat p) * qubitPauliMat r =
          qubitPauliMat r * (1 - eps • qubitPauliMat p) := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hac.2, smul_neg, sub_eq_add_neg]
      have hcancel : (1 - eps • qubitPauliMat p) * (1 + eps • qubitPauliMat p) = 0 := by
        have hp2 : (eps • qubitPauliMat p) * (eps • qubitPauliMat p) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, qubitPauliMat_mul_self, smul_smul, heps2, one_smul]
        calc (1 - eps • qubitPauliMat p) * (1 + eps • qubitPauliMat p)
            = (1 * 1 + 1 * (eps • qubitPauliMat p)) -
                ((eps • qubitPauliMat p) * 1 +
                  (eps • qubitPauliMat p) * (eps • qubitPauliMat p)) := by
              rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
          _ = (1 + eps • qubitPauliMat p) - (eps • qubitPauliMat p + 1) := by
              rw [Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hp2]
          _ = 0 := by abel
      simp only [M', show qubitPauliMat (0, 0) = 1 from rfl, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (1 + eps • qubitPauliMat p) (qubitPauliMat r), hcomm,
        Matrix.mul_assoc (qubitPauliMat r), hcancel, Matrix.mul_zero, smul_zero, smul_zero]
    rcases qubitPauliMat_mul_comm_or_anticomm p q hp with ⟨hq, hcq⟩ | ⟨⟨hq0, hqp⟩, _⟩
    · rcases qubitPauliMat_mul_comm_or_anticomm p q' hp with ⟨hq', hcq'⟩ | ⟨⟨hq0', hqp'⟩, _⟩
      · have hcM' : M' * qubitPauliMat q' = qubitPauliMat q' * M' := by
          simp only [M', show qubitPauliMat (0, 0) = 1 from rfl, Matrix.add_mul, Matrix.mul_add,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hcq']
        have htr_eq : (qubitPauliMat q * M' * qubitPauliMat q' * M').trace =
            (qubitPauliMat q * qubitPauliMat q' * M').trace := by
          calc (qubitPauliMat q * M' * qubitPauliMat q' * M').trace
              = (qubitPauliMat q * (M' * qubitPauliMat q') * M').trace := by
                  simp only [Matrix.mul_assoc]
            _ = (qubitPauliMat q * (qubitPauliMat q' * M') * M').trace := by rw [hcM']
            _ = (qubitPauliMat q * qubitPauliMat q' * (M' * M')).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (qubitPauliMat q * qubitPauliMat q' * M').trace := by rw [hM'sq]
        rw [htr_eq]
        have htr_p : (qubitPauliMat p).trace = 0 := by
          simpa [show qubitPauliMat (0, 0) = 1 from rfl, hp.symm] using
            qubitPauliMat_trace_mul (0, 0) p
        have htr_1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
          have htr := qubitPauliMat_trace_mul (0, 0) (0, 0)
          simp only [show qubitPauliMat (0, 0) = 1 from rfl, Matrix.one_mul, ↓reduceIte] at htr
          exact htr
        have htrM : (qubitPauliMat p * M').trace = eps := by
          simp only [M', show qubitPauliMat (0, 0) = 1 from rfl, Matrix.mul_smul, Matrix.mul_add,
            Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, qubitPauliMat_mul_self, htr_p,
            htr_1, smul_eq_mul, zero_add]
          ring
        have htrI : (M' : Matrix (Fin 2) (Fin 2) ℂ).trace = 1 := by
          simp only [M', show qubitPauliMat (0, 0) = 1 from rfl, Matrix.trace_smul,
            Matrix.trace_add, htr_1, htr_p, smul_eq_mul, mul_zero, add_zero]
          norm_num
        rcases hq with hq0 | hqp <;> rcases hq' with hq0' | hqp'
        · rw [hq0, hq0']; simp [show qubitPauliMat (0, 0) = 1 from rfl, htrI]
        · rw [hq0, hqp']; simp [show qubitPauliMat (0, 0) = 1 from rfl, hp, htrM]
        · rw [hqp, hq0']; simp [show qubitPauliMat (0, 0) = 1 from rfl, hp, htrM]
        · rw [hqp, hqp', qubitPauliMat_mul_self, Matrix.one_mul]
          simp [hp, htrI, heps2]
      · have htr_eq : qubitPauliMat q * M' * qubitPauliMat q' * M' =
            qubitPauliMat q * (M' * qubitPauliMat q' * M') := by simp only [Matrix.mul_assoc]
        rw [htr_eq, hkill q' hq0' hqp', Matrix.mul_zero, Matrix.trace_zero]
        simp [hq0', hqp']
    · have htr0 : (qubitPauliMat q * M' * qubitPauliMat q' * M').trace = 0 := by
        rw [Matrix.trace_mul_comm, show M' * (qubitPauliMat q * M' * qubitPauliMat q') =
            (M' * qubitPauliMat q * M') * qubitPauliMat q' by simp only [Matrix.mul_assoc],
          hkill q hq0 hqp, Matrix.zero_mul, Matrix.trace_zero]
      rw [htr0]; simp [hq0, hqp]
  refine Matrix.ext fun q q' ↦ ?_
  rw [vectorEnumB_apply, Finset.sum_eq_single emptyUnitFun
    (fun f _ hf ↦ absurd (eq_emptyUnitFun f) hf) (fun hm ↦ absurd (Finset.mem_univ _) hm),
    opWeight_emptyUnitFun, pow_zero, mul_one, htrB q q']
  by_cases hq0 : q = (0, 0) <;> by_cases hqp : q = p <;>
    by_cases hq0' : q' = (0, 0) <;> by_cases hqp' : q' = p <;>
    simp [hq0, hqp, hq0', hqp', hp, hp.symm, heps2, hsing, Polynomial.smul_eq_C_mul]

/-- **Theorem 4.2** (`\label{theorem:vector-diagonal}`, general form; strictly generalizes the
paper's `d ≥ 2` hypothesis): at any leg `j` of a stabilizer code `S`, either `vectorEnumA` and
`vectorEnumB` factor as `scalar(S') • (e_{I,I} + e_{P,P} ± (e_{I,P} + e_{P,I}))` for a
single-qubit Pauli `P ≠ I` and `(n-1)`-qubit stabilizer code `S'`, or both `vectorEnumA` and
`vectorEnumB` are diagonal. -/
theorem vectorEnum_stabilizerProjFin2_dichotomy {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (j : σ) :
    (∃ (S' : Subgroup (Matrix.unitaryGroup ({s : σ // s ≠ j} → ZMod 2) ℂ))
        (p : Fin 2 × Fin 2) (sgn : Bool),
      IsStabilizerSubgroup S' ∧ p ≠ (0, 0) ∧
      vectorEnumA qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
        scalarEnumA qubitPauliMat (0, 0) (stabilizerProjFin2 S') (stabilizerProjFin2 S') •
          (Matrix.single (0, 0) (0, 0) 1 + Matrix.single p p 1 +
            (if sgn then (1 : ℂ) else -1) •
              (Matrix.single (0, 0) p 1 + Matrix.single p (0, 0) 1)) ∧
      vectorEnumB qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
        scalarEnumB qubitPauliMat (0, 0) (stabilizerProjFin2 S') (stabilizerProjFin2 S') •
          (Matrix.single (0, 0) (0, 0) 1 + Matrix.single p p 1 +
            (if sgn then (1 : ℂ) else -1) •
              (Matrix.single (0, 0) p 1 + Matrix.single p (0, 0) 1))) ∨
    ((∀ p p' : Fin 2 × Fin 2, p ≠ p' →
        vectorEnumA qubitPauliMat (0, 0) j
          (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' = 0) ∧
      (∀ p p' : Fin 2 × Fin 2, p ≠ p' →
        vectorEnumB qubitPauliMat (0, 0) j
          (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' = 0)) := by
  classical
  by_cases hdiag : ∀ p p' : Fin 2 × Fin 2, p ≠ p' →
      vectorEnumA qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' = 0
  · refine .inr ⟨hdiag, fun p p' hp ↦ ?_⟩
    by_contra hne
    exact absurd (hdiag p p' hp)
      ((vectorEnumB_stabilizerProjFin2_ne_zero_iff_vectorEnumA hS j hp).mp hne)
  · push Not at hdiag
    obtain ⟨p₁, p₂, hpne, hne0⟩ := hdiag
    obtain ⟨hp0, hmem⟩ := (vectorEnumA_stabilizerProjFin2_ne_zero_iff hS j hpne).mp hne0
    let p : Fin 2 × Fin 2 := if p₁ = (0, 0) then p₂ else p₁
    have hp : p ≠ (0, 0) := by
      dsimp only [p]; split_ifs with h1
      · exact h1 ▸ hpne.symm
      · exact h1
    let a₀ : ZMod 2 := finTwoEquivZModTwo p.1
    let b₀ : ZMod 2 := finTwoEquivZModTwo p.2
    have hab0 : a₀ ≠ 0 ∨ b₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hp; ext1
      · exact finTwoEquivZModTwo.injective h.1
      · exact finTwoEquivZModTwo.injective h.2
    have hmem' : isSignedPauliMem S (Pi.single j a₀) (Pi.single j b₀) := by
      rcases hp0 with rfl | rfl
      · simpa [p, a₀, b₀] using hmem
      · have hne1 : p₁ ≠ (0, 0) := fun h ↦ hpne h
        simpa [p, hne1, a₀, b₀] using hmem
    obtain ⟨sgn, U₀, hU₀, hm₀⟩ := (isSignedPauliMem_def _ _ _).mp hmem'
    let σ' := {s : σ // s ≠ j}
    let eOpt : Option σ' ≃ σ :=
      { toFun := fun | none => j | some s => s.1
        invFun := fun s ↦ if h : s = j then none else some ⟨s, h⟩
        left_inv := fun | none => by simp | some s => by simp [s.2]
        right_inv := fun s ↦ by by_cases h : s = j <;> simp [h] }
    let T : Subgroup (Matrix.unitaryGroup (Option σ' → ZMod 2) ℂ) :=
      S.map (mapU eOpt.symm).toMonoidHom
    have hT : IsStabilizerSubgroup T := isStabilizerSubgroup_mapU eOpt.symm hS
    let optionLeftHom : Matrix.unitaryGroup (σ' → ZMod 2) ℂ →*
        Matrix.unitaryGroup (Option σ' → ZMod 2) ℂ :=
      { toFun := fun U' ↦ optionKronUnitary U' 1
        map_one' := optionKronUnitary_one_one
        map_mul' := fun _ _ ↦ by rw [optionKronUnitary_mul, one_mul] }
    let S' : Subgroup (Matrix.unitaryGroup (σ' → ZMod 2) ℂ) := T.comap optionLeftHom
    have hS' : IsStabilizerSubgroup S' := by
      refine ⟨fun U' hU' ↦ ?_, fun U₁ hU₁ U₂ hU₂ ↦ ?_, fun hneg ↦ ?_⟩
      · have hTU' : optionKronUnitary U' 1 ∈ Matrix.pauliGroup (Option σ') := hT.1 hU'
        obtain ⟨r, a, b, hmat⟩ := Matrix.mem_pauliGroup_iff.mp hTU'
        obtain ⟨y₀, x₀, hne⟩ := unitary_exists_ne_zero U'
        have ha0 : a none = 0 := by
          have h00 := congr_fun₂ hmat (fun o ↦ Option.elim o 0 y₀) (fun o ↦ Option.elim o 0 x₀)
          simp only [optionKronUnitary_apply, OneMemClass.coe_one, Matrix.one_apply, ↓reduceIte,
            mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.pauliOp_def, Matrix.piKronecker_apply,
            Fintype.prod_option, Option.elim_none, Option.elim_some, Function.comp_def] at h00
          by_contra ha_ne
          have ha1 : a none = 1 := (zmod2_cases (a none)).resolve_left ha_ne
          rw [ha1, Matrix.weylHeisenberg_apply] at h00
          simp only [zero_add, show (0 : ZMod 2) = 1 ↔ False from by decide, ↓reduceIte,
            zero_mul, mul_zero] at h00
          exact hne h00
        refine Matrix.mem_pauliGroup_iff.mpr ⟨r, a ∘ some, b ∘ some, Matrix.ext fun y x ↦ ?_⟩
        have hyx := congr_fun₂ hmat (fun o ↦ Option.elim o 0 y) (fun o ↦ Option.elim o 0 x)
        have hwh0 : Matrix.weylHeisenberg (0 : ZMod 2) (b none) 0 0 = 1 := by
          rcases zmod2_cases (b none) with hb | hb <;>
            simp [hb, Matrix.weylHeisenberg_apply, Matrix.rootOfUnity_zmod_two]
        simp only [optionKronUnitary_apply, OneMemClass.coe_one, Matrix.one_apply, ha0, hwh0,
          Matrix.smul_apply, smul_eq_mul, Matrix.pauliOp_def, Matrix.piKronecker_apply,
          Fintype.prod_option, Option.elim_none, Option.elim_some, ↓reduceIte, mul_one,
          one_mul] at hyx
        rw [show (fun o ↦ Option.elim o 0 y) ∘ some = y from rfl,
          show (fun o ↦ Option.elim o 0 x) ∘ some = x from rfl] at hyx
        simpa [Matrix.pauliOp_def, Matrix.piKronecker_apply] using hyx
      · have hcomm : optionKronUnitary U₁ 1 * optionKronUnitary U₂ 1 =
            optionKronUnitary U₂ 1 * optionKronUnitary U₁ 1 := hT.2.1 _ hU₁ _ hU₂
        rw [optionKronUnitary_mul, optionKronUnitary_mul, one_mul] at hcomm
        exact optionKronUnitary_inj_left 1 hcomm
      · have hnegT : negOneUnitary (Option σ') ∈ T := by
          change optionKronUnitary (negOneUnitary σ') 1 ∈ T at hneg
          rwa [show optionKronUnitary (negOneUnitary σ') 1 = negOneUnitary (Option σ') from
            Subtype.ext <| Matrix.ext fun y x ↦ by
              have h1 := congr_fun₂
                (congrArg Subtype.val (optionKronUnitary_one_one (σ := σ'))) y x
              simp only [OneMemClass.coe_one, optionKronUnitary_apply] at h1
              simp only [optionKronUnitary_apply, OneMemClass.coe_one, coe_negOneUnitary,
                Matrix.neg_apply, neg_mul, h1]] at hneg
        exact hT.2.2 hnegT
    let V₀ : Matrix.unitaryGroup (ZMod 2) ℂ := pmSingleUnitary sgn a₀ b₀
    have hV₀_sq : V₀ * V₀ = 1 := pmSingleUnitary_sq sgn a₀ b₀
    have hU₀_eq : mapU eOpt.symm U₀ = optionKronUnitary 1 V₀ := by
      refine Subtype.ext (Matrix.ext fun y x ↦ ?_)
      rw [mapU_apply, hm₀]
      simp only [optionKronUnitary_apply, OneMemClass.coe_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.pauliHermOp_def, Matrix.piKronecker_apply, V₀, pmSingleUnitary]
      rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
      have hnone : eOpt none = j := rfl
      have hnone' : eOpt.symm j = none := eOpt.symm_apply_eq.mpr rfl
      have hsome : (∏ s : σ', Matrix.pauliHermSingle
            ((Pi.single j a₀ : σ → ZMod 2) (eOpt (some s)))
            ((Pi.single j b₀ : σ → ZMod 2) (eOpt (some s))) (y (some s)) (x (some s))) =
          (1 : Matrix (σ' → ZMod 2) (σ' → ZMod 2) ℂ) (y ∘ some) (x ∘ some) := by
        have hpr : ∀ s : σ', Matrix.pauliHermSingle
              ((Pi.single j a₀ : σ → ZMod 2) (eOpt (some s)))
              ((Pi.single j b₀ : σ → ZMod 2) (eOpt (some s))) (y (some s)) (x (some s)) =
            if y (some s) = x (some s) then 1 else 0 := fun s ↦ by
          have hsj : eOpt (some s) ≠ j := s.2
          simp [hsj, Matrix.pauliHermSingle_zero_zero, Matrix.one_apply]
        simp_rw [hpr, Finset.prod_boole]
        by_cases hyx : y ∘ some = x ∘ some
        · rw [hyx, Matrix.one_apply_eq]
          split_ifs with hall
          · norm_num
          · exact absurd (fun s _ ↦ congrFun hyx s) hall
        · rw [Matrix.one_apply_ne hyx]
          split_ifs with hall
          · exact absurd (funext fun s ↦ hall s (Finset.mem_univ s)) hyx
          · rfl
      simp [hnone, hnone', hsome]; ring
    have hV₀_mem : optionKronUnitary 1 V₀ ∈ T := hU₀_eq ▸ ⟨U₀, hU₀, rfl⟩
    have hV₀_pauli : optionKronUnitary 1 V₀ ∈ Matrix.pauliGroup (Option σ') := hT.1 hV₀_mem
    have hV₀_repr : Matrix.pauliSymplecticRepr ⟨optionKronUnitary 1 V₀, hV₀_pauli⟩ =
        (fun o ↦ Option.elim o a₀ 0, fun o ↦ Option.elim o b₀ 0) := by
      refine (Matrix.pauliSymplecticRepr_eq_iff _ _ _).mpr ?_
      obtain ⟨r, hmat⟩ := (Matrix.pauliSymplecticRepr_eq_iff _ _ _).mp
        (pauliSymplecticRepr_optionKronUnitary (one_mem (Matrix.pauliGroup σ')) a₀ b₀)
      refine ⟨r + if sgn then 0 else 2, Matrix.ext fun y x ↦ ?_⟩
      have hyx := congr_fun₂ hmat y x
      rw [show (⟨1, one_mem (Matrix.pauliGroup σ')⟩ : Matrix.pauliGroup σ') = 1 from rfl,
        Matrix.pauliSymplecticRepr_one] at hyx
      dsimp only at hyx ⊢
      simp only [optionKronUnitary_apply, OneMemClass.coe_one, coe_pauliHermSingleUnitary,
        Matrix.smul_apply, smul_eq_mul] at hyx
      simp only [optionKronUnitary_apply, OneMemClass.coe_one, Matrix.smul_apply, smul_eq_mul,
        V₀, pmSingleUnitary]
      rw [← complex_I_pow_val_add, mul_right_comm, ← hyx]
      cases sgn <;> simp [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
    have hof_none_zero {W : Matrix.unitaryGroup (Option σ' → ZMod 2) ℂ} (hW : W ∈ T)
        (h0 : (Matrix.pauliSymplecticRepr ⟨W, hT.1 hW⟩).1 none = 0 ∧
          (Matrix.pauliSymplecticRepr ⟨W, hT.1 hW⟩).2 none = 0) :
        ∃ U' ∈ S', W = optionKronUnitary U' 1 := by
      obtain ⟨s, a, b, hmat⟩ := hT.eq_pm_pauliHermOp hW
      have hr : Matrix.pauliSymplecticRepr ⟨W, hT.1 hW⟩ = (a, b) :=
        (Matrix.pauliSymplecticRepr_eq_iff _ _ _).mpr
          ⟨_, hmat.trans (pm_smul_pauliHermOp_eq_phase s a b)⟩
      rw [hr] at h0; dsimp only at h0
      let U' := pmPauliUnitary s (a ∘ some) (b ∘ some)
      have hWU' : W = optionKronUnitary U' 1 := by
        refine Subtype.ext (Matrix.ext fun y x ↦ ?_)
        rw [hmat]
        simp only [optionKronUnitary_apply, OneMemClass.coe_one, Matrix.smul_apply, smul_eq_mul,
          Matrix.pauliHermOp_def, Matrix.piKronecker_apply, Fintype.prod_option, h0.1, h0.2,
          Matrix.pauliHermSingle_zero_zero, Matrix.pauliI_eq_one, U', pmPauliUnitary,
          Function.comp_apply]
        ring
      exact ⟨U', by simpa [S', optionLeftHom, hWU'] using hW, hWU'⟩
    let phi : S' × Bool → T := fun ⟨U', b⟩ ↦
      ⟨optionKronUnitary U'.1 (if b then 1 else V₀), by
        cases b
        · exact show optionKronUnitary U'.1 V₀ ∈ T from
            (by rw [optionKronUnitary_mul, mul_one, one_mul] :
              optionKronUnitary U'.1 1 * optionKronUnitary 1 V₀ =
                optionKronUnitary U'.1 V₀) ▸ mul_mem U'.2 hV₀_mem
        · exact U'.2⟩
    have hr_fn (U : Matrix.unitaryGroup (σ' → ZMod 2) ℂ) (hU : U ∈ S') (b : Bool)
        (hm : optionKronUnitary U (if b then 1 else V₀) ∈ T) :
        (Matrix.pauliSymplecticRepr
            ⟨optionKronUnitary U (if b then 1 else V₀), hT.1 hm⟩).1 none =
          (if b then 0 else a₀) ∧
        (Matrix.pauliSymplecticRepr
            ⟨optionKronUnitary U (if b then 1 else V₀), hT.1 hm⟩).2 none =
          (if b then 0 else b₀) := by
      cases b
      · have hmul : (⟨optionKronUnitary U (if false = true then 1 else V₀), hT.1 hm⟩ :
            Matrix.pauliGroup (Option σ')) =
          ⟨optionKronUnitary U (pauliHermSingleUnitary 0 0),
            optionKronUnitary_mem_pauliGroup (hS'.1 hU) 0 0⟩ *
          ⟨optionKronUnitary 1 V₀, hV₀_pauli⟩ := Subtype.ext <| by
          change optionKronUnitary U V₀ =
            optionKronUnitary U (pauliHermSingleUnitary 0 0) * optionKronUnitary 1 V₀
          rw [pauliHermSingleUnitary_zero_zero, optionKronUnitary_mul, mul_one, one_mul]
        rw [hmul, Matrix.pauliSymplecticRepr_mul,
          pauliSymplecticRepr_optionKronUnitary (hS'.1 hU) 0 0, hV₀_repr]
        simp
      · have h1 : (⟨optionKronUnitary U (if true = true then 1 else V₀), hT.1 hm⟩ :
            Matrix.pauliGroup (Option σ')) =
          ⟨optionKronUnitary U (pauliHermSingleUnitary 0 0),
            optionKronUnitary_mem_pauliGroup (hS'.1 hU) 0 0⟩ := Subtype.ext <| by
          change optionKronUnitary U 1 = optionKronUnitary U (pauliHermSingleUnitary 0 0)
          rw [pauliHermSingleUnitary_zero_zero]
        rw [h1, pauliSymplecticRepr_optionKronUnitary (hS'.1 hU) 0 0]
        simp
    have hbij : Function.Bijective phi := by
      refine ⟨fun ⟨⟨U₁, hU₁⟩, b₁⟩ ⟨⟨U₂, hU₂⟩, b₂⟩ heq ↦ ?_, fun ⟨W, hW⟩ ↦ ?_⟩
      · have heq' : optionKronUnitary U₁ (if b₁ then 1 else V₀) =
            optionKronUnitary U₂ (if b₂ then 1 else V₀) := congrArg Subtype.val heq
        have hmem1 : optionKronUnitary U₁ (if b₁ then 1 else V₀) ∈ T :=
          (phi (⟨U₁, hU₁⟩, b₁)).2
        have hmem2 : optionKronUnitary U₂ (if b₂ then 1 else V₀) ∈ T :=
          (phi (⟨U₂, hU₂⟩, b₂)).2
        have hr₁ := hr_fn U₁ hU₁ b₁ hmem1
        have hr₂ := hr_fn U₂ hU₂ b₂ hmem2
        have hb : b₁ = b₂ := by
          have hr_eq := congrArg Matrix.pauliSymplecticRepr
            (Subtype.ext heq' : (⟨_, hT.1 hmem1⟩ : Matrix.pauliGroup (Option σ')) = ⟨_, hT.1 hmem2⟩)
          have h1 := (congrFun (congrArg Prod.fst hr_eq) none).symm.trans hr₁.1 |>.symm.trans hr₂.1
          have h2 := (congrFun (congrArg Prod.snd hr_eq) none).symm.trans hr₁.2 |>.symm.trans hr₂.2
          cases b₁ <;> cases b₂ <;> simp_all
        subst hb
        exact Prod.ext (Subtype.ext (optionKronUnitary_inj_left _ heq')) rfl
      · have horth := (Matrix.mem_pauliGroup_comm_iff ⟨W, hT.1 hW⟩
            ⟨optionKronUnitary 1 V₀, hV₀_pauli⟩).mp (Subtype.ext (hT.2.1 _ hW _ hV₀_mem))
        rw [hV₀_repr, symplecticPairing_def, dotProduct, dotProduct, ← Finset.sum_add_distrib,
          Fintype.sum_option] at horth
        simp only [Option.elim_none, Option.elim_some, Pi.zero_apply, mul_zero, add_zero,
          Finset.sum_const_zero] at horth
        rcases zmod2_symp_orth_cases hab0 horth with h0 | h1
        · obtain ⟨U', hU', rfl⟩ := hof_none_zero hW h0
          exact ⟨(⟨U', hU'⟩, true), rfl⟩
        · have hW' := mul_mem hW hV₀_mem
          have h0' :
              (Matrix.pauliSymplecticRepr ⟨W * optionKronUnitary 1 V₀, hT.1 hW'⟩).1 none = 0 ∧
              (Matrix.pauliSymplecticRepr ⟨W * optionKronUnitary 1 V₀, hT.1 hW'⟩).2 none = 0 := by
            have hmul : (⟨W * optionKronUnitary 1 V₀, hT.1 hW'⟩ : Matrix.pauliGroup (Option σ')) =
                ⟨W, hT.1 hW⟩ * ⟨optionKronUnitary 1 V₀, hV₀_pauli⟩ := rfl
            rw [hmul, Matrix.pauliSymplecticRepr_mul, hV₀_repr]
            simp [h1.1, h1.2, CharTwo.add_self_eq_zero]
          obtain ⟨U', hU', hWU'⟩ := hof_none_zero hW' h0'
          refine ⟨(⟨U', hU'⟩, false), Subtype.ext ?_⟩
          calc optionKronUnitary U' (if false then 1 else V₀)
              = optionKronUnitary U' 1 * optionKronUnitary 1 V₀ := by simp [optionKronUnitary_mul]
            _ = (W * optionKronUnitary 1 V₀) * optionKronUnitary 1 V₀ := by rw [hWU']
            _ = W := by rw [mul_assoc, optionKronUnitary_mul, one_mul, hV₀_sq,
                optionKronUnitary_one_one, mul_one]
    have hcard_T : Nat.card T = 2 * Nat.card S' := by
      rw [← Nat.card_congr (Equiv.ofBijective phi hbij), Nat.card_prod,
        Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
    let M₁ : Matrix (Unit → Fin 2) (Unit → Fin 2) ℂ :=
      Matrix.of fun y x ↦ (2 : ℂ)⁻¹ *
        (qubitPauliMat (0, 0) (y ()) (x ()) +
          (if sgn then (1 : ℂ) else -1) * qubitPauliMat p (y ()) (x ()))
    let eFull : (σ' ⊕ Unit) ≃ σ := (optionEquivSumUnit σ').symm.trans eOpt
    have hproj_S : stabilizerProjFin2 S =
        (disjTensorMatrix (stabilizerProjFin2 S') M₁).submatrix
          (arrowEquiv eFull).symm (arrowEquiv eFull).symm := by
      have hST : S = T.map (mapU eOpt).toMonoidHom := by
        have hcancel : ∀ V : Matrix.unitaryGroup (σ → ZMod 2) ℂ,
            mapU eOpt (mapU eOpt.symm V) = V := fun V ↦ Subtype.ext <| Matrix.ext fun y x ↦
          congr_arg₂ V.1 (funext fun s ↦ by simp) (funext fun s ↦ by simp)
        ext W; simp only [T, Subgroup.mem_map]; constructor
        · intro hW; exact ⟨mapU eOpt.symm W, ⟨W, hW, rfl⟩, hcancel W⟩
        · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩; simpa [hcancel V] using hV
      rw [hST, stabilizerProjFin2_mapU eOpt hT]
      ext y x
      simp only [Matrix.submatrix_apply, arrowEquiv_symm_apply, stabilizerProjFin2_apply,
        disjTensorMatrix_apply]
      have hfT := stabilizer_set_finite hT
      have hfS' := stabilizer_set_finite hS'
      rw [stabilizerProjector_eq_sum hfT, stabilizerProjector_eq_sum hfS', Matrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.sum_apply, Matrix.sum_apply,
        card_stabilizer_toFinset hT, card_stabilizer_toFinset hS', hcard_T, Nat.cast_mul,
        Nat.cast_ofNat, mul_inv]
      let fSum : ↥hfS'.toFinset × Bool → Matrix.unitaryGroup (Option σ' → ZMod 2) ℂ :=
        fun ⟨U', b⟩ ↦ (phi (⟨U'.1, hfS'.mem_toFinset.mp U'.2⟩, b)).1
      have hsumT : (∑ W ∈ hfT.toFinset, W.1 (sitePiEquiv (Option σ') (y ∘ eOpt))
            (sitePiEquiv (Option σ') (x ∘ eOpt))) =
          ∑ U' ∈ hfS'.toFinset,
            ((optionKronUnitary U' 1).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
                (sitePiEquiv (Option σ') (x ∘ eOpt)) +
              (optionKronUnitary U' V₀).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
                (sitePiEquiv (Option σ') (x ∘ eOpt))) := by
        rw [← Finset.sum_attach (s := hfT.toFinset), ← Finset.univ_eq_attach]
        have hbij_fin : Function.Bijective (fun q : ↥hfS'.toFinset × Bool ↦
            (⟨fSum q, hfT.mem_toFinset.mpr (phi (⟨q.1.1, hfS'.mem_toFinset.mp q.1.2⟩, q.2)).2⟩ :
              ↥hfT.toFinset)) := by
          refine ⟨fun ⟨⟨U₁, h₁⟩, b₁⟩ ⟨⟨U₂, h₂⟩, b₂⟩ heq ↦ ?_, fun ⟨W, hW⟩ ↦ ?_⟩
          · have heq' : (phi (⟨U₁, hfS'.mem_toFinset.mp h₁⟩, b₁)).1 =
                (phi (⟨U₂, hfS'.mem_toFinset.mp h₂⟩, b₂)).1 := by
              simpa [fSum] using congrArg Subtype.val heq
            have hphi := @hbij.1
              (⟨U₁, hfS'.mem_toFinset.mp h₁⟩, b₁)
              (⟨U₂, hfS'.mem_toFinset.mp h₂⟩, b₂) (Subtype.ext heq')
            exact Prod.ext (Subtype.ext (congrArg (fun p : S' × Bool ↦ p.1.1) hphi))
              (congrArg (fun p : S' × Bool ↦ p.2) hphi)
          · obtain ⟨⟨⟨U, hU⟩, b⟩, hW'⟩ := hbij.2 ⟨W, hfT.mem_toFinset.mp hW⟩
            refine ⟨(⟨U, hfS'.mem_toFinset.mpr hU⟩, b), Subtype.ext ?_⟩
            simpa [fSum] using congrArg (fun p : ↥T ↦ p.1) hW'
        rw [← Fintype.sum_equiv (Equiv.ofBijective _ hbij_fin)
          (fun q ↦ (fSum q).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
            (sitePiEquiv (Option σ') (x ∘ eOpt)))
          (fun W : ↥hfT.toFinset ↦ W.1.1 (sitePiEquiv (Option σ') (y ∘ eOpt))
            (sitePiEquiv (Option σ') (x ∘ eOpt))) (fun _ ↦ rfl),
          Fintype.sum_prod_type]
        have hbool : ∀ U' : ↥hfS'.toFinset,
            (∑ b : Bool, (fSum (U', b)).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
              (sitePiEquiv (Option σ') (x ∘ eOpt))) =
            (optionKronUnitary U'.1 1).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
              (sitePiEquiv (Option σ') (x ∘ eOpt)) +
            (optionKronUnitary U'.1 V₀).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
              (sitePiEquiv (Option σ') (x ∘ eOpt)) := fun U' ↦ by
          rw [Fintype.sum_bool]; simp [fSum, phi]
        simp_rw [hbool]
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach (s := hfS'.toFinset) fun U' ↦
          (optionKronUnitary U' 1).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
            (sitePiEquiv (Option σ') (x ∘ eOpt)) +
          (optionKronUnitary U' V₀).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
            (sitePiEquiv (Option σ') (x ∘ eOpt))
      rw [hsumT]
      have hfactor : (∑ U' ∈ hfS'.toFinset,
            ((optionKronUnitary U' 1).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
                (sitePiEquiv (Option σ') (x ∘ eOpt)) +
              (optionKronUnitary U' V₀).1 (sitePiEquiv (Option σ') (y ∘ eOpt))
                (sitePiEquiv (Option σ') (x ∘ eOpt)))) =
          (∑ U' ∈ hfS'.toFinset, U'.1 (sitePiEquiv σ' (y ∘ eFull ∘ Sum.inl))
            (sitePiEquiv σ' (x ∘ eFull ∘ Sum.inl))) *
          ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) (finTwoEquivZModTwo (y j))
              (finTwoEquivZModTwo (x j)) +
            V₀.1 (finTwoEquivZModTwo (y j)) (finTwoEquivZModTwo (x j))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun U' _ ↦ ?_
        have hcomp_y : sitePiEquiv (Option σ') (y ∘ eOpt) ∘ some =
            sitePiEquiv σ' (y ∘ eFull ∘ Sum.inl) :=
          funext fun s ↦ by simp [sitePiEquiv_apply, eFull]
        have hcomp_x : sitePiEquiv (Option σ') (x ∘ eOpt) ∘ some =
            sitePiEquiv σ' (x ∘ eFull ∘ Sum.inl) :=
          funext fun s ↦ by simp [sitePiEquiv_apply, eFull]
        simp only [optionKronUnitary_apply, OneMemClass.coe_one, hcomp_y, hcomp_x,
          sitePiEquiv_apply, Function.comp_apply, show eOpt none = j from rfl]
        ring
      rw [hfactor]
      have hM1 : M₁ (y ∘ eFull ∘ Sum.inr) (x ∘ eFull ∘ Sum.inr) =
          (2 : ℂ)⁻¹ * ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) (finTwoEquivZModTwo (y j))
              (finTwoEquivZModTwo (x j)) +
            V₀.1 (finTwoEquivZModTwo (y j)) (finTwoEquivZModTwo (x j))) := by
        have h10 : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) (finTwoEquivZModTwo (y j))
              (finTwoEquivZModTwo (x j)) = qubitPauliMat (0, 0) (y j) (x j) := by
          have h10' := congr_fun₂ (qubitPauliMat_eq_submatrix_pauliHermSingle (0, 0)) (y j) (x j)
          rw [Matrix.submatrix_apply, show finTwoEquivZModTwo (0 : Fin 2) = 0 from rfl,
            Matrix.pauliHermSingle_zero_zero, Matrix.pauliI_eq_one] at h10'
          exact h10'
        have hpq : V₀.1 (finTwoEquivZModTwo (y j)) (finTwoEquivZModTwo (x j)) =
            (if sgn then (1 : ℂ) else -1) * qubitPauliMat p (y j) (x j) := by
          have hpq' := congr_fun₂ (qubitPauliMat_eq_submatrix_pauliHermSingle p) (y j) (x j)
          rw [Matrix.submatrix_apply] at hpq'
          simp only [V₀, pmSingleUnitary, Matrix.smul_apply, smul_eq_mul, a₀, b₀]
          rw [hpq']
        simp only [M₁, Matrix.of_apply, Function.comp_apply, eFull, Equiv.trans_apply,
          optionEquivSumUnit_symm_inr, show eOpt none = j from rfl, h10, hpq]
      change M₁ ((y ∘ eFull) ∘ Sum.inr) ((x ∘ eFull) ∘ Sum.inr) = _ at hM1
      rw [hM1]; simp only [Function.comp_assoc]; ring
    have hej : eFull (Sum.inr ()) = j := by simp [eFull, eOpt]
    have hA : vectorEnumA qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
        scalarEnumA qubitPauliMat (0, 0) (stabilizerProjFin2 S') (stabilizerProjFin2 S') •
          (Matrix.single (0, 0) (0, 0) 1 + Matrix.single p p 1 +
            (if sgn then (1 : ℂ) else -1) •
              (Matrix.single (0, 0) p 1 + Matrix.single p (0, 0) 1)) := by
      conv_lhs => rw [← hej]
      rw [hproj_S, vectorEnumA_submatrix_arrowEquiv, vectorEnumA_inr,
        unit_pauli_vectorEnumA p hp sgn]
    have hB : vectorEnumB qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
        scalarEnumB qubitPauliMat (0, 0) (stabilizerProjFin2 S') (stabilizerProjFin2 S') •
          (Matrix.single (0, 0) (0, 0) 1 + Matrix.single p p 1 +
            (if sgn then (1 : ℂ) else -1) •
              (Matrix.single (0, 0) p 1 + Matrix.single p (0, 0) 1)) := by
      conv_lhs => rw [← hej]
      rw [hproj_S, vectorEnumB_submatrix_arrowEquiv, vectorEnumB_inr,
        unit_pauli_vectorEnumB p hp sgn]
    exact .inl ⟨S', p, sgn, hS', hp, hA, hB⟩

end Theorem46

end Papers.arxiv_2211_02756

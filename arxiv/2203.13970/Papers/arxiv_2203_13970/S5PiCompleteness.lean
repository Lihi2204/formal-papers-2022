module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.S5PiHenkinModel
public import Mathlib.Data.Set.Card

/-!
# Fine (1970) Bounded Equivalence and Completeness of $\mathsf{S5\Pi^+}$ and $\mathsf{S5KhPAL\Pi^+}$

Fine's (1970) bounded equivalence (`Similar`), the finite-cofinite splitting lemma
(`exists_split_of_similar`) showing that every $\mathbf{EL\Pi}$-formula has the same satisfaction
value in any atomic Boolean general model `(M, D)` as in the full epistemic model `M`
(`satisfiesD_iff_satisfies_of_isAtomicBoolDomain`), completeness of $\mathsf{S5\Pi^+}$
(`S5PiProvable.complete`, `prop.s5+`) and $\mathsf{S5KhPAL\Pi^+}$ (`SKhPALPiProvable.complete`,
`thm.comppalkhpi`) over infinite atom vocabularies in all universes, and the completeness bridge to
inquisitive logic with tensor disjunction $\mathbf{InqL}^\otimes$, proved under standard Lean
axioms.

## Main declarations

- Quantifier depth, free-variable finsets, and bounded equivalence:
  `PALKhPiFormula.freeVarsFinset`, `PALKhPiFormula.mem_freeVarsFinset_iff`,
  `PALKhPiFormula.qDepth`, `atomType`, `Similar`, `Similar.refl`, `Similar.symm`,
  `Similar.erase`.
- Fine (1970) bounded splitting and atomic Boolean domain reduction:
  `exists_split_of_similar`, `satisfiesD_iff_satisfies_of_similar`,
  `satisfiesD_iff_satisfies_of_isAtomicBoolDomain`.
- Completeness and $\mathbf{InqL}^\otimes$ bridge: `S5PiProvable.complete`,
  `S5PiProvable.sound_and_complete`, `SKhPALPiProvable.complete`,
  `SKhPALPiProvable.sound_and_complete`, `supportValid_iff_skhPALPiProvable_kh`,
  `mem_inqLTensor_iff_skhPALPiProvable_kh`.

## Source correspondence

Corresponds to Section 4.3 (`\label{prop.s5+}` and `\label{thm.comppalkhpi}`, lines 1250–1269)
of `arXiv:2203.13970v1` (`arxivtensor.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w w₁ w₂

/-! ### Free-Variable Finsets and Quantifier Depth -/

namespace PALKhPiFormula
section DepthAndFreeVars
variable {A : Type u}

/-- Finite set of propositional atoms occurring free in a $\mathbf{PALKh\Pi}$-formula. -/
def freeVarsFinset [DecidableEq A] : PALKhPiFormula A → Finset A
  | var p => {p}
  | bot => ∅
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ | announce φ ψ =>
      φ.freeVarsFinset ∪ ψ.freeVarsFinset
  | k φ => φ.freeVarsFinset
  | kh α => α.varList.toFinset
  | all p φ => φ.freeVarsFinset.erase p

@[simp, grind =] lemma freeVarsFinset_var [DecidableEq A] (p : A) :
    (var p).freeVarsFinset = {p} := rfl
@[simp, grind =] lemma freeVarsFinset_bot [DecidableEq A] :
    (bot : PALKhPiFormula A).freeVarsFinset = ∅ := rfl
@[simp, grind =] lemma freeVarsFinset_and [DecidableEq A] (φ ψ : PALKhPiFormula A) :
    (φ.and ψ).freeVarsFinset = φ.freeVarsFinset ∪ ψ.freeVarsFinset := rfl
@[simp, grind =] lemma freeVarsFinset_or [DecidableEq A] (φ ψ : PALKhPiFormula A) :
    (φ.or ψ).freeVarsFinset = φ.freeVarsFinset ∪ ψ.freeVarsFinset := rfl
@[simp, grind =] lemma freeVarsFinset_tensor [DecidableEq A] (φ ψ : PALKhPiFormula A) :
    (φ.tensor ψ).freeVarsFinset = φ.freeVarsFinset ∪ ψ.freeVarsFinset := rfl
@[simp, grind =] lemma freeVarsFinset_imp [DecidableEq A] (φ ψ : PALKhPiFormula A) :
    (φ.imp ψ).freeVarsFinset = φ.freeVarsFinset ∪ ψ.freeVarsFinset := rfl
@[simp, grind =] lemma freeVarsFinset_k [DecidableEq A] (φ : PALKhPiFormula A) :
    (k φ).freeVarsFinset = φ.freeVarsFinset := rfl
@[simp, grind =] lemma freeVarsFinset_kh [DecidableEq A] (α : PLTensorFormula A) :
    (kh α).freeVarsFinset = α.varList.toFinset := rfl
@[simp, grind =] lemma freeVarsFinset_all [DecidableEq A] (p : A) (φ : PALKhPiFormula A) :
    (all p φ).freeVarsFinset = φ.freeVarsFinset.erase p := rfl
@[simp, grind =] lemma freeVarsFinset_announce [DecidableEq A] (ψ φ : PALKhPiFormula A) :
    (announce ψ φ).freeVarsFinset = ψ.freeVarsFinset ∪ φ.freeVarsFinset := rfl

/-- Membership in `φ.freeVarsFinset` coincides with the free-occurrence predicate `φ.IsFreeIn`. -/
@[simp, grind =] theorem mem_freeVarsFinset_iff [DecidableEq A] (φ : PALKhPiFormula A) (p : A) :
    p ∈ φ.freeVarsFinset ↔ φ.IsFreeIn p := by
  induction φ with
  | var q => simp [Finset.mem_singleton]
  | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | k _ ih => simpa using ih
  | kh α => simp [PLTensorFormula.mem_varList_iff]
  | all q _ ih => simp [Finset.mem_erase, ih]

/-- Propositional quantifier nesting depth of a $\mathbf{PALKh\Pi}$-formula. -/
def qDepth : PALKhPiFormula A → ℕ
  | var _ | bot | kh _ => 0
  | and φ ψ | or φ ψ | tensor φ ψ | imp φ ψ => max φ.qDepth ψ.qDepth
  | k φ => φ.qDepth
  | all _ φ => φ.qDepth + 1
  | announce _ _ => 0

@[simp, grind =] lemma qDepth_var (p : A) : (var p).qDepth = 0 := rfl
@[simp, grind =] lemma qDepth_bot : (bot : PALKhPiFormula A).qDepth = 0 := rfl
@[simp, grind =] lemma qDepth_kh (α : PLTensorFormula A) : (kh α).qDepth = 0 := rfl
@[simp, grind =] lemma qDepth_and (φ ψ : PALKhPiFormula A) :
    (φ.and ψ).qDepth = max φ.qDepth ψ.qDepth := rfl
@[simp, grind =] lemma qDepth_or (φ ψ : PALKhPiFormula A) :
    (φ.or ψ).qDepth = max φ.qDepth ψ.qDepth := rfl
@[simp, grind =] lemma qDepth_tensor (φ ψ : PALKhPiFormula A) :
    (φ.tensor ψ).qDepth = max φ.qDepth ψ.qDepth := rfl
@[simp, grind =] lemma qDepth_imp (φ ψ : PALKhPiFormula A) :
    (φ.imp ψ).qDepth = max φ.qDepth ψ.qDepth := rfl
@[simp, grind =] lemma qDepth_k (φ : PALKhPiFormula A) : (k φ).qDepth = φ.qDepth := rfl
@[simp, grind =] lemma qDepth_all (p : A) (φ : PALKhPiFormula A) :
    (all p φ).qDepth = φ.qDepth + 1 := rfl
@[simp, grind =] lemma qDepth_announce (ψ φ : PALKhPiFormula A) :
    (announce ψ φ).qDepth = 0 := rfl

end DepthAndFreeVars
end PALKhPiFormula

/-! ### Fine (1970) Bounded Equivalence and Splitting Lemma -/

section BoundedEquivalence

/-- Boolean profile (atom type) of world `x` across the finite atom set `F`. -/
noncomputable def atomType {A : Type u} (M : EpistemicModel.{u, w} A) (F : Finset A)
    (x : M.World) : F → Bool :=
  fun p ↦ @decide (x ∈ M.val p.1) (Classical.propDecidable _)

private lemma atomType_eq_iff {A : Type u} {M₁ : EpistemicModel.{u, w₁} A}
    {M₂ : EpistemicModel.{u, w₂} A} {F : Finset A} {x₁ : M₁.World} {x₂ : M₂.World} :
    atomType M₁ F x₁ = atomType M₂ F x₂ ↔ ∀ p ∈ F, x₁ ∈ M₁.val p ↔ x₂ ∈ M₂.val p := by
  constructor
  · intro h p hp
    have hq := congr_fun h ⟨p, hp⟩
    simpa only [atomType, decide_eq_decide] using hq
  · intro h
    funext p
    have hp := h p.1 p.2
    simp only [atomType]
    exact decide_eq_decide.mpr hp

/-- Fine's (1970) bounded equivalence `(M₁, x₁) ~_F^N (M₂, x₂)`: pointed valuations agree on `F`,
and every `F`-atom-type class has identical cardinality in `M₁` and `M₂` up to threshold `N`. -/
def Similar {A : Type u} (F : Finset A) (N : ℕ)
    (M₁ : EpistemicModel.{u, w₁} A) (M₂ : EpistemicModel.{u, w₂} A)
    (x₁ : M₁.World) (x₂ : M₂.World) : Prop :=
  (∀ p ∈ F, x₁ ∈ M₁.val p ↔ x₂ ∈ M₂.val p) ∧
    ∀ τ : F → Bool,
      min (Set.encard {x : M₁.World | atomType M₁ F x = τ}) (N : ℕ∞) =
        min (Set.encard {y : M₂.World | atomType M₂ F y = τ}) (N : ℕ∞)

lemma Similar.refl {A : Type u} (F : Finset A) (N : ℕ) (M : EpistemicModel.{u, w} A)
    (x : M.World) : Similar F N M M x x :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

lemma Similar.symm {A : Type u} {F : Finset A} {N : ℕ}
    {M₁ : EpistemicModel.{u, w₁} A} {M₂ : EpistemicModel.{u, w₂} A}
    {x₁ : M₁.World} {x₂ : M₂.World} (h : Similar F N M₁ M₂ x₁ x₂) :
    Similar F N M₂ M₁ x₂ x₁ :=
  ⟨fun p hp ↦ (h.1 p hp).symm, fun τ ↦ (h.2 τ).symm⟩

private lemma min_add_eq_min_min (a b n : ℕ∞) :
    min (a + b) n = min (min a n + min b n) n := by
  rcases le_total a n with han | hna
  · rcases le_total b n with hbn | hnb
    · simp [min_eq_left han, min_eq_left hbn]
    · have hab : n ≤ a + b := hnb.trans le_add_self
      have hm : n ≤ min a n + min b n := (min_eq_right hnb).symm.le.trans le_add_self
      rw [min_eq_right hab, min_eq_right hm]
  · have hab : n ≤ a + b := hna.trans le_self_add
    have hm : n ≤ min a n + min b n := (min_eq_right hna).symm.le.trans le_self_add
    rw [min_eq_right hab, min_eq_right hm]

private lemma encard_atomType_erase {A : Type u} [DecidableEq A] {F : Finset A} {p : A}
    (hp : p ∈ F) (τ : F.erase p → Bool) (M : EpistemicModel.{u, w} A) :
    let τT : F → Bool := fun q ↦
      if hq : q.1 = p then true else τ ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩
    let τF : F → Bool := fun q ↦
      if hq : q.1 = p then false else τ ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩
    Set.encard {x : M.World | atomType M (F.erase p) x = τ} =
      Set.encard {x : M.World | atomType M F x = τT} +
        Set.encard {x : M.World | atomType M F x = τF} := by
  intro τT τF
  have hunion : {x : M.World | atomType M (F.erase p) x = τ} =
      {x : M.World | atomType M F x = τT} ∪ {x : M.World | atomType M F x = τF} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hx
      by_cases hxp : x ∈ M.val p
      · left
        funext ⟨q, hq⟩
        by_cases hqp : q = p
        · subst hqp; simp [atomType, τT, hxp]
        · have hq' := congr_fun hx ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩⟩
          simpa [atomType, τT, hqp] using hq'
      · right
        funext ⟨q, hq⟩
        by_cases hqp : q = p
        · subst hqp; simp [atomType, τF, hxp]
        · have hq' := congr_fun hx ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩⟩
          simpa [atomType, τF, hqp] using hq'
    · rintro (hx | hx) <;> funext ⟨q, hq⟩
      · have hq' := congr_fun hx ⟨q, Finset.mem_of_mem_erase hq⟩
        simpa [atomType, τT, Finset.ne_of_mem_erase hq] using hq'
      · have hq' := congr_fun hx ⟨q, Finset.mem_of_mem_erase hq⟩
        simpa [atomType, τF, Finset.ne_of_mem_erase hq] using hq'
  have hdisj : Disjoint {x : M.World | atomType M F x = τT}
      {x : M.World | atomType M F x = τF} := by
    rw [Set.disjoint_left]
    intro x hxT hxF
    have h1 : τT ⟨p, hp⟩ = true := by simp [τT]
    have h2 : τF ⟨p, hp⟩ = false := by simp [τF]
    have hc := hxT.symm.trans hxF
    have h3 := congr_fun hc ⟨p, hp⟩
    rw [h1, h2] at h3
    exact Bool.noConfusion h3
  rw [hunion, Set.encard_union_eq hdisj]

/-- Bounded equivalence is preserved under removing an atom `p` from the signature `F`. -/
lemma Similar.erase {A : Type u} [DecidableEq A] {F : Finset A} {N : ℕ}
    {M₁ : EpistemicModel.{u, w₁} A} {M₂ : EpistemicModel.{u, w₂} A}
    {x₁ : M₁.World} {x₂ : M₂.World} (h : Similar F N M₁ M₂ x₁ x₂) (p : A) :
    Similar (F.erase p) N M₁ M₂ x₁ x₂ := by
  refine ⟨fun q hq ↦ h.1 q (Finset.mem_of_mem_erase hq), ?_⟩
  by_cases hp : p ∈ F
  · intro τ
    let τT : F → Bool := fun q ↦
      if hq : q.1 = p then true else τ ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩
    let τF : F → Bool := fun q ↦
      if hq : q.1 = p then false else τ ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩
    rw [encard_atomType_erase hp τ M₁, encard_atomType_erase hp τ M₂]
    calc min (Set.encard {x : M₁.World | atomType M₁ F x = τT} +
          Set.encard {x : M₁.World | atomType M₁ F x = τF}) (N : ℕ∞)
        = min (min (Set.encard {x : M₁.World | atomType M₁ F x = τT}) (N : ℕ∞) +
            min (Set.encard {x : M₁.World | atomType M₁ F x = τF}) (N : ℕ∞)) (N : ℕ∞) :=
          min_add_eq_min_min _ _ _
      _ = min (min (Set.encard {x : M₂.World | atomType M₂ F x = τT}) (N : ℕ∞) +
            min (Set.encard {x : M₂.World | atomType M₂ F x = τF}) (N : ℕ∞)) (N : ℕ∞) := by
          rw [h.2 τT, h.2 τF]
      _ = min (Set.encard {x : M₂.World | atomType M₂ F x = τT} +
            Set.encard {x : M₂.World | atomType M₂ F x = τF}) (N : ℕ∞) :=
          (min_add_eq_min_min _ _ _).symm
  · rw [Finset.erase_eq_of_notMem hp]
    exact h.2

private lemma exists_subset_encard_eq_with_mem {W : Type w} {S : Set W} {n : ℕ} {x : W}
    (P : Prop) [Decidable P] [Decidable (x ∈ S)] (hP : P → x ∈ S) (hPpos : P → 1 ≤ n)
    (hle : (if P then (n : ℕ∞) else if x ∈ S then ((n + 1 : ℕ) : ℕ∞) else (n : ℕ∞)) ≤
      S.encard) :
    ∃ T ⊆ S, T.encard = (n : ℕ∞) ∧ (P ↔ x ∈ T) := by
  by_cases hp : P
  · have hxS : x ∈ S := hP hp
    have h1n : (1 : ℕ∞) ≤ (n : ℕ∞) := Nat.cast_le.mpr (hPpos hp)
    have hnS : (n : ℕ∞) ≤ S.encard := by simpa [hp] using hle
    obtain ⟨T, hxT, hTS, hTcard⟩ :=
      Set.exists_superset_subset_encard_eq (Set.singleton_subset_iff.mpr hxS)
        (by simpa using h1n) hnS
    exact ⟨T, hTS, hTcard, ⟨fun _ ↦ hxT rfl, fun _ ↦ hp⟩⟩
  · by_cases hxS : x ∈ S
    · have hn1S : (n : ℕ∞) + 1 ≤ S.encard := by
        simpa [hp, hxS, Nat.cast_add] using hle
      have hnS : (n : ℕ∞) ≤ (S \ {x}).encard := by
        rw [← Set.encard_sdiff_singleton_add_one hxS] at hn1S
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hn1S
      obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_encard_eq hnS
      exact ⟨T, hTS.trans Set.sdiff_subset, hTcard,
        ⟨fun h ↦ absurd h hp, fun hxT ↦ absurd rfl (hTS hxT).2⟩⟩
    · have hnS : (n : ℕ∞) ≤ S.encard := by simpa [hp, hxS] using hle
      obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_encard_eq hnS
      exact ⟨T, hTS, hTcard, ⟨fun h ↦ absurd h hp, fun hxT ↦ absurd (hTS hxT) hxS⟩⟩

private lemma class_split_aux {W₁ : Type w₁} {W₂ : Type w₂}
    {C₁ : Set W₁} {C₂ : Set W₂} {A₁ : Set W₁} (hA₁ : A₁ ⊆ C₁) {K : ℕ} (hK : 1 ≤ K)
    (hcard : min C₁.encard ((2 * K : ℕ) : ℕ∞) = min C₂.encard ((2 * K : ℕ) : ℕ∞))
    {x₁ : W₁} {x₂ : W₂} (hx : x₁ ∈ C₁ ↔ x₂ ∈ C₂) :
    ∃ A₂ : Set W₂, A₂ ⊆ C₂ ∧ (x₁ ∈ A₁ ↔ x₂ ∈ A₂) ∧
      min A₁.encard (K : ℕ∞) = min A₂.encard (K : ℕ∞) ∧
      min (C₁ \ A₁).encard (K : ℕ∞) = min (C₂ \ A₂).encard (K : ℕ∞) ∧
      (A₂.Finite ∨ (C₂ \ A₂).Finite) := by
  classical
  let B₁ := C₁ \ A₁
  have hsum₁ : B₁.encard + A₁.encard = C₁.encard := Set.encard_sdiff_add_encard_of_subset hA₁
  by_cases hAK : A₁.encard < (K : ℕ∞) <;> by_cases hBK : B₁.encard < (K : ℕ∞)
  · have hAfin : A₁.Finite := Set.finite_of_encard_le_coe hAK.le
    have hBfin : B₁.Finite := Set.finite_of_encard_le_coe hBK.le
    obtain ⟨a, ha⟩ := hAfin.exists_encard_eq_coe
    obtain ⟨b, hb⟩ := hBfin.exists_encard_eq_coe
    have haK : a < K := Nat.cast_lt.mp (ha ▸ hAK)
    have hbK : b < K := Nat.cast_lt.mp (hb ▸ hBK)
    have hC₁ : C₁.encard = ((a + b : ℕ) : ℕ∞) := by
      rw [← hsum₁, ha, hb, add_comm, Nat.cast_add]
    have hlt2K : ((a + b : ℕ) : ℕ∞) < ((2 * K : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)
    have hmin₁ : min C₁.encard ((2 * K : ℕ) : ℕ∞) = ((a + b : ℕ) : ℕ∞) := by
      rw [hC₁, min_eq_left hlt2K.le]
    have hC₂ : C₂.encard = ((a + b : ℕ) : ℕ∞) := by
      have hmin₂ : min C₂.encard ((2 * K : ℕ) : ℕ∞) = ((a + b : ℕ) : ℕ∞) := hcard ▸ hmin₁
      rcases le_or_gt ((2 * K : ℕ) : ℕ∞) C₂.encard with hge | hlt
      · rw [min_eq_right hge] at hmin₂
        exact absurd hmin₂ hlt2K.ne'
      · rwa [min_eq_left hlt.le] at hmin₂
    have hle : (if x₁ ∈ A₁ then (a : ℕ∞) else
        if x₂ ∈ C₂ then ((a + 1 : ℕ) : ℕ∞) else (a : ℕ∞)) ≤ C₂.encard := by
      rw [hC₂]
      split_ifs with h1 h2
      · exact Nat.cast_le.mpr (Nat.le_add_right a b)
      · have hxB : x₁ ∈ B₁ := ⟨hx.mpr h2, h1⟩
        have hb1 : (1 : ℕ∞) ≤ (b : ℕ∞) :=
          hb ▸ Set.one_le_encard_iff_nonempty.mpr ⟨x₁, hxB⟩
        exact Nat.cast_le.mpr (Nat.add_le_add_left (Nat.cast_le.mp hb1) a)
      · exact Nat.cast_le.mpr (Nat.le_add_right a b)
    obtain ⟨A₂, hA₂C, hA₂card, hxmem⟩ := exists_subset_encard_eq_with_mem (x₁ ∈ A₁)
      (fun h ↦ hx.mp (hA₁ h))
      (fun h ↦ Nat.cast_le.mp
        ((ha ▸ Set.one_le_encard_iff_nonempty.mpr ⟨x₁, h⟩) : (1 : ℕ∞) ≤ (a : ℕ∞))) hle
    have hB₂card : (C₂ \ A₂).encard = (b : ℕ∞) := by
      have hsum₂ := Set.encard_sdiff_add_encard_of_subset hA₂C
      rw [hC₂, hA₂card, add_comm a b, Nat.cast_add] at hsum₂
      exact le_antisymm
        ((ENat.add_le_add_iff_right (ENat.natCast_ne_top a)).mp hsum₂.le)
        ((ENat.add_le_add_iff_right (ENat.natCast_ne_top a)).mp hsum₂.ge)
    refine ⟨A₂, hA₂C, hxmem, by rw [ha, hA₂card], by rw [hb, hB₂card],
      Or.inl (Set.finite_of_encard_eq_coe hA₂card)⟩
  · have hBK' : (K : ℕ∞) ≤ B₁.encard := le_of_not_gt hBK
    have hAfin : A₁.Finite := Set.finite_of_encard_le_coe hAK.le
    obtain ⟨a, ha⟩ := hAfin.exists_encard_eq_coe
    have haK : a < K := Nat.cast_lt.mp (ha ▸ hAK)
    have haKC₁ : ((a + K : ℕ) : ℕ∞) ≤ C₁.encard := by
      rw [← hsum₁, ha, Nat.cast_add, add_comm]
      exact add_le_add_left hBK' _
    have haK2K : ((a + K : ℕ) : ℕ∞) ≤ ((2 * K : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    have haKC₂ : ((a + K : ℕ) : ℕ∞) ≤ C₂.encard := by
      have hmin₁ : ((a + K : ℕ) : ℕ∞) ≤ min C₁.encard ((2 * K : ℕ) : ℕ∞) := le_min haKC₁ haK2K
      exact (hmin₁.trans_eq hcard).trans (min_le_left _ _)
    have hle : (if x₁ ∈ A₁ then (a : ℕ∞) else
        if x₂ ∈ C₂ then ((a + 1 : ℕ) : ℕ∞) else (a : ℕ∞)) ≤ C₂.encard := by
      refine le_trans ?_ haKC₂
      split_ifs <;> exact Nat.cast_le.mpr (by omega)
    obtain ⟨A₂, hA₂C, hA₂card, hxmem⟩ := exists_subset_encard_eq_with_mem (x₁ ∈ A₁)
      (fun h ↦ hx.mp (hA₁ h))
      (fun h ↦ Nat.cast_le.mp
        ((ha ▸ Set.one_le_encard_iff_nonempty.mpr ⟨x₁, h⟩) : (1 : ℕ∞) ≤ (a : ℕ∞))) hle
    have hKB₂ : (K : ℕ∞) ≤ (C₂ \ A₂).encard := by
      rw [← Set.encard_sdiff_add_encard_of_subset hA₂C, hA₂card, Nat.cast_add] at haKC₂
      rw [add_comm] at haKC₂
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top a)).mp haKC₂
    refine ⟨A₂, hA₂C, hxmem, by rw [ha, hA₂card],
      by rw [min_eq_right hBK', min_eq_right hKB₂],
      Or.inl (Set.finite_of_encard_eq_coe hA₂card)⟩
  · have hAK' : (K : ℕ∞) ≤ A₁.encard := le_of_not_gt hAK
    have hBfin : B₁.Finite := Set.finite_of_encard_le_coe hBK.le
    obtain ⟨b, hb⟩ := hBfin.exists_encard_eq_coe
    have hbK : b < K := Nat.cast_lt.mp (hb ▸ hBK)
    have hKbC₁ : ((K + b : ℕ) : ℕ∞) ≤ C₁.encard := by
      rw [← hsum₁, hb, Nat.cast_add, add_comm]
      exact add_le_add_right hAK' _
    have hKb2K : ((K + b : ℕ) : ℕ∞) ≤ ((2 * K : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    have hKbC₂ : ((K + b : ℕ) : ℕ∞) ≤ C₂.encard := by
      have hmin₁ : ((K + b : ℕ) : ℕ∞) ≤ min C₁.encard ((2 * K : ℕ) : ℕ∞) := le_min hKbC₁ hKb2K
      exact (hmin₁.trans_eq hcard).trans (min_le_left _ _)
    have hle : (if x₁ ∈ B₁ then (b : ℕ∞) else
        if x₂ ∈ C₂ then ((b + 1 : ℕ) : ℕ∞) else (b : ℕ∞)) ≤ C₂.encard := by
      refine le_trans ?_ hKbC₂
      split_ifs <;> exact Nat.cast_le.mpr (by omega)
    obtain ⟨B₂, hB₂C, hB₂card, hxBmem⟩ := exists_subset_encard_eq_with_mem (x₁ ∈ B₁)
      (fun h ↦ hx.mp h.1)
      (fun h ↦ Nat.cast_le.mp
        ((hb ▸ Set.one_le_encard_iff_nonempty.mpr ⟨x₁, h⟩) : (1 : ℕ∞) ≤ (b : ℕ∞))) hle
    let A₂ := C₂ \ B₂
    have hdiff₂ : C₂ \ A₂ = B₂ := by
      ext y; simp only [A₂, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨hyC, hy⟩ ↦ hy hyC, fun hyB ↦ ⟨hB₂C hyB, fun _ ↦ hyB⟩⟩
    have hxmem : x₁ ∈ A₁ ↔ x₂ ∈ A₂ := by
      by_cases hx₂ : x₂ ∈ C₂
      · have hx₁ : x₁ ∈ C₁ := hx.mpr hx₂
        have hnotB : x₁ ∈ A₁ ↔ x₁ ∉ B₁ := ⟨fun h hb' ↦ hb'.2 h, fun h ↦
          by_contra fun ha' ↦ h ⟨hx₁, ha'⟩⟩
        have hnotB₂ : x₂ ∈ A₂ ↔ x₂ ∉ B₂ := ⟨fun h ↦ h.2, fun h ↦ ⟨hx₂, h⟩⟩
        exact hnotB.trans (hxBmem.not.trans hnotB₂.symm)
      · exact ⟨fun h ↦ absurd (hx.mp (hA₁ h)) hx₂, fun h ↦ absurd h.1 hx₂⟩
    have hKA₂ : (K : ℕ∞) ≤ A₂.encard := by
      have hsum₂ : (b : ℕ∞) + A₂.encard = C₂.encard :=
        hB₂card ▸ hdiff₂ ▸ Set.encard_sdiff_add_encard_of_subset Set.sdiff_subset
      rw [← hsum₂, Nat.cast_add, add_comm] at hKbC₂
      exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top b)).mp hKbC₂
    refine ⟨A₂, Set.sdiff_subset, hxmem, by rw [min_eq_right hAK', min_eq_right hKA₂],
      by rw [hdiff₂, hb, hB₂card], Or.inr (hdiff₂ ▸ Set.finite_of_encard_eq_coe hB₂card)⟩
  · have hAK' : (K : ℕ∞) ≤ A₁.encard := le_of_not_gt hAK
    have hBK' : (K : ℕ∞) ≤ B₁.encard := le_of_not_gt hBK
    have h2KC₁ : ((2 * K : ℕ) : ℕ∞) ≤ C₁.encard := by
      rw [← hsum₁, two_mul, Nat.cast_add]
      exact add_le_add hBK' hAK'
    have h2KC₂ : ((2 * K : ℕ) : ℕ∞) ≤ C₂.encard := by
      have hmin₁ : ((2 * K : ℕ) : ℕ∞) ≤ min C₁.encard ((2 * K : ℕ) : ℕ∞) := le_min h2KC₁ le_rfl
      exact (hmin₁.trans_eq hcard).trans (min_le_left _ _)
    have hle : (if x₁ ∈ A₁ then (K : ℕ∞) else
        if x₂ ∈ C₂ then ((K + 1 : ℕ) : ℕ∞) else (K : ℕ∞)) ≤ C₂.encard := by
      refine le_trans ?_ h2KC₂
      split_ifs <;> exact Nat.cast_le.mpr (by omega)
    obtain ⟨A₂, hA₂C, hA₂card, hxmem⟩ := exists_subset_encard_eq_with_mem (x₁ ∈ A₁)
      (fun h ↦ hx.mp (hA₁ h)) (fun _ ↦ hK) hle
    have hKB₂ : (K : ℕ∞) ≤ (C₂ \ A₂).encard := by
      rw [← Set.encard_sdiff_add_encard_of_subset hA₂C, hA₂card, two_mul, Nat.cast_add] at h2KC₂
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top K)).mp h2KC₂
    refine ⟨A₂, hA₂C, hxmem, by rw [min_eq_right hAK', min_eq_right hA₂card.ge],
      by rw [min_eq_right hBK', min_eq_right hKB₂],
      Or.inl (Set.finite_of_encard_eq_coe hA₂card)⟩

private lemma atomType_update_insert_eq {A : Type u} [DecidableEq A] {F₀ : Finset A} {p : A}
    (hp : p ∉ F₀) (σ : ↥(insert p F₀) → Bool)
    (M : EpistemicModel.{u, w} A) (U : Set M.World) :
    {x : M.World | atomType (M.update p U) (insert p F₀) x = σ} =
      if σ ⟨p, Finset.mem_insert_self p F₀⟩ then
        U ∩ {x : M.World | atomType M F₀ x = fun q ↦ σ ⟨q.1, Finset.mem_insert_of_mem q.2⟩}
      else
        {x : M.World | atomType M F₀ x = fun q ↦ σ ⟨q.1, Finset.mem_insert_of_mem q.2⟩} \ U := by
  classical
  let τ : F₀ → Bool := fun q ↦ σ ⟨q.1, Finset.mem_insert_of_mem q.2⟩
  let b : Bool := σ ⟨p, Finset.mem_insert_self p F₀⟩
  have hiff : ∀ x : M.World, atomType (M.update p U) (insert p F₀) x = σ ↔
      (x ∈ U ↔ b = true) ∧ atomType M F₀ x = τ := fun x ↦ by
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · have hxp := congr_fun hx ⟨p, Finset.mem_insert_self p F₀⟩
        simp only [atomType, EpistemicModel.update_val_self] at hxp
        change x ∈ U ↔ σ ⟨p, Finset.mem_insert_self p F₀⟩ = true
        rw [← hxp, decide_eq_true_eq]
        exact Iff.rfl
      · funext ⟨q, hq⟩
        have hqp : q ≠ p := fun e ↦ hp (e ▸ hq)
        have hxq := congr_fun hx ⟨q, Finset.mem_insert_of_mem hq⟩
        simp only [atomType, EpistemicModel.update_val_of_ne _ _ hqp] at hxq
        exact hxq
    · rintro ⟨hxb, hxτ⟩
      funext ⟨q, hq⟩
      rcases Finset.mem_insert.mp hq with rfl | hqF
      · simp only [atomType, EpistemicModel.update_val_self]
        have hxb' : x ∈ U ↔ σ ⟨q, hq⟩ = true := hxb
        cases hb : σ ⟨q, hq⟩
        · simp only [hb, Bool.false_eq_true, iff_false] at hxb'
          exact decide_eq_false hxb'
        · simp only [hb, iff_true] at hxb'
          exact decide_eq_true hxb'
      · have hqp : q ≠ p := fun e ↦ hp (e ▸ hqF)
        have hxτq := congr_fun hxτ ⟨q, hqF⟩
        simp only [atomType, EpistemicModel.update_val_of_ne _ _ hqp]
        exact hxτq
  ext x
  simp only [Set.mem_ofPred_eq]
  change atomType (M.update p U) (insert p F₀) x = σ ↔
    x ∈ (if b then U ∩ {x | atomType M F₀ x = τ} else {x | atomType M F₀ x = τ} \ U)
  cases hb : b
  · simp [hiff x, hb, and_comm]
  · simp [hiff x, hb]

/-- **Fine (1970) bounded-splitting lemma**: given `p ∉ F₀`, `K ≥ 1`, and a bounded equivalence
`Similar F₀ (2 * K) M_src M_dst x_src x_dst`, any subset `U_src` in `M_src` can be transferred to
a subset `U_dst` in `M_dst` preserving `Similar (insert p F₀) K` such that on every
`F₀`-atom-type class `C_dst τ`, either `U_dst ∩ C_dst τ` or `C_dst τ \ U_dst` is a `Finset`. -/
theorem exists_split_of_similar {A : Type u} [DecidableEq A] {F₀ : Finset A} {p : A}
    (hp : p ∉ F₀) {K : ℕ} (hK : 1 ≤ K)
    {M_src : EpistemicModel.{u, w₁} A} {M_dst : EpistemicModel.{u, w₂} A}
    {x_src : M_src.World} {x_dst : M_dst.World}
    (hsim : Similar F₀ (2 * K) M_src M_dst x_src x_dst) (U_src : Set M_src.World) :
    ∃ U_dst : Set M_dst.World,
      Similar (insert p F₀) K (M_src.update p U_src) (M_dst.update p U_dst) x_src x_dst ∧
      ∀ τ : F₀ → Bool,
        (∃ S : Finset M_dst.World,
          U_dst ∩ {y : M_dst.World | atomType M_dst F₀ y = τ} = S) ∨
        (∃ S : Finset M_dst.World,
          {y : M_dst.World | atomType M_dst F₀ y = τ} \ U_dst = S) := by
  classical
  let C_src (τ : F₀ → Bool) : Set M_src.World := {x : M_src.World | atomType M_src F₀ x = τ}
  let C_dst (τ : F₀ → Bool) : Set M_dst.World := {y : M_dst.World | atomType M_dst F₀ y = τ}
  have hmem_iff : ∀ τ : F₀ → Bool, x_src ∈ C_src τ ↔ x_dst ∈ C_dst τ := fun τ ↦ by
    have heq : atomType M_src F₀ x_src = atomType M_dst F₀ x_dst := atomType_eq_iff.mpr hsim.1
    simp only [C_src, C_dst, Set.mem_ofPred_eq, heq]
  have hchoice : ∀ τ : F₀ → Bool, ∃ U_τ : Set M_dst.World,
      U_τ ⊆ C_dst τ ∧ (x_src ∈ U_src ∩ C_src τ ↔ x_dst ∈ U_τ) ∧
      min (U_src ∩ C_src τ).encard (K : ℕ∞) = min U_τ.encard (K : ℕ∞) ∧
      min (C_src τ \ (U_src ∩ C_src τ)).encard (K : ℕ∞) =
        min (C_dst τ \ U_τ).encard (K : ℕ∞) ∧
      (U_τ.Finite ∨ (C_dst τ \ U_τ).Finite) := fun τ ↦
    class_split_aux (Set.inter_subset_right) hK (hsim.2 τ) (hmem_iff τ)
  let U_τ (τ : F₀ → Bool) : Set M_dst.World := (hchoice τ).choose
  let U_dst : Set M_dst.World := ⋃ τ : F₀ → Bool, U_τ τ
  have hU_inter : ∀ τ : F₀ → Bool, U_dst ∩ C_dst τ = U_τ τ := fun τ ↦ by
    ext y
    constructor
    · rintro ⟨hyU, hyC⟩
      obtain ⟨τ', hyτ'⟩ := Set.mem_iUnion.mp hyU
      have hτ' : τ' = atomType M_dst F₀ y := ((hchoice τ').choose_spec.1 hyτ').symm
      have hτ : atomType M_dst F₀ y = τ := hyC
      rw [hτ', hτ] at hyτ'
      exact hyτ'
    · intro hy
      exact ⟨Set.mem_iUnion.mpr ⟨τ, hy⟩, (hchoice τ).choose_spec.1 hy⟩
  have hU_diff : ∀ τ : F₀ → Bool, C_dst τ \ U_dst = C_dst τ \ U_τ τ := fun τ ↦ by
    ext y
    simp only [Set.mem_sdiff]
    refine ⟨fun ⟨hyC, hyU⟩ ↦ ⟨hyC, fun h ↦ hyU ((Set.ext_iff.mp (hU_inter τ).symm y).mp h).1⟩,
      fun ⟨hyC, hyU⟩ ↦ ⟨hyC, fun h ↦ hyU ((Set.ext_iff.mp (hU_inter τ) y).mp ⟨h, hyC⟩)⟩⟩
  refine ⟨U_dst, ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqF
    · simp only [EpistemicModel.update_val_self]
      let τ₀ := atomType M_src F₀ x_src
      have hx_src : x_src ∈ C_src τ₀ := rfl
      have hx_dst : x_dst ∈ C_dst τ₀ := (hmem_iff τ₀).mp hx_src
      have hx_iff := (hchoice τ₀).choose_spec.2.1
      change x_src ∈ U_src ↔ x_dst ∈ U_dst
      constructor
      · intro h
        exact Set.mem_iUnion.mpr ⟨τ₀, hx_iff.mp ⟨h, hx_src⟩⟩
      · intro h
        have hy : x_dst ∈ U_dst ∩ C_dst τ₀ := ⟨h, hx_dst⟩
        rw [hU_inter τ₀] at hy
        exact (hx_iff.mpr hy).1
    · have hqp : q ≠ p := fun e ↦ hp (e ▸ hqF)
      rw [EpistemicModel.update_val_of_ne _ _ hqp, EpistemicModel.update_val_of_ne _ _ hqp]
      exact hsim.1 q hqF
  · intro σ
    let τ : F₀ → Bool := fun q ↦ σ ⟨q.1, Finset.mem_insert_of_mem q.2⟩
    change min (Set.encard {x : M_src.World | atomType (M_src.update p U_src) (insert p F₀) x = σ})
        (K : ℕ∞) =
      min (Set.encard {y : M_dst.World | atomType (M_dst.update p U_dst) (insert p F₀) y = σ})
        (K : ℕ∞)
    rw [atomType_update_insert_eq hp σ M_src U_src, atomType_update_insert_eq hp σ M_dst U_dst]
    cases σ ⟨p, Finset.mem_insert_self p F₀⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiff_src : C_src τ \ (U_src ∩ C_src τ) = C_src τ \ U_src := by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
      have hc : min (C_src τ \ (U_src ∩ C_src τ)).encard (K : ℕ∞) =
          min (C_dst τ \ U_τ τ).encard (K : ℕ∞) := (hchoice τ).choose_spec.2.2.2.1
      rw [hdiff_src, ← hU_diff τ] at hc
      exact hc
    · simp only [↓reduceIte]
      have hc : min (U_src ∩ C_src τ).encard (K : ℕ∞) = min (U_τ τ).encard (K : ℕ∞) :=
        (hchoice τ).choose_spec.2.2.1
      rw [← hU_inter τ] at hc
      exact hc
  · intro τ
    rcases (hchoice τ).choose_spec.2.2.2.2 with hfin | hfin
    · left; refine ⟨hfin.toFinset, ?_⟩
      rw [hU_inter τ, Set.Finite.coe_toFinset]
    · right; refine ⟨hfin.toFinset, ?_⟩
      rw [hU_diff τ, Set.Finite.coe_toFinset]

private lemma mem_of_isAtomicBoolDomain_of_class_finite {A : Type u}
    {M : EpistemicModel.{u, w} A} {D : Set (Set M.World)} (hD : IsAtomicBoolDomain D)
    {F₀ : Finset A} (hval : ∀ q ∈ F₀, M.val q ∈ D) {U : Set M.World}
    (hfin : ∀ τ : F₀ → Bool,
      (∃ S : Finset M.World, U ∩ {y : M.World | atomType M F₀ y = τ} = S) ∨
      (∃ S : Finset M.World, {y : M.World | atomType M F₀ y = τ} \ U = S)) :
    U ∈ D := by
  classical
  have hclass : ∀ τ : F₀ → Bool, {y : M.World | atomType M F₀ y = τ} ∈ D := by
    intro τ
    have heq : {y : M.World | atomType M F₀ y = τ} =
        ⋂ q ∈ F₀.attach, if τ q = true then M.val q.1 else (M.val q.1)ᶜ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_attach, forall_true_left]
      constructor
      · intro hy q
        have hq := congr_fun hy q
        cases hτq : τ q
        · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff]
          rw [atomType, hτq, decide_eq_false_iff_not] at hq
          exact hq
        · simp only [↓reduceIte]
          rw [atomType, hτq, decide_eq_true_eq] at hq
          exact hq
      · intro hy
        funext q
        have hq := hy q
        cases hτq : τ q
        · simp only [hτq, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hq
          rw [atomType]
          exact decide_eq_false hq
        · simp only [hτq, ↓reduceIte] at hq
          rw [atomType]
          exact decide_eq_true hq
    rw [heq]
    refine hD.biInter_finset_mem F₀.attach fun q _ ↦ ?_
    cases τ q
    · exact hD.compl_mem _ (hval q.1 q.2)
    · exact hval q.1 q.2
  have hpiece : ∀ τ : F₀ → Bool, U ∩ {y : M.World | atomType M F₀ y = τ} ∈ D := by
    intro τ
    rcases hfin τ with ⟨S, hS⟩ | ⟨S, hS⟩
    · exact hS ▸ hD.finset_mem S
    · have heq : U ∩ {y : M.World | atomType M F₀ y = τ} =
          {y : M.World | atomType M F₀ y = τ} \ (S : Set M.World) := by
        rw [← hS]
        ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff, not_and, not_not]; tauto
      exact heq ▸ hD.sdiff_mem (hclass τ) (hD.finset_mem S)
  have hunion : U = ⋃ τ ∈ (Finset.univ : Finset (F₀ → Bool)),
      (U ∩ {y : M.World | atomType M F₀ y = τ}) := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨atomType M F₀ y, trivial, hy, rfl⟩, fun ⟨_, _, hy, _⟩ ↦ hy⟩
  rw [hunion]
  exact hD.finset_biUnion_mem Finset.univ fun τ _ ↦ hpiece τ

private lemma exists_world_of_similar_atomType {A : Type u} {F : Finset A} {m : ℕ}
    {M₁ : EpistemicModel.{u, w₁} A} {M₂ : EpistemicModel.{u, w₂} A}
    (hsim2 : ∀ τ : F → Bool,
      min (Set.encard {x : M₁.World | atomType M₁ F x = τ}) ((2 ^ m : ℕ) : ℕ∞) =
        min (Set.encard {y : M₂.World | atomType M₂ F y = τ}) ((2 ^ m : ℕ) : ℕ∞))
    (v₁ : M₁.World) :
    ∃ v₂ : M₂.World, atomType M₁ F v₁ = atomType M₂ F v₂ := by
  let τ := atomType M₁ F v₁
  have hpos₁ : (1 : ℕ∞) ≤ Set.encard {x : M₁.World | atomType M₁ F x = τ} :=
    Set.one_le_encard_iff_nonempty.mpr ⟨v₁, rfl⟩
  have hpow : (1 : ℕ∞) ≤ ((2 ^ m : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.one_le_pow m 2 (by omega))
  have hmin : (1 : ℕ∞) ≤ min (Set.encard {y : M₂.World | atomType M₂ F y = τ}) ((2 ^ m : ℕ) : ℕ∞) :=
    (le_min hpos₁ hpow).trans_eq (hsim2 τ)
  obtain ⟨v₂, hv₂⟩ := Set.one_le_encard_iff_nonempty.mp (hmin.trans (min_le_left _ _))
  exact ⟨v₂, hv₂.symm⟩

private lemma satisfiesD_iff_satisfies_of_similar_step {A : Type u} [DecidableEq A]
    {W₁ : Type w₁} [Nonempty W₁] {D : Set (Set W₁)} (hD : IsAtomicBoolDomain D)
    {W₂ : Type w₂} [Nonempty W₂] (m : ℕ)
    (ih_m : ∀ {F : Finset A} {val₁ : A → Set W₁} {val₂ : A → Set W₂}
      {ψ : PALKhPiFormula A} {x₁ : W₁} {x₂ : W₂},
      ψ.IsELPi → ψ.qDepth + 1 ≤ m → ψ.freeVarsFinset ⊆ F → (∀ p ∈ F, val₁ p ∈ D) →
      Similar F (2 ^ (m - 1)) ⟨W₁, val₁⟩ ⟨W₂, val₂⟩ x₁ x₂ →
      (ψ.SatisfiesD ⟨W₁, val₁⟩ D x₁ ↔ ψ.Satisfies ⟨W₂, val₂⟩ x₂)) :
    ∀ {F : Finset A} {val₁ : A → Set W₁} {val₂ : A → Set W₂}
      (φ : PALKhPiFormula A) (x₁ : W₁) (x₂ : W₂),
      φ.IsELPi → φ.qDepth ≤ m → φ.freeVarsFinset ⊆ F → (∀ p ∈ F, val₁ p ∈ D) →
      Similar F (2 ^ m) ⟨W₁, val₁⟩ ⟨W₂, val₂⟩ x₁ x₂ →
      (φ.SatisfiesD ⟨W₁, val₁⟩ D x₁ ↔ φ.Satisfies ⟨W₂, val₂⟩ x₂) := by
  intro F val₁ val₂ φ
  induction φ with
  | var p =>
    intro x₁ x₂ _ _ hF _ hsim
    exact hsim.1 p (hF (Finset.mem_singleton_self p))
  | bot => intro _ _ _ _ _ _ _; rfl
  | and _ _ ih₁ ih₂ =>
    intro x₁ x₂ hEL hq hF hval hsim
    simp only [PALKhPiFormula.freeVarsFinset_and, Finset.union_subset_iff,
      PALKhPiFormula.qDepth_and, max_le_iff] at hF hq
    exact and_congr
      (ih₁ x₁ x₂ ⟨hEL.1.1, hEL.2.1⟩ hq.1 hF.1 hval hsim)
      (ih₂ x₁ x₂ ⟨hEL.1.2, hEL.2.2⟩ hq.2 hF.2 hval hsim)
  | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    intro x₁ x₂ hEL hq hF hval hsim
    simp only [PALKhPiFormula.freeVarsFinset_or, PALKhPiFormula.freeVarsFinset_tensor,
      Finset.union_subset_iff, PALKhPiFormula.qDepth_or, PALKhPiFormula.qDepth_tensor,
      max_le_iff] at hF hq
    exact or_congr
      (ih₁ x₁ x₂ ⟨hEL.1.1, hEL.2.1⟩ hq.1 hF.1 hval hsim)
      (ih₂ x₁ x₂ ⟨hEL.1.2, hEL.2.2⟩ hq.2 hF.2 hval hsim)
  | imp _ _ ih₁ ih₂ =>
    intro x₁ x₂ hEL hq hF hval hsim
    simp only [PALKhPiFormula.freeVarsFinset_imp, Finset.union_subset_iff,
      PALKhPiFormula.qDepth_imp, max_le_iff] at hF hq
    exact imp_congr
      (ih₁ x₁ x₂ ⟨hEL.1.1, hEL.2.1⟩ hq.1 hF.1 hval hsim)
      (ih₂ x₁ x₂ ⟨hEL.1.2, hEL.2.2⟩ hq.2 hF.2 hval hsim)
  | k _ ih =>
    intro x₁ x₂ hEL hq hF hval hsim
    simp only [PALKhPiFormula.satisfiesD_k, PALKhPiFormula.satisfies_k]
    constructor
    · intro h v₂
      obtain ⟨v₁, hv⟩ := exists_world_of_similar_atomType hsim.symm.2 v₂
      have hsim' : Similar F (2 ^ m) ⟨W₁, val₁⟩ ⟨W₂, val₂⟩ v₁ v₂ :=
        ⟨atomType_eq_iff.mp hv.symm, hsim.2⟩
      exact (ih v₁ v₂ hEL hq hF hval hsim').mp (h v₁)
    · intro h v₁
      obtain ⟨v₂, hv⟩ := exists_world_of_similar_atomType hsim.2 v₁
      have hsim' : Similar F (2 ^ m) ⟨W₁, val₁⟩ ⟨W₂, val₂⟩ v₁ v₂ :=
        ⟨atomType_eq_iff.mp hv, hsim.2⟩
      exact (ih v₁ v₂ hEL hq hF hval hsim').mpr (h v₂)
  | kh _ => intro _ _ hEL; exact hEL.1.elim
  | announce _ _ => intro _ _ hEL; exact hEL.2.elim
  | all p ψ _ =>
    intro x₁ x₂ hEL hq hF hval hsim
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp at hq
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    simp only [PALKhPiFormula.qDepth_all] at hq
    let F₀ := F.erase p
    have hpF₀ : p ∉ F₀ := Finset.notMem_erase p F
    have hF' : ψ.freeVarsFinset ⊆ insert p F₀ := by
      intro q hqψ
      by_cases hqp : q = p
      · exact hqp ▸ Finset.mem_insert_self p F₀
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hqp, hF (Finset.mem_erase.mpr ⟨hqp, hqψ⟩)⟩)
    have hpow : 1 ≤ 2 ^ m' := Nat.one_le_pow m' 2 (by omega)
    have hsim₀ : Similar F₀ (2 * 2 ^ m') ⟨W₁, val₁⟩ ⟨W₂, val₂⟩ x₁ x₂ := by
      have hs := hsim.erase p
      rwa [pow_succ'] at hs
    have hval₀ : ∀ q ∈ F₀, val₁ q ∈ D := fun q hq₀ ↦ hval q (Finset.mem_of_mem_erase hq₀)
    simp only [PALKhPiFormula.satisfiesD_all, PALKhPiFormula.satisfies_all]
    constructor
    · intro h₁ U₂
      obtain ⟨U₁, hsim₁, hfin⟩ := exists_split_of_similar hpF₀ hpow hsim₀.symm U₂
      have hU₁ : U₁ ∈ D := mem_of_isAtomicBoolDomain_of_class_finite hD hval₀ hfin
      have hval₁ : ∀ q ∈ insert p F₀,
          ((⟨W₁, val₁⟩ : EpistemicModel.{u, w₁} A).update p U₁).val q ∈ D := fun q hqins ↦ by
        rcases Finset.mem_insert.mp hqins with rfl | hqF₀
        · simpa using hU₁
        · have hqp : q ≠ p := fun e ↦ hpF₀ (e ▸ hqF₀)
          rw [EpistemicModel.update_val_of_ne _ _ hqp]
          exact hval₀ q hqF₀
      exact (ih_m (ψ := ψ) hEL hq hF' hval₁ hsim₁.symm).mp (h₁ U₁ hU₁)
    · intro h₂ U₁ hU₁
      obtain ⟨U₂, hsim₁, _⟩ := exists_split_of_similar hpF₀ hpow hsim₀ U₁
      have hval₁ : ∀ q ∈ insert p F₀,
          ((⟨W₁, val₁⟩ : EpistemicModel.{u, w₁} A).update p U₁).val q ∈ D := fun q hqins ↦ by
        rcases Finset.mem_insert.mp hqins with rfl | hqF₀
        · simpa using hU₁
        · have hqp : q ≠ p := fun e ↦ hpF₀ (e ▸ hqF₀)
          rw [EpistemicModel.update_val_of_ne _ _ hqp]
          exact hval₀ q hqF₀
      exact (ih_m (ψ := ψ) hEL hq hF' hval₁ hsim₁).mpr (h₂ U₂)

private lemma satisfiesD_iff_satisfies_of_similar_aux {A : Type u} [DecidableEq A]
    {W₁ : Type w₁} [Nonempty W₁] {D : Set (Set W₁)} (hD : IsAtomicBoolDomain D)
    {W₂ : Type w₂} [Nonempty W₂] (m : ℕ) :
    ∀ {F : Finset A} {val₁ : A → Set W₁} {val₂ : A → Set W₂}
      {φ : PALKhPiFormula A} {x₁ : W₁} {x₂ : W₂},
      φ.IsELPi → φ.qDepth ≤ m → φ.freeVarsFinset ⊆ F → (∀ p ∈ F, val₁ p ∈ D) →
      Similar F (2 ^ m) ⟨W₁, val₁⟩ ⟨W₂, val₂⟩ x₁ x₂ →
      (φ.SatisfiesD ⟨W₁, val₁⟩ D x₁ ↔ φ.Satisfies ⟨W₂, val₂⟩ x₂) := by
  induction m with
  | zero =>
    intro F val₁ val₂ φ x₁ x₂ hEL hq hF hval hsim
    exact satisfiesD_iff_satisfies_of_similar_step hD 0 (fun _ hq' _ _ _ ↦ by omega)
      φ x₁ x₂ hEL hq hF hval hsim
  | succ m ih_m =>
    intro F val₁ val₂ φ x₁ x₂
    exact satisfiesD_iff_satisfies_of_similar_step hD (m + 1)
      (fun hEL hq hF hval hsim ↦ ih_m hEL (by omega) hF hval hsim) φ x₁ x₂

/-- Fine's (1970) bounded-equivalence invariance theorem for $\mathbf{EL\Pi}$-formulas comparing
general-model satisfaction `SatisfiesD` over an atomic Boolean domain `D` with full satisfaction
`Satisfies`. -/
theorem satisfiesD_iff_satisfies_of_similar {A : Type u} [DecidableEq A]
    {M₁ : EpistemicModel.{u, w₁} A} {D : Set (Set M₁.World)} (hD : IsAtomicBoolDomain D)
    {M₂ : EpistemicModel.{u, w₂} A} {m : ℕ} {F : Finset A} {φ : PALKhPiFormula A}
    (hEL : φ.IsELPi) (hq : φ.qDepth ≤ m) (hF : φ.freeVarsFinset ⊆ F)
    (hval : ∀ p ∈ F, M₁.val p ∈ D)
    {x₁ : M₁.World} {x₂ : M₂.World} (hsim : Similar F (2 ^ m) M₁ M₂ x₁ x₂) :
    φ.SatisfiesD M₁ D x₁ ↔ φ.Satisfies M₂ x₂ :=
  satisfiesD_iff_satisfies_of_similar_aux hD m hEL hq hF hval hsim

/-- **Atomic Boolean Domain Reduction**: over any atomic Boolean domain `D` containing all atom
valuations of `M`, general-model satisfaction `SatisfiesD` of any $\mathbf{EL\Pi}$-formula
coincides with full satisfaction `Satisfies`. -/
theorem satisfiesD_iff_satisfies_of_isAtomicBoolDomain {A : Type u}
    {M : EpistemicModel.{u, w} A} {D : Set (Set M.World)} (hD : IsAtomicBoolDomain D)
    (hval : ∀ p, M.val p ∈ D) {φ : PALKhPiFormula A} (hEL : φ.IsELPi) (w : M.World) :
    φ.SatisfiesD M D w ↔ φ.Satisfies M w := by
  classical
  exact satisfiesD_iff_satisfies_of_similar hD hEL le_rfl Set.Subset.rfl
    (fun p _ ↦ hval p) (Similar.refl φ.freeVarsFinset (2 ^ φ.qDepth) M w)

end BoundedEquivalence

/-! ### Completeness of $\mathsf{S5\Pi^+}$, $\mathsf{S5KhPAL\Pi^+}$, and $\mathbf{InqL}^\otimes$ -/

section Completeness

private lemma satisfies_mapVar_of_injective_aux {A : Type u} {P : Type*}
    {W₀ : Type 0} [Nonempty W₀] {W : Type w} [Nonempty W]
    {f : A → P} (hf : Function.Injective f) (g : W₀ ≃ W) :
    ∀ {φ : PALKhPiFormula A}, φ.IsELPi → ∀ {val₀ : A → Set W₀} {val : P → Set W},
      (∀ a : A, ∀ v₀ : W₀, g v₀ ∈ val (f a) ↔ v₀ ∈ val₀ a) → ∀ (v₀ : W₀),
      (φ.mapVar f).Satisfies ⟨W, val⟩ (g v₀) ↔ φ.Satisfies ⟨W₀, val₀⟩ v₀ := by
  intro φ hEL
  induction φ with
  | var a => intro val₀ val hagree v₀; exact hagree a v₀
  | bot => intro _ _ _ _; rfl
  | and _ _ ih₁ ih₂ =>
    intro val₀ val hagree v₀
    exact and_congr
      (ih₁ ⟨hEL.1.1, hEL.2.1⟩ hagree v₀) (ih₂ ⟨hEL.1.2, hEL.2.2⟩ hagree v₀)
  | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    intro val₀ val hagree v₀
    exact or_congr
      (ih₁ ⟨hEL.1.1, hEL.2.1⟩ hagree v₀) (ih₂ ⟨hEL.1.2, hEL.2.2⟩ hagree v₀)
  | imp _ _ ih₁ ih₂ =>
    intro val₀ val hagree v₀
    exact imp_congr
      (ih₁ ⟨hEL.1.1, hEL.2.1⟩ hagree v₀) (ih₂ ⟨hEL.1.2, hEL.2.2⟩ hagree v₀)
  | k _ ih =>
    intro val₀ val hagree _
    exact (g.forall_congr fun v₀ ↦ (ih hEL hagree v₀).symm).symm
  | kh _ => exact hEL.1.elim
  | announce _ _ => exact hEL.2.elim
  | all q _ ih =>
    intro val₀ val hagree v₀
    simp only [PALKhPiFormula.mapVar_all, PALKhPiFormula.satisfies_all]
    constructor
    · intro h U₀
      let M₀ : EpistemicModel.{u, 0} A := ⟨W₀, val₀⟩
      let M : EpistemicModel.{_, w} P := ⟨W, val⟩
      have hU := ih hEL (val₀ := (M₀.update q U₀).val) (val := (M.update (f q) (g.symm ⁻¹' U₀)).val)
        (fun a v ↦ by
          by_cases haq : a = q
          · subst haq
            change g v ∈ (M.update (f a) (g.symm ⁻¹' U₀)).val (f a) ↔
              v ∈ (M₀.update a U₀).val a
            rw [EpistemicModel.update_val_self, EpistemicModel.update_val_self]
            change g v ∈ g.symm ⁻¹' U₀ ↔ v ∈ U₀
            simp
          · have hfa : f a ≠ f q := hf.ne haq
            change g v ∈ (M.update (f q) (g.symm ⁻¹' U₀)).val (f a) ↔
              v ∈ (M₀.update q U₀).val a
            rw [EpistemicModel.update_val_of_ne _ _ hfa, EpistemicModel.update_val_of_ne _ _ haq]
            exact hagree a v) v₀
      exact hU.mp (h (g.symm ⁻¹' U₀))
    · intro h U
      let M₀ : EpistemicModel.{u, 0} A := ⟨W₀, val₀⟩
      let M : EpistemicModel.{_, w} P := ⟨W, val⟩
      have hU := ih hEL (val₀ := (M₀.update q (g ⁻¹' U)).val) (val := (M.update (f q) U).val)
        (fun a v ↦ by
          by_cases haq : a = q
          · subst haq
            change g v ∈ (M.update (f a) U).val (f a) ↔ v ∈ (M₀.update a (g ⁻¹' U)).val a
            rw [EpistemicModel.update_val_self, EpistemicModel.update_val_self]
            rfl
          · have hfa : f a ≠ f q := hf.ne haq
            change g v ∈ (M.update (f q) U).val (f a) ↔ v ∈ (M₀.update q (g ⁻¹' U)).val a
            rw [EpistemicModel.update_val_of_ne _ _ hfa, EpistemicModel.update_val_of_ne _ _ haq]
            exact hagree a v) v₀
      exact hU.mpr (h (g ⁻¹' U))

/-- **Theorem (`prop.s5+`)**: Completeness of $\mathsf{S5\Pi^+}$ over all epistemic models
(assuming an infinite propositional atom vocabulary `P`). -/
theorem S5PiProvable.complete {P : Type u} [Infinite P] {φ : PALKhPiFormula P}
    (hEL : φ.IsELPi) (hv : φ.Valid.{u, w}) : S5PiProvable P φ := by
  classical
  by_contra hnp
  have : Infinite (SmallAtom φ) := Infinite.of_injective Sum.inr Sum.inr_injective
  let φ₀ := pullbackFormula φ
  have hEL₀ : φ₀.IsELPi := pullbackFormula_isELPi hEL
  have hnp₀ : ¬ S5PiProvable (SmallAtom φ) φ₀ := not_s5PiProvable_pullbackFormula hnp
  obtain ⟨M₀, D₀, w₀, hD₀, hval₀, hnsatD⟩ := exists_generalCountermodel hEL₀ hnp₀
  have hnsat₀ : ¬ φ₀.Satisfies M₀ w₀ :=
    fun h ↦ hnsatD ((satisfiesD_iff_satisfies_of_isAtomicBoolDomain hD₀ hval₀ hEL₀ w₀).mpr h)
  let e := smallAtomEmb φ
  let M : EpistemicModel.{u, w} P :=
    { World := ULift.{w} M₀.World
      nonempty := ⟨ULift.up w₀⟩
      val p := if h : ∃ a : SmallAtom φ, e a = p then ULift.up '' M₀.val h.choose else ∅ }
  let g : M₀.World ≃ ULift.{w} M₀.World :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hagree : ∀ (a : SmallAtom φ) (v₀ : M₀.World), g v₀ ∈ M.val (e a) ↔ v₀ ∈ M₀.val a := by
    intro a v₀
    have hex : ∃ a' : SmallAtom φ, e a' = e a := ⟨a, rfl⟩
    have hch : hex.choose = a := e.injective hex.choose_spec
    change ULift.up v₀ ∈ (if h : ∃ a', e a' = e a then ULift.up '' M₀.val h.choose else ∅) ↔
      v₀ ∈ M₀.val a
    rw [dite_eq_left_of_eq_true (eq_true hex), hch]
    exact ⟨fun ⟨v, hv', heq⟩ ↦ ULift.up_injective heq ▸ hv', fun hv' ↦ ⟨v₀, hv', rfl⟩⟩
  have hequiv := satisfies_mapVar_of_injective_aux e.injective g hEL₀ hagree w₀
  rw [show φ₀.mapVar e = φ from mapVar_smallAtomEmb_pullbackFormula φ] at hequiv
  exact hnsat₀ (hequiv.mp (hv M (ULift.up w₀)))

/-- Soundness and completeness of $\mathsf{S5\Pi^+}$ for $\mathbf{EL\Pi}$-formulas over infinite
atom vocabularies. -/
theorem S5PiProvable.sound_and_complete {P : Type u} [Infinite P] (φ : PALKhPiFormula P)
    (hEL : φ.IsELPi) : S5PiProvable P φ ↔ φ.Valid.{u, w} :=
  ⟨fun h ↦ h.valid, fun hv ↦ S5PiProvable.complete hEL hv⟩

/-- **Theorem (`thm.comppalkhpi`)**: Completeness of $\mathsf{S5KhPAL\Pi^+}$ over all epistemic
models (assuming an infinite propositional atom vocabulary `P`). -/
theorem SKhPALPiProvable.complete {P : Type u} [Infinite P] {φ : PALKhPiFormula P}
    (hv : φ.Valid.{u, w}) : SKhPALPiProvable P φ := by
  obtain ⟨φ', hEL, hbi⟩ := SKhPALPiProvable.reduceToELPi φ
  have hv' : φ'.Valid.{u, w} := fun M x ↦
    ((PALKhPiFormula.satisfies_biimp M x φ φ').mp (hbi.valid M x)).mp (hv M x)
  have hs5 : S5PiProvable P φ' := S5PiProvable.complete hEL hv'
  have himp : SKhPALPiProvable P (φ'.imp φ) :=
    .mp hbi (.taut fun b ↦ by
      simp only [PALKhPiFormula.biimp_def, PALKhPiFormula.evalProp_imp,
        PALKhPiFormula.evalProp_and]
      cases φ.evalProp b <;> cases φ'.evalProp b <;> rfl)
  exact .mp hs5.to_skhPALPi himp

/-- Soundness and completeness of $\mathsf{S5KhPAL\Pi^+}$ over all epistemic models (assuming an
infinite propositional atom vocabulary `P`). -/
theorem SKhPALPiProvable.sound_and_complete {P : Type u} [Infinite P] (φ : PALKhPiFormula P) :
    SKhPALPiProvable P φ ↔ φ.Valid.{u, w} :=
  ⟨fun h ↦ h.valid, fun hv ↦ SKhPALPiProvable.complete hv⟩

/-- A $\mathbf{PL}^\otimes$-formula is support-valid iff $\mathsf{Kh}\,\alpha$ is provable in
$\mathsf{S5KhPAL\Pi^+}$. -/
theorem supportValid_iff_skhPALPiProvable_kh {P : Type u} [Infinite P] (α : PLTensorFormula P) :
    α.SupportValid.{u, w} ↔ SKhPALPiProvable P (.kh α) := by
  have h : α.SupportValid.{u, w} ↔ (PALKhPiFormula.kh α).Valid.{u, w} := by
    have heq := Set.ext_iff.mp (PALKhPiFormula.inqLTensor_eq_khLogic.{u, w} (P := P)) α
    rwa [PLTensorFormula.mem_inqLTensor_iff, PALKhPiFormula.mem_khLogic_iff] at heq
  exact h.trans (SKhPALPiProvable.sound_and_complete (.kh α)).symm

/-- Over `ℕ`, membership in $\mathbf{InqL}^\otimes$ is equivalent to derivability of
$\mathsf{Kh}\,\alpha$ in $\mathsf{S5KhPAL\Pi^+}$. -/
theorem mem_inqLTensor_iff_skhPALPiProvable_kh (α : PLTensorFormula ℕ) :
    α ∈ PLTensorFormula.inqLTensor.{0, 0} ℕ ↔ SKhPALPiProvable ℕ (.kh α) :=
  (PLTensorFormula.mem_inqLTensor_iff).trans (supportValid_iff_skhPALPiProvable_kh α)

end Completeness

end Papers.arxiv_2203_13970

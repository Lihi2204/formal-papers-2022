module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.ExtendedHornFiniteElim
import Mathlib.Tactic.FinCases

/-!
# Theorem 4 and Corollary 8: `SO-EHORN^r ≡ Π¹₁` and `Π²₁` Collapse on Finite Structures

This module completes the finite-structure quantifier-elimination proof for `SO-EHORN^r`
(`revisedhorn.tex:1266-1322`):

* **Part 3C (Second Half)**: `spoTransBF`, `spoIrreflBF`, `elimExFormula`, and
  `elimExFormula_realize` encode the finite-structure SPO witness characterization of least fixed
  points (`mem_lfp_iff_exists_spo`) into a `Σ¹₁` formula positive in the monotone block `S`.
* **Part 3D**: `elimPrefix` and `elimPrefix_sound` eliminate arbitrary second-order quantifier
  prefixes over finite structures, yielding:
  * **Theorem 4 (`thm4_soEhornR_equiv_pi11_finite`)**: on finite structures, `SO-EHORN^r ≡ Π¹₁`.
  * **Corollary 8 (`cor8_soEhornR_collapses_pi21_finite`)**: on finite structures, `SO-EHORN^r`
    collapses to its `Π²₁` prefix fragment `Π²₁-EHORN^r`.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

/-! ### Part 3C (Second Half): Encoding the SPO Witness in `Σ¹₁` -/

section ElimExEncode

private lemma append_elim0 {n : ℕ} {M : Type w} (y : Fin n → M) (i : Fin (0 + n)) :
    Fin.append Fin.elim0 y i = y (Fin.cast (Nat.zero_add n) i) := by
  conv_lhs => rw [show i = Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i) from Fin.ext (by simp)]
  exact Fin.append_right Fin.elim0 y (Fin.cast (Nat.zero_add n) i)

private lemma mem_appInterp3_cast' {nU nM nE : ℕ} {arU : Fin nU → ℕ} {arM : Fin nM → ℕ}
    {arE : Fin nE → ℕ} {M : Type w} (U : RelInterp arU M) (S : RelInterp arM M)
    (E : RelInterp arE M) {i j : Fin (nU + nM + nE)} (hij : i = j)
    (f : Fin (appAr3 arU arM arE i) → M) :
    f ∈ appInterp3 U S E i ↔
      (fun k => f (Fin.cast (congrArg (appAr3 arU arM arE) hij).symm k)) ∈
        appInterp3 U S E j := by
  subst hij; rfl

private lemma mem_appInterp3_cons0 {nU nM nE a0 : ℕ} {arU : Fin nU → ℕ}
    {arM : Fin nM → ℕ} {arE : Fin nE → ℕ} {M : Type w}
    (U : RelInterp arU M) (T : Set (Fin a0 → M)) (S : RelInterp arM M) (E : RelInterp arE M)
    (xs : Fin (appAr3 arU (Fin.cons a0 arM) arE (idxM nU (nM + 1) nE 0)) → M) :
    xs ∈ appInterp3 U (consInterp T S) E (idxM nU (nM + 1) nE 0) ↔
      (fun j : Fin a0 => xs (Fin.cast (by rw [appAr3_idxM]; rfl) j)) ∈ T := by
  rw [mem_appInterp3_idxM]
  exact mem_consInterp_zero T S _

/-- First-order sentence expressing transitivity of the strict partial order relation `iLt`
on `a0`-tuples. -/
@[expose]
def spoTransBF {L : Language.{u, v}} {free nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (iLt : Fin nE) (a0 : ℕ) (hAr : arE iLt = a0 + a0) :
    (addRels L (appAr3 arU arM arE)).Formula (Fin free) :=
  bfAlls (a0 + a0 + a0)
    (let u : Fin a0 → (addRels L (appAr3 arU arM arE)).Term
        (Fin free ⊕ Fin (0 + (a0 + a0 + a0))) := fun j => Term.var (.inr ⟨j.val, by omega⟩)
     let v : Fin a0 → (addRels L (appAr3 arU arM arE)).Term
        (Fin free ⊕ Fin (0 + (a0 + a0 + a0))) := fun j => Term.var (.inr ⟨a0 + j.val, by omega⟩)
     let w : Fin a0 → (addRels L (appAr3 arU arM arE)).Term
        (Fin free ⊕ Fin (0 + (a0 + a0 + a0))) :=
       fun j => Term.var (.inr ⟨a0 + a0 + j.val, by omega⟩)
     let mkLt := fun x y => relE iLt (fun l => Fin.append x y (Fin.cast hAr l))
     (mkLt u v ⊓ mkLt v w).imp (mkLt u w))

/-- First-order sentence expressing irreflexivity of the strict partial order relation `iLt`
on `a0`-tuples. -/
@[expose]
def spoIrreflBF {L : Language.{u, v}} {free nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (iLt : Fin nE) (a0 : ℕ) (hAr : arE iLt = a0 + a0) :
    (addRels L (appAr3 arU arM arE)).Formula (Fin free) :=
  bfAlls a0
    (let u : Fin a0 → (addRels L (appAr3 arU arM arE)).Term (Fin free ⊕ Fin (0 + a0)) :=
       fun j => Term.var (.inr ⟨j.val, by omega⟩)
     ∼ (relE iLt (fun l => Fin.append u u (Fin.cast hAr l))))

private lemma spoTransBF_realize {L : Language.{u, v}} {free nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (iLt : Fin nE) (a0 : ℕ) (hAr : arE iLt = a0 + a0)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (E : RelInterp arE M) (a : Fin free → M) :
    @Formula.Realize (addRels L (appAr3 arU arM arE)) M (addRelsStruct M (appInterp3 U S E))
        (Fin free) (spoTransBF iLt a0 hAr) a ↔
      ∀ u v w : Fin a0 → M,
        Fin.append u v ∘ Fin.cast hAr ∈ E iLt →
        Fin.append v w ∘ Fin.cast hAr ∈ E iLt →
        Fin.append u w ∘ Fin.cast hAr ∈ E iLt := by
  let _ : (addRels L (appAr3 arU arM arE)).Structure M := addRelsStruct M (appInterp3 U S E)
  change @BoundedFormula.Realize (addRels L (appAr3 arU arM arE)) M
      (addRelsStruct M (appInterp3 U S E)) (Fin free) 0 (spoTransBF iLt a0 hAr) a Fin.elim0 ↔ _
  rw [spoTransBF, bfAlls_realize]
  constructor
  · intro h u v w huv hvw
    let y : Fin (a0 + a0 + a0) → M := Fin.append (Fin.append u v) w
    have hy := h y
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, relE_realize] at hy
    have h1 : (fun l => @Term.realize (addRels L (appAr3 arU arM arE)) M
        (addRelsStruct M (appInterp3 U S E)) _ (Sum.elim a (Fin.append Fin.elim0 y))
        (Fin.append (fun j : Fin a0 => Term.var (.inr ⟨j.val, by omega⟩))
          (fun j : Fin a0 => Term.var (.inr ⟨a0 + j.val, by omega⟩))
          (Fin.cast hAr l))) ∈ E iLt := by
      convert huv using 1; funext l
      simp only [Function.comp_apply]
      cases hm : Fin.cast hAr l using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Term.realize_var, Sum.elim_inr, append_elim0, y]
        rw [show (Fin.cast (Nat.zero_add _) ⟨j.val, _⟩ : Fin (a0 + a0 + a0)) =
            Fin.castAdd a0 (Fin.castAdd a0 j) from Fin.ext rfl,
          Fin.append_left, Fin.append_left]
      | right j =>
        simp only [Fin.append_right, Term.realize_var, Sum.elim_inr, append_elim0, y]
        rw [show (Fin.cast (Nat.zero_add _) ⟨a0 + j.val, _⟩ : Fin (a0 + a0 + a0)) =
            Fin.castAdd a0 (Fin.natAdd a0 j) from Fin.ext rfl,
          Fin.append_left, Fin.append_right]
    have h2 : (fun l => @Term.realize (addRels L (appAr3 arU arM arE)) M
        (addRelsStruct M (appInterp3 U S E)) _ (Sum.elim a (Fin.append Fin.elim0 y))
        (Fin.append (fun j : Fin a0 => Term.var (.inr ⟨a0 + j.val, by omega⟩))
          (fun j : Fin a0 => Term.var (.inr ⟨a0 + a0 + j.val, by omega⟩))
          (Fin.cast hAr l))) ∈ E iLt := by
      convert hvw using 1; funext l
      simp only [Function.comp_apply]
      cases hm : Fin.cast hAr l using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Term.realize_var, Sum.elim_inr, append_elim0, y]
        rw [show (Fin.cast (Nat.zero_add _) ⟨a0 + j.val, _⟩ : Fin (a0 + a0 + a0)) =
            Fin.castAdd a0 (Fin.natAdd a0 j) from Fin.ext rfl,
          Fin.append_left, Fin.append_right]
      | right j =>
        simp only [Fin.append_right, Term.realize_var, Sum.elim_inr, append_elim0, y]
        rw [show (Fin.cast (Nat.zero_add _) ⟨a0 + a0 + j.val, _⟩ : Fin (a0 + a0 + a0)) =
            Fin.natAdd (a0 + a0) j from Fin.ext rfl,
          Fin.append_right]
    have h3 := hy ⟨h1, h2⟩
    convert h3 using 1; funext l
    simp only [Function.comp_apply]
    cases hm : Fin.cast hAr l using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, Term.realize_var, Sum.elim_inr, append_elim0, y]
      rw [show (Fin.cast (Nat.zero_add _) ⟨j.val, _⟩ : Fin (a0 + a0 + a0)) =
          Fin.castAdd a0 (Fin.castAdd a0 j) from Fin.ext rfl,
        Fin.append_left, Fin.append_left]
    | right j =>
      simp only [Fin.append_right, Term.realize_var, Sum.elim_inr, append_elim0, y]
      rw [show (Fin.cast (Nat.zero_add _) ⟨a0 + a0 + j.val, _⟩ : Fin (a0 + a0 + a0)) =
          Fin.natAdd (a0 + a0) j from Fin.ext rfl,
        Fin.append_right]
  · intro h y
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, relE_realize]
    rintro ⟨h1, h2⟩
    let u : Fin a0 → M := fun j => y ⟨j.val, by omega⟩
    let v : Fin a0 → M := fun j => y ⟨a0 + j.val, by omega⟩
    let w : Fin a0 → M := fun j => y ⟨a0 + a0 + j.val, by omega⟩
    have h1' : Fin.append u v ∘ Fin.cast hAr ∈ E iLt := by
      convert h1 using 1; funext l
      simp only [Function.comp_apply]
      cases hm : Fin.cast hAr l using Fin.addCases with
      | left j => simp only [Fin.append_left, Term.realize_var, Sum.elim_inr, append_elim0, u]; rfl
      | right j =>
        simp only [Fin.append_right, Term.realize_var, Sum.elim_inr, append_elim0, v]; rfl
    have h2' : Fin.append v w ∘ Fin.cast hAr ∈ E iLt := by
      convert h2 using 1; funext l
      simp only [Function.comp_apply]
      cases hm : Fin.cast hAr l using Fin.addCases with
      | left j => simp only [Fin.append_left, Term.realize_var, Sum.elim_inr, append_elim0, v]; rfl
      | right j =>
        simp only [Fin.append_right, Term.realize_var, Sum.elim_inr, append_elim0, w]; rfl
    have h3 := h u v w h1' h2'
    convert h3 using 1; funext l
    simp only [Function.comp_apply]
    cases hm : Fin.cast hAr l using Fin.addCases with
    | left j => simp only [Fin.append_left, Term.realize_var, Sum.elim_inr, append_elim0, u]; rfl
    | right j => simp only [Fin.append_right, Term.realize_var, Sum.elim_inr, append_elim0, w]; rfl

private lemma spoIrreflBF_realize {L : Language.{u, v}} {free nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (iLt : Fin nE) (a0 : ℕ) (hAr : arE iLt = a0 + a0)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (E : RelInterp arE M) (a : Fin free → M) :
    @Formula.Realize (addRels L (appAr3 arU arM arE)) M (addRelsStruct M (appInterp3 U S E))
        (Fin free) (spoIrreflBF iLt a0 hAr) a ↔
      ∀ u : Fin a0 → M, Fin.append u u ∘ Fin.cast hAr ∉ E iLt := by
  let _ : (addRels L (appAr3 arU arM arE)).Structure M := addRelsStruct M (appInterp3 U S E)
  change @BoundedFormula.Realize (addRels L (appAr3 arU arM arE)) M
      (addRelsStruct M (appInterp3 U S E)) (Fin free) 0 (spoIrreflBF iLt a0 hAr) a Fin.elim0 ↔ _
  rw [spoIrreflBF, bfAlls_realize]
  refine forall_congr' fun u => ?_
  simp only [BoundedFormula.realize_not, relE_realize]
  refine not_congr (iff_of_eq (congrArg (· ∈ E iLt) ?_))
  funext l
  simp only [Function.comp_apply]
  cases hm : Fin.cast hAr l using Fin.addCases with
  | left j => simp only [Fin.append_left, Term.realize_var, Sum.elim_inr, append_elim0]; rfl
  | right j => simp only [Fin.append_right, Term.realize_var, Sum.elim_inr, append_elim0]; rfl

private lemma isPosBF_spoTransBF {L : Language.{u, v}} {free nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (iLt : Fin nE) (a0 : ℕ) (hAr : arE iLt = a0 + a0) :
    IsPosBF (posMid nU nM nE)
      (spoTransBF (L := L) (free := free) (arU := arU) (arM := arM) iLt a0 hAr) true := by
  refine isPosBF_bfAlls _ _ _ ?_
  simp only [isPosBF_imp, isPosBF_inf, Bool.not_true]
  exact ⟨⟨isPosBF_relE _ _ _, isPosBF_relE _ _ _⟩, isPosBF_relE _ _ _⟩

private lemma isPosBF_spoIrreflBF {L : Language.{u, v}} {free nU nM nE : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arE : Fin nE → ℕ}
    (iLt : Fin nE) (a0 : ℕ) (hAr : arE iLt = a0 + a0) :
    IsPosBF (posMid nU nM nE)
      (spoIrreflBF (L := L) (free := free) (arU := arU) (arM := arM) iLt a0 hAr) true := by
  refine isPosBF_bfAlls _ _ _ ?_
  rw [isPosBF_not]
  exact isPosBF_relE _ _ _

/-- Combines existential witness arities for the SPO elimination of a least fixed point:
index `0` is `T` (arity `a0`), index `1` is `<` (arity `a0 + a0`), followed by `ar₁` and
shifted copies of `ar₂`. -/
@[expose]
def combineExAr {m₁ m₂ : ℕ} (a0 : ℕ) (ar₁ : Fin m₁ → ℕ) (ar₂ : Fin m₂ → ℕ) :
    Fin (2 + m₁ + m₂) → ℕ :=
  fun i =>
    if h0 : i.val = 0 then a0
    else if h1 : i.val = 1 then a0 + a0
    else if h2 : i.val < 2 + m₁ then ar₁ ⟨i.val - 2, by omega⟩
    else ar₂ ⟨i.val - (2 + m₁), by omega⟩ + a0

/-- Existential witness index for the fixed-point relation `T` in `combineExAr`. -/
@[expose] def exIdxT (m₁ m₂ : ℕ) : Fin (2 + m₁ + m₂) := ⟨0, by omega⟩
/-- Existential witness index for the strict partial order `<` in `combineExAr`. -/
@[expose] def exIdxLt (m₁ m₂ : ℕ) : Fin (2 + m₁ + m₂) := ⟨1, by omega⟩
/-- Existential witness index for the `j`-th rest-clause witness in `combineExAr`. -/
@[expose] def exIdxRest (m₁ m₂ : ℕ) (j : Fin m₁) : Fin (2 + m₁ + m₂) := ⟨2 + j.val, by omega⟩
/-- Existential witness index for the `j`-th step-clause witness in `combineExAr`. -/
@[expose] def exIdxStep (m₁ m₂ : ℕ) (j : Fin m₂) : Fin (2 + m₁ + m₂) := ⟨2 + m₁ + j.val, by omega⟩

lemma combineExAr_T {m₁ m₂ : ℕ} (a0 : ℕ) (ar₁ : Fin m₁ → ℕ) (ar₂ : Fin m₂ → ℕ) :
    combineExAr a0 ar₁ ar₂ (exIdxT m₁ m₂) = a0 := by simp [combineExAr, exIdxT]

lemma combineExAr_Lt {m₁ m₂ : ℕ} (a0 : ℕ) (ar₁ : Fin m₁ → ℕ) (ar₂ : Fin m₂ → ℕ) :
    combineExAr a0 ar₁ ar₂ (exIdxLt m₁ m₂) = a0 + a0 := by simp [combineExAr, exIdxLt]

lemma combineExAr_Rest {m₁ m₂ : ℕ} (a0 : ℕ) (ar₁ : Fin m₁ → ℕ) (ar₂ : Fin m₂ → ℕ)
    (j : Fin m₁) : combineExAr a0 ar₁ ar₂ (exIdxRest m₁ m₂ j) = ar₁ j := by
  dsimp [combineExAr, exIdxRest]
  split_ifs with h0 h1 h2
  · omega
  · omega
  · congr 1; ext; simp
  · omega

lemma combineExAr_Step {m₁ m₂ : ℕ} (a0 : ℕ) (ar₁ : Fin m₁ → ℕ) (ar₂ : Fin m₂ → ℕ)
    (j : Fin m₂) : combineExAr a0 ar₁ ar₂ (exIdxStep m₁ m₂ j) = ar₂ j + a0 := by
  dsimp [combineExAr, exIdxStep]
  split_ifs with h0 h1 h2
  · omega
  · omega
  · omega
  · congr 2; ext; simp

/-- Substitutes relation symbols in the rest-clause positive `Σ¹₁` matrix `Ψ_rest` into the
combined existential signature `(T, <, E_rest, E_step)`. -/
@[expose]
def elimExSubRest {L : Language.{u, v}} {free nU nM m₁ m₂ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} (a0 : ℕ)
    (ar₁ : Fin m₁ → ℕ) (ar₂ : Fin m₂ → ℕ) {k : ℕ}
    (i : Fin (nU + (nM + 1) + m₁))
    (ts : Fin (appAr3 arU (Fin.cons a0 arM) ar₁ i) →
      (addRels L (appAr3 arU arM (combineExAr a0 ar₁ ar₂))).Term (Fin free ⊕ Fin k)) :
    (addRels L (appAr3 arU arM (combineExAr a0 ar₁ ar₂))).BoundedFormula (Fin free) k :=
  if hU : i.val < nU then
    let j' : Fin nU := ⟨i.val, hU⟩
    relU j' (fun l => ts (Fin.cast (by
      have h : i = idxU nU (nM + 1) m₁ j' := Fin.ext (by simp [idxU_val, j'])
      rw [h, appAr3_idxU]) l))
  else if hM : i.val < nU + (nM + 1) then
    if hM0 : i.val = nU then
      relE (exIdxT m₁ m₂) (fun l => ts (Fin.cast (by
        have h : i = idxM nU (nM + 1) m₁ 0 := Fin.ext (by simp [idxM_val, hM0])
        rw [h, appAr3_idxM, combineExAr_T]; rfl) l))
    else
      let j' : Fin nM := ⟨i.val - (nU + 1), by omega⟩
      relM j' (fun l => ts (Fin.cast (by
        have h : i = idxM nU (nM + 1) m₁ j'.succ := Fin.ext (by simp [idxM_val, j']; omega)
        rw [h, appAr3_idxM]; rfl) l))
  else
    let j' : Fin m₁ := ⟨i.val - (nU + (nM + 1)), by omega⟩
    relE (exIdxRest m₁ m₂ j') (fun l => ts (Fin.cast (by
      have h : i = idxE nU (nM + 1) m₁ j' := Fin.ext (by simp [idxE_val, j']; omega)
      rw [h, appAr3_idxE, combineExAr_Rest]) l))

/-- Substitutes relation symbols in the step-clause positive `Σ¹₁` matrix `Ψ_step` into the
combined existential signature, restricting `T` to `<`-predecessors of `z`. -/
@[expose]
def elimExSubStep {L : Language.{u, v}} {free nU nM m₁ m₂ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} (a0 : ℕ)
    (ar₁ : Fin m₁ → ℕ) (ar₂ : Fin m₂ → ℕ) {k : ℕ}
    (i : Fin (nU + (nM + 1) + m₂))
    (ts : Fin (appAr3 arU (Fin.cons a0 arM) ar₂ i) →
      (addRels L (appAr3 arU arM (combineExAr a0 ar₁ ar₂))).Term (Fin (free + a0) ⊕ Fin k)) :
    (addRels L (appAr3 arU arM (combineExAr a0 ar₁ ar₂))).BoundedFormula (Fin (free + a0)) k :=
  if hU : i.val < nU then
    let j' : Fin nU := ⟨i.val, hU⟩
    relU j' (fun l => ts (Fin.cast (by
      have h : i = idxU nU (nM + 1) m₂ j' := Fin.ext (by simp [idxU_val, j'])
      rw [h, appAr3_idxU]) l))
  else if hM : i.val < nU + (nM + 1) then
    if hM0 : i.val = nU then
      let phiT := relE (exIdxT m₁ m₂) (fun l => ts (Fin.cast (by
        have h : i = idxM nU (nM + 1) m₂ 0 := Fin.ext (by simp [idxM_val, hM0])
        rw [h, appAr3_idxM, combineExAr_T]; rfl) l))
      let zTerm : Fin a0 →
          (addRels L (appAr3 arU arM (combineExAr a0 ar₁ ar₂))).Term (Fin (free + a0) ⊕ Fin k) :=
        fun j => .var (.inl (Fin.natAdd free j))
      let ts0 : Fin a0 →
          (addRels L (appAr3 arU arM (combineExAr a0 ar₁ ar₂))).Term (Fin (free + a0) ⊕ Fin k) :=
        fun j => ts (Fin.cast (by
          have h : i = idxM nU (nM + 1) m₂ 0 := Fin.ext (by simp [idxM_val, hM0])
          rw [h, appAr3_idxM]; rfl) j)
      let phiLt := relE (exIdxLt m₁ m₂) (fun l =>
        Fin.append ts0 zTerm (Fin.cast (combineExAr_Lt a0 ar₁ ar₂) l))
      phiT ⊓ phiLt
    else
      let j' : Fin nM := ⟨i.val - (nU + 1), by omega⟩
      relM j' (fun l => ts (Fin.cast (by
        have h : i = idxM nU (nM + 1) m₂ j'.succ := Fin.ext (by simp [idxM_val, j']; omega)
        rw [h, appAr3_idxM]; rfl) l))
  else
    let j' : Fin m₂ := ⟨i.val - (nU + (nM + 1)), by omega⟩
    let zTerm : Fin a0 →
        (addRels L (appAr3 arU arM (combineExAr a0 ar₁ ar₂))).Term (Fin (free + a0) ⊕ Fin k) :=
      fun j => .var (.inl (Fin.natAdd free j))
    let ts' : Fin (ar₂ j') →
        (addRels L (appAr3 arU arM (combineExAr a0 ar₁ ar₂))).Term (Fin (free + a0) ⊕ Fin k) :=
      fun l => ts (Fin.cast (by
        have h : i = idxE nU (nM + 1) m₂ j' := Fin.ext (by simp [idxE_val, j']; omega)
        rw [h, appAr3_idxE]) l)
    relE (exIdxStep m₁ m₂ j') (fun l =>
      Fin.append ts' zTerm (Fin.cast (combineExAr_Step a0 ar₁ ar₂ j') l))

/-- Combines rest-clause and step-clause positive `Σ¹₁` translations into a single positive `Σ¹₁`
formula witnessing the least fixed point via a strict partial order `<` on `T`. -/
@[expose]
def elimExFormula {L : Language.{u, v}} {free nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} (a0 : ℕ)
    (Ψ_rest : Sigma11PosFormula L free arU (Fin.cons a0 arM))
    (Ψ_step : Sigma11PosFormula L (free + a0) arU (Fin.cons a0 arM)) :
    Sigma11PosFormula L free arU arM where
  numEx := 2 + Ψ_rest.numEx + Ψ_step.numEx
  arEx := combineExAr a0 Ψ_rest.arEx Ψ_step.arEx
  matrix :=
    let arTot := combineExAr a0 Ψ_rest.arEx Ψ_step.arEx
    let restBF := substBF (elimExSubRest a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_rest.matrix
    let stepRaw := substBF (elimExSubStep a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_step.matrix
    let stepRelab : (addRels L (appAr3 arU arM arTot)).BoundedFormula (Fin free) (0 + a0) :=
      stepRaw.relabel (Fin.addCases Sum.inl (fun j => Sum.inr (Fin.cast (Nat.zero_add a0).symm j)))
    let memT : (addRels L (appAr3 arU arM arTot)).BoundedFormula (Fin free) (0 + a0) :=
      relE (exIdxT _ _) (fun j =>
        .var (.inr (Fin.cast ((combineExAr_T a0 _ _).trans (Nat.zero_add a0).symm) j)))
    let stepAll := bfAlls a0 (∼ memT ⊔ stepRelab)
    let transBF := spoTransBF (exIdxLt _ _) a0 (combineExAr_Lt a0 _ _)
    let irreflBF := spoIrreflBF (exIdxLt _ _) a0 (combineExAr_Lt a0 _ _)
    transBF ⊓ irreflBF ⊓ stepAll ⊓ restBF
  posInM := by
    rw [isPosBF_inf, isPosBF_inf, isPosBF_inf]
    refine ⟨⟨⟨isPosBF_spoTransBF _ a0 _, isPosBF_spoIrreflBF _ a0 _⟩, ?_⟩, ?_⟩
    · refine isPosBF_bfAlls _ _ _ ?_
      rw [isPosBF_sup, isPosBF_not]
      refine ⟨isPosBF_relE _ _ _, ?_⟩
      rw [isPosBF_relabel]
      refine isPosBF_substBF (posMid nU (nM + 1) Ψ_step.numEx)
        (posMid nU nM (2 + Ψ_rest.numEx + Ψ_step.numEx)) _ (fun {k} i ts pol hPol => ?_)
        Ψ_step.matrix true Ψ_step.posInM
      dsimp only [elimExSubStep]
      by_cases hU : i.val < nU
      · simp only [hU, ↓reduceDIte]; exact isPosBF_relU _ _ _
      · by_cases hM : i.val < nU + (nM + 1)
        · simp only [hU, hM, ↓reduceDIte]
          by_cases hM0 : i.val = nU
          · simp only [hM0, ↓reduceDIte, isPosBF_inf]
            exact ⟨isPosBF_relE _ _ _, isPosBF_relE _ _ _⟩
          · simp only [hM0, ↓reduceDIte]
            have hT : pol = true := hPol ⟨Nat.le_of_not_lt hU, hM⟩
            subst hT
            exact isPosBF_relM _ _
        · simp only [hU, hM, ↓reduceDIte]; exact isPosBF_relE _ _ _
    · refine isPosBF_substBF (posMid nU (nM + 1) Ψ_rest.numEx)
        (posMid nU nM (2 + Ψ_rest.numEx + Ψ_step.numEx)) _ (fun {k} i ts pol hPol => ?_)
        Ψ_rest.matrix true Ψ_rest.posInM
      dsimp only [elimExSubRest]
      by_cases hU : i.val < nU
      · simp only [hU, ↓reduceDIte]; exact isPosBF_relU _ _ _
      · by_cases hM : i.val < nU + (nM + 1)
        · simp only [hU, hM, ↓reduceDIte]
          by_cases hM0 : i.val = nU
          · simp only [hM0, ↓reduceDIte]; exact isPosBF_relE _ _ _
          · simp only [hM0, ↓reduceDIte]
            have hT : pol = true := hPol ⟨Nat.le_of_not_lt hU, hM⟩
            subst hT
            exact isPosBF_relM _ _
        · simp only [hU, hM, ↓reduceDIte]; exact isPosBF_relE _ _ _

private theorem elimExFormula_realize {L : Language.{u, v}} {free nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} (a0 : ℕ)
    (Ψ_rest : Sigma11PosFormula L free arU (Fin.cons a0 arM))
    (Ψ_step : Sigma11PosFormula L (free + a0) arU (Fin.cons a0 arM))
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) :
    (elimExFormula a0 Ψ_rest Ψ_step).Realize U S a ↔
      ∃ (T : Set (Fin a0 → M)) (Lt : (Fin a0 → M) → (Fin a0 → M) → Prop),
        (∀ u v w, Lt u v → Lt v w → Lt u w) ∧ Std.Irrefl Lt ∧
        (∀ z ∈ T, Ψ_step.Realize U (consInterp (T ∩ {u | Lt u z}) S) (Fin.append a z)) ∧
        Ψ_rest.Realize U (consInterp T S) a := by
  let arTot := combineExAr a0 Ψ_rest.arEx Ψ_step.arEx
  let packE : Set (Fin a0 → M) → ((Fin a0 → M) → (Fin a0 → M) → Prop) →
      RelInterp Ψ_rest.arEx M → ((Fin a0 → M) → RelInterp Ψ_step.arEx M) →
      RelInterp arTot M := fun T Lt ER ES i =>
    if h0 : i.val = 0 then castPred (by simp [arTot, combineExAr, h0]) T
    else if h1 : i.val = 1 then
      castPred (by simp [arTot, combineExAr, h1])
        {v : Fin (a0 + a0) → M | Lt (v ∘ Fin.castAdd a0) (v ∘ Fin.natAdd a0)}
    else if h2 : i.val < 2 + Ψ_rest.numEx then
      castPred (by simp [arTot, combineExAr, h0, h1, h2]) (ER ⟨i.val - 2, by omega⟩)
    else
      let j' : Fin Ψ_step.numEx := ⟨i.val - (2 + Ψ_rest.numEx), by omega⟩
      castPred (by simp [arTot, combineExAr, h0, h1, h2]; rfl)
        {v : Fin (Ψ_step.arEx j' + a0) → M |
          (v ∘ Fin.castAdd a0) ∈ ES (v ∘ Fin.natAdd (Ψ_step.arEx j')) j'}
  let unpackRest : RelInterp arTot M → RelInterp Ψ_rest.arEx M := fun E j =>
    castPred (combineExAr_Rest a0 Ψ_rest.arEx Ψ_step.arEx j) (E (exIdxRest _ _ j))
  let unpackStep : RelInterp arTot M → (Fin a0 → M) → RelInterp Ψ_step.arEx M :=
    fun E z j =>
      {y | Fin.append y z ∘ Fin.cast (combineExAr_Step a0 Ψ_rest.arEx Ψ_step.arEx j) ∈
        E (exIdxStep _ _ j)}
  let unpackT : RelInterp arTot M → Set (Fin a0 → M) := fun E =>
    castPred (combineExAr_T a0 Ψ_rest.arEx Ψ_step.arEx) (E (exIdxT _ _))
  let unpackLt : RelInterp arTot M → (Fin a0 → M) → (Fin a0 → M) → Prop := fun E u v =>
    Fin.append u v ∘ Fin.cast (combineExAr_Lt a0 Ψ_rest.arEx Ψ_step.arEx) ∈ E (exIdxLt _ _)
  have hRestSub : ∀ (E : RelInterp arTot M),
      @Formula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _
        (substBF (elimExSubRest a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_rest.matrix) a ↔
      @Formula.Realize _ M (addRelsStruct M (appInterp3 U (consInterp (unpackT E) S)
        (unpackRest E))) _ Ψ_rest.matrix a := by
    intro E
    change @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ 0 _ a Fin.elim0 ↔
      @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U (consInterp (unpackT E) S)
        (unpackRest E))) _ 0 _ a Fin.elim0
    exact substBF_realize (appInterp3 U (consInterp (unpackT E) S) (unpackRest E))
      (appInterp3 U S E) a _ (fun {k} xs i ts => by
        dsimp only [elimExSubRest]
        by_cases hU : i.val < nU
        · simp only [hU, ↓reduceDIte, relU_realize]
          let j' : Fin nU := ⟨i.val, hU⟩
          have h : i = idxU nU (nM + 1) Ψ_rest.numEx j' := Fin.ext (by simp [idxU_val, j'])
          rw [mem_appInterp3_cast' U (consInterp (unpackT E) S) (unpackRest E) h,
            mem_appInterp3_idxU]
          rfl
        · by_cases hM : i.val < nU + (nM + 1)
          · simp only [hU, hM, ↓reduceDIte]
            by_cases hM0 : i.val = nU
            · simp only [hM0, ↓reduceDIte, relE_realize]
              have h : i = idxM nU (nM + 1) Ψ_rest.numEx 0 := Fin.ext (by simp [idxM_val, hM0])
              rw [mem_appInterp3_cast' U (consInterp (unpackT E) S) (unpackRest E) h,
                mem_appInterp3_idxM]
              exact (mem_consInterp_zero (unpackT E) S _).symm
            · simp only [hM0, ↓reduceDIte, relM_realize]
              let j' : Fin nM := ⟨i.val - (nU + 1), by omega⟩
              have h : i = idxM nU (nM + 1) Ψ_rest.numEx j'.succ :=
                Fin.ext (by simp [idxM_val, j']; omega)
              rw [mem_appInterp3_cast' U (consInterp (unpackT E) S) (unpackRest E) h,
                mem_appInterp3_idxM]
              exact (mem_consInterp_succ (unpackT E) S j' _).symm
          · simp only [hU, hM, ↓reduceDIte, relE_realize]
            let j' : Fin Ψ_rest.numEx := ⟨i.val - (nU + (nM + 1)), by omega⟩
            have h : i = idxE nU (nM + 1) Ψ_rest.numEx j' := Fin.ext (by simp [idxE_val, j']; omega)
            rw [mem_appInterp3_cast' U (consInterp (unpackT E) S) (unpackRest E) h,
              mem_appInterp3_idxE]
            dsimp only [unpackRest]
            rw [mem_castPred]
            rfl) Ψ_rest.matrix Fin.elim0
  have hStepSub : ∀ (E : RelInterp arTot M) (z : Fin a0 → M),
      @Formula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _
        (substBF (elimExSubStep a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_step.matrix) (Fin.append a z) ↔
      @Formula.Realize _ M (addRelsStruct M (appInterp3 U
        (consInterp (unpackT E ∩ {u | unpackLt E u z}) S) (unpackStep E z))) _
        Ψ_step.matrix (Fin.append a z) := by
    intro E z
    change @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ 0 _
        (Fin.append a z) Fin.elim0 ↔
      @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U
        (consInterp (unpackT E ∩ {u | unpackLt E u z}) S) (unpackStep E z))) _ 0 _
        (Fin.append a z) Fin.elim0
    exact substBF_realize (appInterp3 U (consInterp (unpackT E ∩ {u | unpackLt E u z}) S)
        (unpackStep E z)) (appInterp3 U S E) (Fin.append a z) _ (fun {k} xs i ts => by
      dsimp only [elimExSubStep]
      by_cases hU : i.val < nU
      · simp only [hU, ↓reduceDIte, relU_realize]
        let j' : Fin nU := ⟨i.val, hU⟩
        have h : i = idxU nU (nM + 1) Ψ_step.numEx j' := Fin.ext (by simp [idxU_val, j'])
        rw [mem_appInterp3_cast' U _ (unpackStep E z) h, mem_appInterp3_idxU]
        rfl
      · by_cases hM : i.val < nU + (nM + 1)
        · simp only [hU, hM, ↓reduceDIte]
          by_cases hM0 : i.val = nU
          · simp only [hM0, ↓reduceDIte, BoundedFormula.realize_inf, relE_realize]
            have h : i = idxM nU (nM + 1) Ψ_step.numEx 0 := Fin.ext (by simp [idxM_val, hM0])
            rw [mem_appInterp3_cast' U _ (unpackStep E z) h, mem_appInterp3_cons0]
            refine and_congr ?_ ?_
            · dsimp only [unpackT]
              rw [mem_castPred]
              rfl
            · dsimp only [unpackLt, Set.mem_ofPred_eq]
              refine iff_of_eq (congrArg (· ∈ E (exIdxLt _ _)) ?_)
              funext l; simp only [Function.comp_apply]
              cases hm : Fin.cast (combineExAr_Lt a0 Ψ_rest.arEx Ψ_step.arEx) l
                  using Fin.addCases with
              | left j =>
                simp only [Fin.append_left]
                refine congrArg (fun f => @Term.realize _ M (addRelsStruct M (appInterp3 U S E)) _
                  (Sum.elim (Fin.append a z) xs) (ts f)) (Fin.ext rfl)
              | right j =>
                simp only [Fin.append_right, Term.realize_var, Sum.elim_inl]
          · simp only [hM0, ↓reduceDIte, relM_realize]
            let j' : Fin nM := ⟨i.val - (nU + 1), by omega⟩
            have h : i = idxM nU (nM + 1) Ψ_step.numEx j'.succ :=
              Fin.ext (by simp [idxM_val, j']; omega)
            rw [mem_appInterp3_cast' U _ (unpackStep E z) h, mem_appInterp3_idxM]
            exact (mem_consInterp_succ _ S j' _).symm
        · simp only [hU, hM, ↓reduceDIte, relE_realize]
          let j' : Fin Ψ_step.numEx := ⟨i.val - (nU + (nM + 1)), by omega⟩
          have h : i = idxE nU (nM + 1) Ψ_step.numEx j' := Fin.ext (by simp [idxE_val, j']; omega)
          rw [mem_appInterp3_cast' U _ (unpackStep E z) h, mem_appInterp3_idxE]
          dsimp only [unpackStep, Set.mem_ofPred_eq]
          refine iff_of_eq (congrArg (· ∈ E (exIdxStep _ _ j')) ?_)
          funext l; simp only [Function.comp_apply]
          cases hm : Fin.cast (combineExAr_Step a0 Ψ_rest.arEx Ψ_step.arEx j') l
              using Fin.addCases with
          | left m =>
            rw [Fin.append_left, Fin.append_left]
            refine congrArg (fun f => @Term.realize _ M (addRelsStruct M (appInterp3 U S E)) _
              (Sum.elim (Fin.append a z) xs) (ts f)) (Fin.ext rfl)
          | right m =>
            rw [Fin.append_right, Fin.append_right]
            simp only [Term.realize_var, Sum.elim_inl, Fin.append_right]) Ψ_step.matrix Fin.elim0
  let gRelab : Fin (free + a0) → Fin free ⊕ Fin (0 + a0) :=
    Fin.addCases Sum.inl (fun j => Sum.inr (Fin.cast (Nat.zero_add a0).symm j))
  have hStepAll : ∀ (E : RelInterp arTot M),
      @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ 0
        (bfAlls a0 (∼ (relE (exIdxT _ _) (fun j =>
            .var (.inr (Fin.cast ((combineExAr_T a0 _ _).trans (Nat.zero_add a0).symm) j)))) ⊔
          BoundedFormula.relabel gRelab
            (substBF (elimExSubStep a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_step.matrix)))
        a Fin.elim0 ↔
      ∀ z ∈ unpackT E,
        @Formula.Realize _ M (addRelsStruct M (appInterp3 U
          (consInterp (unpackT E ∩ {u | unpackLt E u z}) S) (unpackStep E z))) _
          Ψ_step.matrix (Fin.append a z) := by
    intro E
    let _ : (addRels L (appAr3 arU arM arTot)).Structure M := addRelsStruct M (appInterp3 U S E)
    rw [bfAlls_realize]
    refine forall_congr' fun z => ?_
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_not, relE_realize]
    have hMem : ((fun j => @Term.realize (addRels L (appAr3 arU arM arTot)) M
        (addRelsStruct M (appInterp3 U S E)) _ (Sum.elim a (Fin.append Fin.elim0 z))
        (Term.var (.inr (Fin.cast ((combineExAr_T a0 _ _).trans (Nat.zero_add a0).symm) j)))) ∈
        E (exIdxT _ _)) ↔ z ∈ unpackT E := by
      dsimp only [unpackT]
      rw [mem_castPred]
      refine iff_of_eq (congrArg (· ∈ E (exIdxT _ _)) ?_)
      funext j
      simp only [Term.realize_var, Sum.elim_inr, append_elim0]
      rfl
    have hRelab : BoundedFormula.Realize
        (BoundedFormula.relabel gRelab
          (substBF (elimExSubStep a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_step.matrix))
        a (Fin.append (m := 0) (n := a0) Fin.elim0 z) ↔
        @Formula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _
          (substBF (elimExSubStep a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_step.matrix) (Fin.append a z) := by
      change BoundedFormula.Realize
          (BoundedFormula.relabel gRelab
            (substBF (elimExSubStep a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_step.matrix)) a
          (Fin.append (m := 0) (n := a0) Fin.elim0 z) ↔
        BoundedFormula.Realize
          (substBF (elimExSubStep a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_step.matrix)
          (Fin.append a z) Fin.elim0
      rw [BoundedFormula.realize_relabel]
      refine iff_of_eq (congr_arg₂
        (fun f g => BoundedFormula.Realize
          (substBF (elimExSubStep a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_step.matrix) f g)
        ?_ (Subsingleton.elim _ _))
      funext s
      cases s using Fin.addCases with
      | left i => simp [gRelab, Fin.append_left]
      | right j => simp [gRelab, Fin.append_right]
    rw [hMem, hRelab, hStepSub E z, imp_iff_not_or]
  constructor
  · rw [Sigma11PosFormula.realize_def]
    dsimp only [elimExFormula]
    rintro ⟨E, hE⟩
    change @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ 0 _ a Fin.elim0 at hE
    simp only [BoundedFormula.realize_inf] at hE
    rcases hE with ⟨⟨⟨hTrans, hIrrefl⟩, hStep⟩, hRest⟩
    refine ⟨unpackT E, unpackLt E, ?_, ⟨?_⟩,
      fun z hz => ⟨unpackStep E z, (hStepAll E).1 hStep z hz⟩,
      ⟨unpackRest E, (hRestSub E).1 hRest⟩⟩
    · exact (spoTransBF_realize (exIdxLt _ _) a0 (combineExAr_Lt a0 _ _) U S E a).1 hTrans
    · exact (spoIrreflBF_realize (exIdxLt _ _) a0 (combineExAr_Lt a0 _ _) U S E a).1 hIrrefl
  · rintro ⟨T, Lt, hTrans, ⟨hIrrefl⟩, hStep, ER, hER⟩
    classical
    choose ES hES using fun z : {z : Fin a0 → M // z ∈ T} => hStep z.1 z.2
    let ESfull : (Fin a0 → M) → RelInterp Ψ_step.arEx M := fun z =>
      if hz : z ∈ T then ES ⟨z, hz⟩ else fun _ => ∅
    let E := packE T Lt ER ESfull
    have hUnpackT : unpackT E = T := by
      ext z
      dsimp only [unpackT, E, packE, exIdxT]
      simp only [↓reduceDIte]
      rfl
    have hUnpackLt : unpackLt E = Lt := by
      funext u v; apply propext
      dsimp only [unpackLt, E, packE, exIdxLt]
      simp only [Nat.one_ne_zero, ↓reduceDIte]
      refine iff_of_eq (congr_arg₂ Lt (funext fun j => ?_) (funext fun j => ?_))
      · exact (congrArg (Fin.append u v) (Fin.ext rfl)).trans (Fin.append_left u v j)
      · exact (congrArg (Fin.append u v) (Fin.ext rfl)).trans (Fin.append_right u v j)
    have hUnpackRest : unpackRest E = ER := by
      funext j; ext y
      dsimp only [unpackRest, E, packE, exIdxRest]
      have h0 : (2 + j.val) ≠ 0 := by omega
      have h1 : (2 + j.val) ≠ 1 := by omega
      have h2 : (2 + j.val) < 2 + Ψ_rest.numEx := by omega
      simp only [h0, h1, h2, ↓reduceDIte]
      have hIdx : (⟨(2 + j.val) - 2, by omega⟩ : Fin Ψ_rest.numEx) = j := Fin.ext (by simp)
      erw [mem_castPred, mem_castPred]
      suffices h : ∀ (k : Fin Ψ_rest.numEx) (_ : k = j)
          (hp : 2 + j.val < 2 + Ψ_rest.numEx + Ψ_step.numEx)
          (pf₁ : arTot ⟨2 + j.val, hp⟩ = Ψ_rest.arEx j)
          (pf₂ : Ψ_rest.arEx k = arTot ⟨2 + j.val, hp⟩),
          (y ∘ Fin.cast pf₁) ∘ Fin.cast pf₂ ∈ ER k ↔ y ∈ ER j from
        h _ hIdx (by omega) _ _
      rintro k rfl hp pf₁ pf₂
      exact iff_of_eq (congrArg (· ∈ ER k) (funext fun l => congrArg y (Fin.ext rfl)))
    have hUnpackStep : ∀ (z : Fin a0 → M) (hz : z ∈ T), unpackStep E z = ES ⟨z, hz⟩ := by
      intro z hz; funext j; ext y
      dsimp only [unpackStep, E, packE, exIdxStep]
      have h0 : (2 + Ψ_rest.numEx + j.val) ≠ 0 := by omega
      have h1 : (2 + Ψ_rest.numEx + j.val) ≠ 1 := by omega
      have h2 : ¬ (2 + Ψ_rest.numEx + j.val) < 2 + Ψ_rest.numEx := by omega
      simp only [h0, h1, h2, ↓reduceDIte, Set.mem_ofPred_eq]
      have hIdx : (⟨(2 + Ψ_rest.numEx + j.val) - (2 + Ψ_rest.numEx),
          by omega⟩ : Fin Ψ_step.numEx) = j := Fin.ext (by simp)
      suffices h : ∀ (k : Fin Ψ_step.numEx) (_ : k = j)
          (hp : 2 + Ψ_rest.numEx + j.val < 2 + Ψ_rest.numEx + Ψ_step.numEx)
          (pf₁ : arTot ⟨2 + Ψ_rest.numEx + j.val, hp⟩ = Ψ_step.arEx j + a0)
          (pf₂ : Ψ_step.arEx k + a0 = arTot ⟨2 + Ψ_rest.numEx + j.val, hp⟩),
          ((Fin.append y z ∘ Fin.cast pf₁) ∘ Fin.cast pf₂) ∘ Fin.castAdd a0 ∈
            ESfull (((Fin.append y z ∘ Fin.cast pf₁) ∘ Fin.cast pf₂) ∘
              Fin.natAdd (Ψ_step.arEx k)) k ↔ y ∈ ES ⟨z, hz⟩ j from
        h _ hIdx (by omega) _ _
      rintro k rfl hp pf₁ pf₂
      have hSubZ : ((Fin.append y z ∘ Fin.cast pf₁) ∘ Fin.cast pf₂) ∘
          Fin.natAdd (Ψ_step.arEx k) = z := by
        funext l; simp only [Function.comp_apply]
        have heq : Fin.cast pf₁ (Fin.cast pf₂ (Fin.natAdd (Ψ_step.arEx k) l)) =
            Fin.natAdd (Ψ_step.arEx k) l := Fin.ext rfl
        rw [heq, Fin.append_right]
      have hSubY : ((Fin.append y z ∘ Fin.cast pf₁) ∘ Fin.cast pf₂) ∘ Fin.castAdd a0 = y := by
        funext l; simp only [Function.comp_apply]
        have heq : Fin.cast pf₁ (Fin.cast pf₂ (Fin.castAdd a0 l)) = Fin.castAdd a0 l :=
          Fin.ext rfl
        rw [heq, Fin.append_left]
      rw [hSubZ, hSubY]
      dsimp only [ESfull]
      simp only [hz, ↓reduceDIte]
    rw [Sigma11PosFormula.realize_def]
    dsimp only [elimExFormula]
    refine ⟨E, ?_⟩
    change @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ 0 _ a Fin.elim0
    simp only [BoundedFormula.realize_inf]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change @Formula.Realize (addRels L (appAr3 arU arM arTot)) M
          (addRelsStruct M (appInterp3 U S E)) (Fin free)
          (spoTransBF (exIdxLt _ _) a0 (combineExAr_Lt a0 _ _)) a
      rw [spoTransBF_realize (exIdxLt _ _) a0 (combineExAr_Lt a0 _ _) U S E a]
      change ∀ u v w, unpackLt E u v → unpackLt E v w → unpackLt E u w
      rw [hUnpackLt]; exact hTrans
    · change @Formula.Realize (addRels L (appAr3 arU arM arTot)) M
          (addRelsStruct M (appInterp3 U S E)) (Fin free)
          (spoIrreflBF (exIdxLt _ _) a0 (combineExAr_Lt a0 _ _)) a
      rw [spoIrreflBF_realize (exIdxLt _ _) a0 (combineExAr_Lt a0 _ _) U S E a]
      change ∀ u, ¬ unpackLt E u u
      rw [hUnpackLt]; exact hIrrefl
    · rw [hStepAll E]
      intro z hz
      rw [hUnpackT] at hz ⊢
      rw [hUnpackLt, hUnpackStep z hz]
      exact hES ⟨z, hz⟩
    · change @Formula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _
        (substBF (elimExSubRest a0 Ψ_rest.arEx Ψ_step.arEx) Ψ_rest.matrix) a
      rw [hRestSub E, hUnpackT, hUnpackRest]
      exact hER

end ElimExEncode

/-! ### Part 3D: Full Recursive `elimPrefix`, Theorem 4, and Corollary 8 -/

section MainFiniteTheorems

/-- Eliminates all second-order quantifiers of an extended Horn clause list `cs` into a `Σ¹₁`
formula positive in `S` that is equivalent to `¬ evalExt q arQ cs U S a` on all finite
structures. -/
@[expose]
def elimPrefix {L : Language.{u, v}} :
    {nQ nU nM free : ℕ} → {arU : Fin nU → ℕ} → {arM : Fin nM → ℕ} →
    (q : Fin nQ → SOQuantifier) → (arQ : Fin nQ → ℕ) →
    (cs : List (ExtClause L arU arM arQ free)) → (∀ C ∈ cs, C.Valid q) →
    Sigma11PosFormula L free arU arM
  | 0, _, _, _, _, _, _, _, cs, _ => elimPrefixZero cs
  | _ + 1, _, _, free, arU, arM, q, arQ, cs, hValid =>
    match q 0 with
    | .all =>
      let cs' := cs.map ExtClause.elimAll
      have hValid' : ∀ C ∈ cs', C.Valid (fun i => q i.succ) := fun C hC => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        exact C₀.elimAll_valid (hValid C₀ hC₀)
      liftAllFormula (arQ 0) (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) cs' hValid')
    | .ex =>
      let a0 := arQ 0
      let rest := (cs.filter (!hasHeadZero ·)).map makeRestClause
      have hValidR : ∀ C ∈ rest, C.Valid (fun i => q i.succ) := fun C hC => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        exact makeRestClause_valid (hValid C₀ (List.mem_filter.mp hC₀).1)
      let Ψ_rest := elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) rest hValidR
      let step :=
        (cs.filter (!hasHeadZero ·)).map (fun C => (makeRestClause C).liftFree a0) ++
        (cs.filter hasHeadZero).map makeDefClause
      have hValidS : ∀ C ∈ step, C.Valid (fun i => q i.succ) := fun C hC => by
        simp only [step, List.mem_append, List.mem_map] at hC
        rcases hC with ⟨C₀, hC₀, rfl⟩ | ⟨C₀, hC₀, rfl⟩
        · exact ExtClause.liftFree_valid a0
            (makeRestClause_valid (hValid C₀ (List.mem_filter.mp hC₀).1))
        · exact makeDefClause_valid (hValid C₀ (List.mem_filter.mp hC₀).1)
      let Ψ_step := elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) step hValidS
      elimExFormula a0 Ψ_rest Ψ_step

theorem elimPrefix_sound {L : Language.{u, v}} :
    {nQ nU nM free : ℕ} → {arU : Fin nU → ℕ} → {arM : Fin nM → ℕ} →
    (q : Fin nQ → SOQuantifier) → (arQ : Fin nQ → ℕ) →
    (cs : List (ExtClause L arU arM arQ free)) → (hValid : ∀ C ∈ cs, C.Valid q) →
    {M : Type w} → [L.Structure M] → [Finite M] →
    (U : RelInterp arU M) → (S : RelInterp arM M) → (a : Fin free → M) →
    (elimPrefix q arQ cs hValid).Realize U S a ↔ ¬ evalExt q arQ cs U S a
  | 0, _, _, _, _, _, q, arQ, cs, _, M, _, _, U, S, a =>
    elimPrefixZero_sound cs U S a q
  | _ + 1, _, _, free, arU, arM, q, arQ, cs, hValid, M, _, _, U, S, a => by
    cases hq0 : q 0 with
    | all =>
      simp only [elimPrefix, hq0]
      rw [liftAllFormula_realize]
      have hValid' : ∀ C ∈ cs.map ExtClause.elimAll, C.Valid (fun i => q i.succ) := fun C hC => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        exact C₀.elimAll_valid (hValid C₀ hC₀)
      have hIH : ∀ R₀, (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ)
            (cs.map ExtClause.elimAll) hValid').Realize (consInterp R₀ U) S a ↔
          ¬ evalExt (fun i => q i.succ) (fun i => arQ i.succ)
            (cs.map ExtClause.elimAll) (consInterp R₀ U) S a :=
        fun R₀ => elimPrefix_sound (fun i => q i.succ) (fun i => arQ i.succ)
          (cs.map ExtClause.elimAll) hValid' (consInterp R₀ U) S a
      have hEq : (∃ R₀, ¬ evalExt (fun i => q i.succ) (fun i => arQ i.succ)
            (cs.map ExtClause.elimAll) (consInterp R₀ U) S a) ↔
          ¬ evalExt q arQ cs U S a := by
        rw [← not_forall]
        refine not_congr ?_
        change (∀ R₀, evalPrefix (fun i => q i.succ) (fun i => arQ i.succ) fun Q' =>
            ∀ C ∈ cs.map ExtClause.elimAll, C.Holds (consInterp R₀ U) S Q' a) ↔
          evalPrefix q arQ fun Q => ∀ C ∈ cs, C.Holds U S Q a
        rw [evalPrefix_succ, hq0]
        refine forall_congr' fun R₀ => evalPrefix_congr fun Q' => ?_
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact forall₂_congr fun C hC => C.elimAll_holds hq0 (hValid C hC) U S R₀ Q' a
      exact (exists_congr hIH).trans hEq
    | ex =>
      simp only [elimPrefix, hq0]
      rw [elimExFormula_realize]
      let F := lfpStepOp q cs U S a
      let rest := (cs.filter (!hasHeadZero ·)).map makeRestClause
      let step :=
        (cs.filter (!hasHeadZero ·)).map (fun C => (makeRestClause C).liftFree (arQ 0)) ++
        (cs.filter hasHeadZero).map makeDefClause
      have hValidR : ∀ C ∈ rest, C.Valid (fun i => q i.succ) := fun C hC => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        exact makeRestClause_valid (hValid C₀ (List.mem_filter.mp hC₀).1)
      have hValidS : ∀ C ∈ step, C.Valid (fun i => q i.succ) := fun C hC => by
        simp only [step, List.mem_append, List.mem_map] at hC
        rcases hC with ⟨C₀, hC₀, rfl⟩ | ⟨C₀, hC₀, rfl⟩
        · exact ExtClause.liftFree_valid (arQ 0)
            (makeRestClause_valid (hValid C₀ (List.mem_filter.mp hC₀).1))
        · exact makeDefClause_valid (hValid C₀ (List.mem_filter.mp hC₀).1)
      have hRestIH : ∀ T₀, (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ)
            rest hValidR).Realize U (consInterp T₀ S) a ↔
          ¬ evalExt (fun i => q i.succ) (fun i => arQ i.succ) rest U (consInterp T₀ S) a :=
        fun T₀ => elimPrefix_sound _ _ rest hValidR U (consInterp T₀ S) a
      have hStepIH : ∀ T₀ z,
          (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) step hValidS).Realize
            U (consInterp T₀ S) (Fin.append a z) ↔
          ¬ evalPrefix (fun i => q i.succ) (fun i => arQ i.succ) fun Q' =>
            (∀ C ∈ cs.filter (!hasHeadZero ·),
              (makeRestClause C).Holds U (consInterp T₀ S) Q' a) ∧
            (∀ C ∈ cs.filter hasHeadZero,
              (makeDefClause C).Holds U (consInterp T₀ S) Q' (Fin.append a z)) := by
        intro T₀ z
        rw [elimPrefix_sound _ _ step hValidS U (consInterp T₀ S) (Fin.append a z)]
        refine not_congr (evalPrefix_congr fun Q' => ?_)
        simp only [step, List.mem_append, List.mem_map]
        constructor
        · intro h
          refine ⟨fun C hC => ?_, fun C hC => h _ (Or.inr ⟨C, hC, rfl⟩)⟩
          have := h _ (Or.inl ⟨C, hC, rfl⟩)
          rwa [ExtClause.liftFree_holds] at this
        · rintro ⟨hR, hD⟩ C hC
          rcases hC with ⟨C₀, hC₀, rfl⟩ | ⟨C₀, hC₀, rfl⟩
          · rw [ExtClause.liftFree_holds]; exact hR C₀ hC₀
          · exact hD C₀ hC₀
      have hMonoRest : Monotone fun T₀ =>
          (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) rest hValidR).Realize
            U (consInterp T₀ S) a := fun T₁ T₂ hSub =>
        Sigma11PosFormula.mono_S _ U (consInterp_le_cons hSub le_rfl) a
      have hSPO := mem_lfp_iff_exists_spo F
        (fun T₀ => (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) rest hValidR).Realize
          U (consInterp T₀ S) a) hMonoRest
      have hStepEq : (∃ (T : Set (Fin (arQ 0) → M))
            (Lt : (Fin (arQ 0) → M) → (Fin (arQ 0) → M) → Prop),
          (∀ u v w, Lt u v → Lt v w → Lt u w) ∧ Std.Irrefl Lt ∧
          (∀ z ∈ T, (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) step hValidS).Realize
            U (consInterp (T ∩ {u | Lt u z}) S) (Fin.append a z)) ∧
          (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) rest hValidR).Realize
            U (consInterp T S) a) ↔
          (elimPrefix (fun i => q i.succ) (fun i => arQ i.succ) rest hValidR).Realize
            U (consInterp (OrderHom.lfp F) S) a := by
        rw [hSPO]
        refine exists_congr fun T => exists_congr fun Lt =>
          and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
        refine forall₂_congr fun z _ => ?_
        dsimp only [F]
        rw [mem_lfpStepOp]
        exact hStepIH (T ∩ {u | Lt u z}) z
      rw [hStepEq, hRestIH (OrderHom.lfp F)]
      exact not_congr (evalExt_ex_iff_lfp hq0 cs hValid U S a).symm

/-- Convert a `Σ¹₁` formula with empty `U` and `M` parameter blocks into an equivalent `Π¹₁`
formula (whose matrix is the negation). -/
@[expose]
def sigma11PosEmpty_to_pi11 {L : Language.{u, v}} {free : ℕ}
    (Ψ : Sigma11PosFormula L free Fin.elim0 Fin.elim0) : Pi11Formula L free where
  numRel := Ψ.numEx
  arity := Ψ.arEx
  matrix := ∼ (substBF (fun {k} i ts => by
    let j' : Fin Ψ.numEx := ⟨i.val, by omega⟩
    exact BoundedFormula.rel (.inr ⟨⟨j', by
      have hi : i = idxE 0 0 Ψ.numEx j' := Fin.ext (by simp [idxE_val, j'])
      rw [hi, appAr3_idxE]⟩⟩) (fun l => ts l)) Ψ.matrix)

theorem sigma11PosEmpty_to_pi11_realize {L : Language.{u, v}} {free : ℕ}
    (Ψ : Sigma11PosFormula L free Fin.elim0 Fin.elim0)
    {M : Type w} [L.Structure M] (a : Fin free → M) :
    (sigma11PosEmpty_to_pi11 Ψ).Realize a ↔
      ¬ Ψ.Realize (fun i => i.elim0) (fun i => i.elim0) a := by
  let U0 : RelInterp (Fin.elim0 : Fin 0 → ℕ) M := fun i => i.elim0
  let S0 : RelInterp (Fin.elim0 : Fin 0 → ℕ) M := fun i => i.elim0
  rw [Pi11Formula.realize_def, Sigma11PosFormula.realize_def]
  have hLHS : (∀ R : RelInterp (sigma11PosEmpty_to_pi11 Ψ).arity M,
      @Formula.Realize (addRels L (sigma11PosEmpty_to_pi11 Ψ).arity) M
        (addRelsStruct M R) _ (sigma11PosEmpty_to_pi11 Ψ).matrix a) ↔
      ¬ ∃ E : RelInterp Ψ.arEx M,
        @Formula.Realize (addRels L Ψ.arEx) M (@addRelsStruct L Ψ.numEx Ψ.arEx M _ E) _
          (substBF (fun {k} i ts => by
            let j' : Fin Ψ.numEx := ⟨i.val, by omega⟩
            exact BoundedFormula.rel (.inr ⟨⟨j', by
              have hi : i = idxE 0 0 Ψ.numEx j' := Fin.ext (by simp [idxE_val, j'])
              rw [hi, appAr3_idxE]⟩⟩) (fun l => ts l)) Ψ.matrix) a := by
    constructor
    · rintro h ⟨E, hE⟩
      let _ : (addRels L Ψ.arEx).Structure M := @addRelsStruct L Ψ.numEx Ψ.arEx M _ E
      have hR : @Formula.Realize (addRels L Ψ.arEx) M
          (@addRelsStruct L Ψ.numEx Ψ.arEx M _ E) _
          (sigma11PosEmpty_to_pi11 Ψ).matrix a := h E
      change @BoundedFormula.Realize (addRels L Ψ.arEx) M
        (@addRelsStruct L Ψ.numEx Ψ.arEx M _ E) _ 0 (∼ _) a Fin.elim0 at hR
      exact BoundedFormula.realize_not.mp hR hE
    · intro h R
      let R' : RelInterp Ψ.arEx M := R
      let _ : (addRels L Ψ.arEx).Structure M := @addRelsStruct L Ψ.numEx Ψ.arEx M _ R'
      change @BoundedFormula.Realize (addRels L Ψ.arEx) M
        (@addRelsStruct L Ψ.numEx Ψ.arEx M _ R') _ 0 (∼ _) a Fin.elim0
      exact BoundedFormula.realize_not.mpr fun hR => h ⟨R', hR⟩
  rw [hLHS]
  refine not_congr (exists_congr fun E => ?_)
  exact substBF_realize (appInterp3 U0 S0 E) E a _ (fun {k} xs i ts => by
    let j' : Fin Ψ.numEx := ⟨i.val, by omega⟩
    have hi : i = idxE 0 0 Ψ.numEx j' := Fin.ext (by simp [idxE_val, j'])
    rw [mem_appInterp3_cast' U0 S0 E hi, mem_appInterp3_idxE]
    change ((fun l => _) ∈ E j') ↔ _
    refine iff_of_eq (congrArg (· ∈ E j') ?_)
    funext l; rfl) Ψ.matrix Fin.elim0

/-- **Theorem 4 (`thm4_soEhornR_equiv_pi11_finite`)** (`revisedhorn.tex:1266-1315`):
On all finite structures, every `SO-EHORN^r` formula is equivalent to a `Π¹₁` formula, and
conversely every `Π¹₁` formula is equivalent to an `SO-EHORN^r` formula. -/
theorem thm4_soEhornR_equiv_pi11_finite {L : Language.{u, v}} {free : ℕ} :
    (∀ Φ : SOEHORNFormula L free, Φ.IsEHORNR → ∃ Ψ : Pi11Formula L free,
      ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
        Φ.Realize a ↔ Ψ.Realize a) ∧
    (∀ Ψ : Pi11Formula L free, ∃ Φ : SOEHORNFormula L free, Φ.IsEHORNR ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Φ.Realize a ↔ Ψ.Realize a) := by
  refine ⟨fun Φ hEHORNR => ?_, fun Ψ => pi11_to_soEhornR.{u, v, w} Ψ⟩
  let cs := Φ.clauses.map ExtClause.ofEHORNClause
  have hValid : ∀ C ∈ cs, C.Valid Φ.quant := fun C hC => by
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    exact ExtClause.ofEHORNClause_valid (hEHORNR C₀ hC₀)
  let Ψpos := elimPrefix Φ.quant Φ.arity cs hValid
  refine ⟨sigma11PosEmpty_to_pi11 Ψpos, fun M _ _ a => ?_⟩
  rw [sigma11PosEmpty_to_pi11_realize, elimPrefix_sound]
  rw [not_not]
  refine evalPrefix_congr fun R => ?_
  simp only [cs, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun C _ => (ExtClause.ofEHORNClause_holds C R a).symm

/-- **Corollary 8 (`cor8_soEhornR_collapses_pi21_finite`)** (`revisedhorn.tex:1320-1322`):
On all finite structures, `SO-EHORN^r` collapses to its `Π²₁` prefix fragment `Π²₁-EHORN^r`. -/
theorem cor8_soEhornR_collapses_pi21_finite {L : Language.{u, v}} {free : ℕ}
    (Φ : SOEHORNFormula L free) (hEHORNR : Φ.IsEHORNR) :
    ∃ Φ' : SOEHORNFormula L free, Φ'.IsEHORNR ∧ Φ'.IsPi21 ∧
      ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
        Φ.Realize a ↔ Φ'.Realize a := by
  obtain ⟨Ψ, hΨ⟩ := (thm4_soEhornR_equiv_pi11_finite.{u, v, w}).1 Φ hEHORNR
  obtain ⟨Φ', hR', hPi21, hEq'⟩ := pi11_to_pi21EhornR.{u, v, w} Ψ
  exact ⟨Φ', hR', hPi21, fun M _ _ a => (hΨ M a).trans (hEq' M a).symm⟩

end MainFiniteTheorems

end Papers.arxiv_2209_04837

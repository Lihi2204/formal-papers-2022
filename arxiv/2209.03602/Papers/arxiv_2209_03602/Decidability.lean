module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03602.TarskiTransfer
public import Papers.arxiv_2209_03602.TransitionSystem
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
public import TauCeti.ModelTheory.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
# Decidability of TBSP via First-Order Theory of the Reals (Section 4.1)

This module formalizes the decidability results of Section 4 (`sec:complexity`,
`main.tex:1007-1015`) of *Template-based Program Synthesis using Stellensätze*
(`arXiv:2209.03602`):

1. **First-order theory of the reals & Tarski quantifier elimination (`main.tex:1011-1015`)**:
   - `SPTS.isSemialgebraic_solvableSet`: for any real-coefficient SPTS `Γ` with a valid cutset on
     a finite location set `L`, the set `{ tval | (Γ.instantiate tval).IsInductivelyValid }` of
     valid template valuations is semialgebraic (`TauCeti.IsSemialgebraic`).
   - `tbsp_firstOrder_qe`: constructs the explicit `∃ t₁ … t_m, ∀ v₁ … v_K, θ(t, v)` ordered-ring
     sentence of Equation (12) (`main.tex:1013`) from a quantifier-free Step 2 matrix `θ`, and
     applies Tarski–Seidenberg quantifier elimination (`TauCeti.exists_isQF_realize_iff` via
     `TauCeti.Geometry.RealAlgebraic.CAD.Existence`) to obtain an equivalent quantifier-free
     sentence `ψ` (`ψ.IsQF`).
2. **Computable zero-`Classical` decision procedure for rational SPTSs**:
   - `RationalSPTS` and `decideRationalTBSP : RationalSPTS → Bool` (fully computable, zero
     `Classical`), proved sound and complete (`decideRationalTBSP_eq_true_iff`) via our Hörmander–
     Tarski prenex decision procedure (`TarskiTransfer.decideSignPrenex_eq_true_iff`).

## Main definitions

* `Papers.arxiv_2209_03602.bindAll`: `k`-fold universal quantifier binder for first-order
  `BoundedFormula`s.
* `Papers.arxiv_2209_03602.RationalSPTS`, `decideRationalTBSP`: computable rational TBSP decider.

## Main results

* `Papers.arxiv_2209_03602.SPTS.isSemialgebraic_solvableSet`: the solution set of any SPTS with
  a valid cutset is semialgebraic.
* `Papers.arxiv_2209_03602.tbsp_firstOrder_qe`: Equation (12) first-order encoding and Tarski
  quantifier elimination over `ℝ`.
* `Papers.arxiv_2209_03602.decideRationalTBSP_eq_true_iff`: soundness and completeness of the
  computable rational TBSP decision procedure.
-/

namespace Papers.arxiv_2209_03602

open MvPolynomial FirstOrder FirstOrder.Language TauCeti

public section

/-! ### Part 1: First-Order Encoding (Equation 12) and Tarski Quantifier Elimination -/

section FirstOrderDecidability

/-- Combined real polynomial `SymPoly k m →+* MvPolynomial (Fin (m + k)) ℝ`, placing template
variables `t : Fin m` at `Fin.castAdd k` and program variables `x : Fin k` at `Fin.natAdd m`. -/
noncomputable def symPolyToCombined {k m : ℕ} :
    SymPoly k m →+* MvPolynomial (Fin (m + k)) ℝ :=
  MvPolynomial.eval₂Hom (MvPolynomial.rename (Fin.castAdd k)).toRingHom
    (fun i ↦ X (Fin.natAdd m i))

theorem eval_symPolyToCombined {k m : ℕ} (tval : Fin m → ℝ) (x : Fin k → ℝ) (p : SymPoly k m) :
    eval (Fin.append tval x) (symPolyToCombined p) = eval x (SymPoly.instantiate tval p) := by
  have hring : (eval (Fin.append tval x)).comp (symPolyToCombined (k := k) (m := m)) =
      (eval x).comp (SymPoly.instantiate tval) := by
    apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext'
      · ext r; simp [symPolyToCombined]
      · intro j; simp [symPolyToCombined]
    · intro i; simp [symPolyToCombined]
  exact RingHom.congr_fun hring p

/-- Symbolic transition chain in an `SPTS` (independent of template valuation). -/
@[expose] def SPTS.IsSymChain {n m : ℕ} {L : Type} (Γ : SPTS n m L) :
    L → L → List (SymTransition n m L) → Prop
  | src, dst, [] => src = dst
  | src, dst, τ :: rest => τ ∈ Γ.transitions ∧ τ.src = src ∧ Γ.IsSymChain τ.dst dst rest

/-- Internal vertices of a symbolic transition chain. -/
@[expose] def symInternalVertices {n m : ℕ} {L : Type} : List (SymTransition n m L) → List L
  | [] => []
  | [_] => []
  | τ :: rest => τ.dst :: symInternalVertices rest

/-- Symbolic basic path in `Γ` (independent of template valuation). -/
@[expose] def SPTS.IsSymBasicPath {n m : ℕ} {L : Type} (Γ : SPTS n m L) (src dst : L)
    (π : List (SymTransition n m L)) : Prop :=
  src ∈ Γ.cutset ∧ dst ∈ Γ.cutset ∧ Γ.IsSymChain src dst π ∧
    ∀ v ∈ symInternalVertices π, v ∉ Γ.cutset

private theorem symInternalVertices_eq {n m : ℕ} {L : Type} (tval : Fin m → ℝ) :
    ∀ π : List (SymTransition n m L),
      internalVertices (π.map (SymTransition.instantiate tval)) = symInternalVertices π
  | [] => rfl
  | [_] => rfl
  | τ :: τ₂ :: rest => by
    simp only [List.map_cons, internalVertices, symInternalVertices, SymTransition.instantiate]
    congr 1
    exact symInternalVertices_eq tval (τ₂ :: rest)

private theorem isChain_map_of_isSymChain {n m : ℕ} {L : Type} {Γ : SPTS n m L}
    (tval : Fin m → ℝ) :
    ∀ {src dst : L} {π : List (SymTransition n m L)},
      Γ.IsSymChain src dst π → (Γ.instantiate tval).IsChain src dst (π.map (·.instantiate tval))
  | _, _, [], h => h
  | _, _, τ :: _, ⟨hmem, hsrc, hrest⟩ =>
    ⟨List.mem_map.2 ⟨τ, hmem, rfl⟩, hsrc, isChain_map_of_isSymChain tval hrest⟩

private theorem exists_symChain_of_isChain {n m : ℕ} {L : Type} {Γ : SPTS n m L}
    (tval : Fin m → ℝ) :
    ∀ {src dst : L} {π : List (PTSTransition n L)},
      (Γ.instantiate tval).IsChain src dst π →
        ∃ πₛ : List (SymTransition n m L),
          Γ.IsSymChain src dst πₛ ∧ πₛ.map (·.instantiate tval) = π
  | _, _, [], h => ⟨[], h, rfl⟩
  | _, _, τ :: rest, ⟨hmem, hsrc, hrest⟩ => by
    simp only [SPTS.instantiate, List.mem_map] at hmem
    obtain ⟨τₛ, hτmem, rfl⟩ := hmem
    obtain ⟨restₛ, hrestₛ, rfl⟩ := exists_symChain_of_isChain tval hrest
    exact ⟨τₛ :: restₛ, ⟨hτmem, hsrc, hrestₛ⟩, rfl⟩

private theorem isBasicPath_iff_exists_symBasicPath {n m : ℕ} {L : Type} (Γ : SPTS n m L)
    (tval : Fin m → ℝ) (src dst : L) (π : List (PTSTransition n L)) :
    (Γ.instantiate tval).IsBasicPath src dst π ↔
      ∃ πₛ : List (SymTransition n m L),
        Γ.IsSymBasicPath src dst πₛ ∧ πₛ.map (·.instantiate tval) = π := by
  rw [PTS.isBasicPath_iff]
  constructor
  · rintro ⟨hsrc, hdst, hch, hno⟩
    obtain ⟨πₛ, hchₛ, rfl⟩ := exists_symChain_of_isChain tval hch
    refine ⟨πₛ, ⟨hsrc, hdst, hchₛ, fun v hv ↦ ?_⟩, rfl⟩
    rw [← symInternalVertices_eq tval] at hv
    exact hno v hv
  · rintro ⟨πₛ, ⟨hsrc, hdst, hchₛ, hnoₛ⟩, rfl⟩
    refine ⟨hsrc, hdst, isChain_map_of_isSymChain tval hchₛ, fun v hv ↦ ?_⟩
    rw [symInternalVertices_eq tval] at hv
    exact hnoₛ v hv

private theorem symBasicPath_length_le {n m : ℕ} {L : Type} [Fintype L] {Γ : SPTS n m L}
    (hcut : (Γ.instantiate (fun _ ↦ 0)).IsCutset) {src dst : L}
    {πₛ : List (SymTransition n m L)} (hbp : Γ.IsSymBasicPath src dst πₛ) :
    πₛ.length ≤ Fintype.card L + 1 := by
  have hbp0 :
      (Γ.instantiate (fun _ ↦ 0)).IsBasicPath src dst (πₛ.map (·.instantiate (fun _ ↦ 0))) :=
    (isBasicPath_iff_exists_symBasicPath Γ (fun _ ↦ 0) src dst _).2 ⟨πₛ, hbp, rfl⟩
  have hlen := hcut.basicPath_length_le hbp0
  simpa using hlen

private def symListsUpTo {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [ [] ]
  | k + 1 =>
    let prev := symListsUpTo xs k
    [] :: xs.flatMap (fun x ↦ prev.map (x :: ·))

private theorem mem_symListsUpTo {α : Type} {xs : List α} :
    ∀ {k : ℕ} {π : List α}, π.length ≤ k → (∀ x ∈ π, x ∈ xs) → π ∈ symListsUpTo xs k
  | 0, [], _, _ => by simp [symListsUpTo]
  | _ + 1, [], _, _ => by simp [symListsUpTo]
  | k + 1, x :: rest, hlen, hmem => by
    simp only [symListsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨x, hmem x (List.mem_cons_self ..), rest,
      mem_symListsUpTo (by simp at hlen; omega) fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy), rfl⟩

private theorem exists_list_symBasicPaths {n m : ℕ} {L : Type} [Finite L] {Γ : SPTS n m L}
    (hcut : (Γ.instantiate (fun _ ↦ 0)).IsCutset) :
    ∃ B : List (L × L × List (SymTransition n m L)),
      ∀ src dst πₛ, Γ.IsSymBasicPath src dst πₛ ↔ (src, dst, πₛ) ∈ B := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let allL : List L := Finset.univ.toList
  let cand : List (L × L × List (SymTransition n m L)) :=
    allL.flatMap fun src ↦
      allL.flatMap fun dst ↦
        (symListsUpTo Γ.transitions (Fintype.card L + 1)).map fun πₛ ↦ (src, dst, πₛ)
  refine ⟨cand.filter (fun p ↦ decide (Γ.IsSymBasicPath p.1 p.2.1 p.2.2)), fun src dst πₛ ↦ ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hbp
    refine ⟨?_, hbp⟩
    simp only [cand, List.mem_flatMap, List.mem_map, Prod.mk.injEq, allL, Finset.mem_toList,
      Finset.mem_univ, true_and]
    refine ⟨src, dst, πₛ, ?_, rfl, rfl, rfl⟩
    refine mem_symListsUpTo (symBasicPath_length_le hcut hbp) ?_
    have hch := hbp.2.2.1
    clear hbp
    induction πₛ generalizing src with
    | nil => intro _ h; exact False.elim (List.not_mem_nil h)
    | cons τ rest ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hch.1
      · exact ih τ.dst hch.2.2 x hx'
  · exact fun h ↦ h.2

private theorem isSemialgebraic_eval_ge {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    IsSemialgebraic { z : Fin N → ℝ | 0 ≤ eval z p } := by
  have heq : { z : Fin N → ℝ | 0 ≤ eval z p } =
      { z : Fin N → ℝ | eval z p = 0 } ∪ { z : Fin N → ℝ | 0 < eval z p } := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, le_iff_eq_or_lt, eq_comm]
  rw [heq]
  exact isSetAlgebra_setOf_isSemialgebraic.union_mem
    (isSemialgebraic_eval_eq_zero p) (isSemialgebraic_eval_pos p)

private theorem isSemialgebraic_symIneq {k m : ℕ} (e : SymIneq k m) :
    IsSemialgebraic { z : Fin (m + k) → ℝ |
      (e.instantiate (z ∘ Fin.castAdd k)).Satisfies (z ∘ Fin.natAdd m) } := by
  have heq : { z : Fin (m + k) → ℝ |
      (e.instantiate (z ∘ Fin.castAdd k)).Satisfies (z ∘ Fin.natAdd m) } =
      { z : Fin (m + k) → ℝ | e.op.holds (eval z (symPolyToCombined e.poly)) } := by
    ext z
    simp only [Set.mem_ofPred_eq, PolyIneq.satisfies_iff, SymIneq.instantiate_poly,
      SymIneq.instantiate_op]
    have hsplit : Fin.append (z ∘ Fin.castAdd k) (z ∘ Fin.natAdd m) = z := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]; rfl
    rw [← eval_symPolyToCombined, hsplit]
  rw [heq]
  cases e.op with
  | ge => exact isSemialgebraic_eval_ge (symPolyToCombined e.poly)
  | gt => exact isSemialgebraic_eval_pos (symPolyToCombined e.poly)

private theorem isSemialgebraic_symCube {k m : ℕ} (c : SymCube k m) :
    IsSemialgebraic { z : Fin (m + k) → ℝ |
      PolyCube.eval (z ∘ Fin.natAdd m) (c.map (·.instantiate (z ∘ Fin.castAdd k))) } := by
  induction c with
  | nil =>
    have heq : { z : Fin (m + k) → ℝ | PolyCube.eval (z ∘ Fin.natAdd m) [] } = Set.univ := by
      ext z; simp
    simp only [List.map_nil]
    rw [heq]
    exact isSetAlgebra_setOf_isSemialgebraic.univ_mem
  | cons e rest ih =>
    have heq : { z : Fin (m + k) → ℝ |
        PolyCube.eval (z ∘ Fin.natAdd m)
          ((e :: rest).map (·.instantiate (z ∘ Fin.castAdd k))) } =
        { z : Fin (m + k) → ℝ |
          (e.instantiate (z ∘ Fin.castAdd k)).Satisfies (z ∘ Fin.natAdd m) } ∩
        { z : Fin (m + k) → ℝ |
          PolyCube.eval (z ∘ Fin.natAdd m)
            (rest.map (·.instantiate (z ∘ Fin.castAdd k))) } := by
      ext z; simp
    rw [heq]
    exact isSetAlgebra_setOf_isSemialgebraic.inter_mem (isSemialgebraic_symIneq e) ih

private theorem isSemialgebraic_symDNF {k m : ℕ} (d : SymDNF k m) :
    IsSemialgebraic { z : Fin (m + k) → ℝ |
      PolyDNF.eval (z ∘ Fin.natAdd m) (SymDNF.instantiate (z ∘ Fin.castAdd k) d) } := by
  induction d with
  | nil =>
    have heq : { z : Fin (m + k) → ℝ |
        PolyDNF.eval (z ∘ Fin.natAdd m) (SymDNF.instantiate (z ∘ Fin.castAdd k) []) } = ∅ := by
      ext z; simp
    rw [heq]
    exact isSetAlgebra_setOf_isSemialgebraic.empty_mem
  | cons c rest ih =>
    have heq : { z : Fin (m + k) → ℝ |
        PolyDNF.eval (z ∘ Fin.natAdd m)
          (SymDNF.instantiate (z ∘ Fin.castAdd k) (c :: rest)) } =
        { z : Fin (m + k) → ℝ |
          PolyCube.eval (z ∘ Fin.natAdd m)
            (c.map (·.instantiate (z ∘ Fin.castAdd k))) } ∪
        { z : Fin (m + k) → ℝ |
          PolyDNF.eval (z ∘ Fin.natAdd m)
            (SymDNF.instantiate (z ∘ Fin.castAdd k) rest) } := by
      ext z; simp
    rw [heq]
    exact isSetAlgebra_setOf_isSemialgebraic.union_mem (isSemialgebraic_symCube c) ih

private theorem isSemialgebraic_symPathCond {n m : ℕ} {L : Type} (Γ : SPTS n m L)
    (src dst : L) (πₛ : List (SymTransition n m L)) :
    IsSemialgebraic { z : Fin (m + (πₛ.length + 1) * n) → ℝ |
      (PolyDNF.eval (z ∘ Fin.natAdd m ∘ stateVar (n := n) (m := πₛ.length) 0)
          (SymDNF.instantiate (z ∘ Fin.castAdd _) (Γ.inv src)) ∧
        ∀ i : Fin πₛ.length,
          PolyDNF.eval (z ∘ Fin.natAdd m ∘ stepVar (n := n) (m := πₛ.length) i)
            (SymDNF.instantiate (z ∘ Fin.castAdd _) (πₛ[i.1].rel))) →
      PolyDNF.eval (z ∘ Fin.natAdd m ∘ stateVar (n := n) (m := πₛ.length) (Fin.last πₛ.length))
        (SymDNF.instantiate (z ∘ Fin.castAdd _) (Γ.inv dst)) } := by
  have hmap : ∀ {r : ℕ} (idx : Fin r → Fin ((πₛ.length + 1) * n)) (d : SymDNF r m),
      IsSemialgebraic { z : Fin (m + (πₛ.length + 1) * n) → ℝ |
        PolyDNF.eval (z ∘ Fin.natAdd m ∘ idx) (SymDNF.instantiate (z ∘ Fin.castAdd _) d) } := by
    intro r idx d
    let h : Fin (m + r) → Fin (m + (πₛ.length + 1) * n) :=
      fun i ↦ Fin.addCases (Fin.castAdd _) (fun j ↦ Fin.natAdd m (idx j)) i
    have hpre := (isSemialgebraic_symDNF d).preimage_comp h
    convert hpre using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have h1 : (z ∘ h) ∘ Fin.castAdd r = z ∘ Fin.castAdd ((πₛ.length + 1) * n) := by
      ext i; simp [h]
    have h2 : (z ∘ h) ∘ Fin.natAdd m = z ∘ Fin.natAdd m ∘ idx := by
      ext j; simp [h]
    rw [h1, h2]
  have hpre := hmap (stateVar (n := n) (m := πₛ.length) 0) (Γ.inv src)
  have hsteps : IsSemialgebraic { z : Fin (m + (πₛ.length + 1) * n) → ℝ |
      ∀ i : Fin πₛ.length,
        PolyDNF.eval (z ∘ Fin.natAdd m ∘ stepVar (n := n) (m := πₛ.length) i)
          (SymDNF.instantiate (z ∘ Fin.castAdd _) (πₛ[i.1].rel)) } := by
    have heq : { z : Fin (m + (πₛ.length + 1) * n) → ℝ |
        ∀ i : Fin πₛ.length,
          PolyDNF.eval (z ∘ Fin.natAdd m ∘ stepVar (n := n) (m := πₛ.length) i)
            (SymDNF.instantiate (z ∘ Fin.castAdd _) (πₛ[i.1].rel)) } =
        ⋂ i ∈ (Finset.univ : Finset (Fin πₛ.length)),
          { z : Fin (m + (πₛ.length + 1) * n) → ℝ |
            PolyDNF.eval (z ∘ Fin.natAdd m ∘ stepVar (n := n) (m := πₛ.length) i)
              (SymDNF.instantiate (z ∘ Fin.castAdd _) (πₛ[i.1].rel)) } := by
      ext z; simp
    rw [heq]
    exact isSetAlgebra_setOf_isSemialgebraic.biInter_mem Finset.univ fun i _ ↦
      hmap (stepVar (n := n) (m := πₛ.length) i) (πₛ[i.1].rel)
  have hpost := hmap (stateVar (n := n) (m := πₛ.length) (Fin.last πₛ.length)) (Γ.inv dst)
  have himp : { z : Fin (m + (πₛ.length + 1) * n) → ℝ |
      (PolyDNF.eval (z ∘ Fin.natAdd m ∘ stateVar (n := n) (m := πₛ.length) 0)
          (SymDNF.instantiate (z ∘ Fin.castAdd _) (Γ.inv src)) ∧
        ∀ i : Fin πₛ.length,
          PolyDNF.eval (z ∘ Fin.natAdd m ∘ stepVar (n := n) (m := πₛ.length) i)
            (SymDNF.instantiate (z ∘ Fin.castAdd _) (πₛ[i.1].rel))) →
      PolyDNF.eval (z ∘ Fin.natAdd m ∘ stateVar (n := n) (m := πₛ.length) (Fin.last πₛ.length))
        (SymDNF.instantiate (z ∘ Fin.castAdd _) (Γ.inv dst)) } =
      ({ z | PolyDNF.eval (z ∘ Fin.natAdd m ∘ stateVar (n := n) (m := πₛ.length) 0)
          (SymDNF.instantiate (z ∘ Fin.castAdd _) (Γ.inv src)) } ∩
       { z | ∀ i : Fin πₛ.length,
          PolyDNF.eval (z ∘ Fin.natAdd m ∘ stepVar (n := n) (m := πₛ.length) i)
            (SymDNF.instantiate (z ∘ Fin.castAdd _) (πₛ[i.1].rel)) })ᶜ ∪
      { z | PolyDNF.eval
          (z ∘ Fin.natAdd m ∘ stateVar (n := n) (m := πₛ.length) (Fin.last πₛ.length))
          (SymDNF.instantiate (z ∘ Fin.castAdd _) (Γ.inv dst)) } := by
    ext z; simp [imp_iff_not_or]
  rw [himp]
  exact isSetAlgebra_setOf_isSemialgebraic.union_mem
    (isSetAlgebra_setOf_isSemialgebraic.compl_mem
      (isSetAlgebra_setOf_isSemialgebraic.inter_mem hpre hsteps)) hpost

private theorem symPathCond_holds_iff_inductive {n m : ℕ} {L : Type} (Γ : SPTS n m L)
    (tval : Fin m → ℝ) (src dst : L) (πₛ : List (SymTransition n m L)) :
    (∀ v v' : Fin n → ℝ,
      PolyDNF.eval v ((Γ.instantiate tval).inv src) →
      PTS.PathRel (πₛ.map (·.instantiate tval)) v v' →
      PolyDNF.eval v' ((Γ.instantiate tval).inv dst)) ↔
    ∀ x : Fin ((πₛ.length + 1) * n) → ℝ,
      (PolyDNF.eval (x ∘ stateVar (n := n) (m := πₛ.length) 0)
          (SymDNF.instantiate tval (Γ.inv src)) ∧
        ∀ i : Fin πₛ.length,
          PolyDNF.eval (x ∘ stepVar (n := n) (m := πₛ.length) i)
            (SymDNF.instantiate tval (πₛ[i.1].rel))) →
      PolyDNF.eval (x ∘ stateVar (n := n) (m := πₛ.length) (Fin.last πₛ.length))
        (SymDNF.instantiate tval (Γ.inv dst)) := by
  have htraj : ∀ (p : List (SymTransition n m L)) (v v' : Fin n → ℝ),
      PTS.PathRel (p.map (·.instantiate tval)) v v' ↔
        ∃ x : Fin ((p.length + 1) * n) → ℝ,
          x ∘ stateVar (n := n) (m := p.length) 0 = v ∧
          x ∘ stateVar (n := n) (m := p.length) (Fin.last p.length) = v' ∧
          ∀ i : Fin p.length,
            PolyDNF.eval (x ∘ stepVar (n := n) (m := p.length) i)
              (SymDNF.instantiate tval (p[i.1].rel)) := by
    intro p
    induction p with
    | nil =>
      intro v v'
      simp only [List.map_nil, PTS.pathRel_nil, List.length_nil]
      constructor
      · rintro rfl
        refine ⟨v ∘ finCongr (by omega), ?_, ?_, fun i ↦ Fin.elim0 i⟩
        · ext j; simp only [Function.comp_apply]; congr 1; ext; simp
        · ext j; simp only [Function.comp_apply]; congr 1; ext; simp
      · rintro ⟨x, hv, hv', _⟩
        rw [← hv, ← hv']; rfl
    | cons τ rest ih =>
      intro v v'
      simp only [List.map_cons, PTS.pathRel_cons]
      have hmul_cons : ((τ :: rest).length + 1) * n = (rest.length + 1) * n + n := by
        simp only [List.length_cons]; ring
      constructor
      · rintro ⟨w, hτ, hrest⟩
        obtain ⟨x, hx0, hxl, hxst⟩ := (ih w v').1 hrest
        let X : Fin (((τ :: rest).length + 1) * n) → ℝ := fun idx ↦
          if h : idx.1 < n then v ⟨idx.1, h⟩
          else x ⟨idx.1 - n, by have hlt := idx.2; omega⟩
        refine ⟨X, ?_, ?_, ?_⟩
        · ext j; simp [X, j.2]
        · ext j
          have hn_le : n ≤ (rest.length + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
          have hge : ¬ ((rest.length + 1) * n + j.1 < n) := by omega
          simp only [Function.comp_apply, X, stateVar_val, List.length_cons, Fin.val_last, hge,
            ↓reduceDIte]
          have hsub : (rest.length + 1) * n + j.1 - n = rest.length * n + j.1 := by
            have : (rest.length + 1) * n = rest.length * n + n := by ring
            omega
          rw [← hxl]; simp only [Function.comp_apply]
          congr 1; ext; simp only [stateVar_val, Fin.val_last]; exact hsub
        · intro ⟨i, hi⟩
          cases i with
          | zero =>
            have hstep0 : X ∘ stepVar (n := n) (m := (τ :: rest).length) ⟨0, hi⟩ =
                Fin.append v w := by
              ext j
              refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
              · simp [X, a.2]
              · simp only [Function.comp_apply, stepVar_natAdd, Fin.append_right, X, stateVar_val,
                  Fin.val_succ, zero_add, one_mul]
                have hge : ¬ (n + b.1 < n) := by omega
                rw [dite_eq_right hge, ← hx0]
                simp only [Function.comp_apply]
                congr 1; ext; simp only [stateVar_val, Fin.val_zero, zero_mul, zero_add]; omega
            rw [hstep0]; exact hτ
          | succ i =>
            have hi' : i < rest.length := by simp only [List.length_cons] at hi; omega
            have hstepi : X ∘ stepVar (n := n) (m := (τ :: rest).length) ⟨i + 1, hi⟩ =
                x ∘ stepVar (n := n) (m := rest.length) ⟨i, hi'⟩ := by
              ext j
              refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
              · simp only [Function.comp_apply, stepVar_castAdd, X, stateVar_val,
                  Fin.val_castSucc]
                have hge : ¬ ((i + 1) * n + a.1 < n) := by
                  have : n ≤ (i + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos i)
                  omega
                rw [dite_eq_right hge]
                congr 1; ext; simp only [stateVar_val, Fin.val_castSucc]
                have : (i + 1) * n = i * n + n := by ring
                omega
              · simp only [Function.comp_apply, stepVar_natAdd, X, stateVar_val, Fin.val_succ]
                have hge : ¬ ((i + 1 + 1) * n + b.1 < n) := by
                  have : n ≤ (i + 1 + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos _)
                  omega
                rw [dite_eq_right hge]
                congr 1; ext; simp only [stateVar_val, Fin.val_succ]
                have : (i + 1 + 1) * n = (i + 1) * n + n := by ring
                omega
            rw [hstepi]; exact hxst ⟨i, hi'⟩
      · rintro ⟨X, hX0, hXl, hXst⟩
        let w : Fin n → ℝ := X ∘ stateVar (n := n) (m := (τ :: rest).length) ⟨1, by simp⟩
        refine ⟨w, ?_, ?_⟩
        · have hstep0 : Fin.append v w =
              X ∘ stepVar (n := n) (m := (τ :: rest).length) ⟨0, by simp⟩ := by
            ext j
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
            · rw [Fin.append_left, ← hX0]; simp
            · simp only [Fin.append_right, Function.comp_apply, w, stepVar_natAdd]
              congr 1
          rw [hstep0]; exact hXst ⟨0, by simp⟩
        · rw [ih w v']
          let x : Fin ((rest.length + 1) * n) → ℝ := fun idx ↦
            X ⟨n + idx.1, by have hlt := idx.2; omega⟩
          refine ⟨x, ?_, ?_, ?_⟩
          · ext j
            simp only [Function.comp_apply, x, w, stateVar_val, Fin.val_zero, zero_mul, zero_add]
            congr 1; ext; simp
          · ext j
            rw [← hXl]
            simp only [Function.comp_apply, x, stateVar_val, List.length_cons, Fin.val_last]
            congr 1; ext; simp only [stateVar_val, Fin.val_last]; ring
          · intro ⟨i, hi⟩
            have hstepi : x ∘ stepVar (n := n) (m := rest.length) ⟨i, hi⟩ =
                X ∘ stepVar (n := n) (m := (τ :: rest).length) ⟨i + 1, by simp; omega⟩ := by
              ext j
              refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
              · simp only [Function.comp_apply, stepVar_castAdd, x, stateVar_val]
                congr 1; ext; simp only [stateVar_val, Fin.val_castSucc]; ring
              · simp only [Function.comp_apply, stepVar_natAdd, x, stateVar_val]
                congr 1; ext; simp only [stateVar_val, Fin.val_succ]; ring
            rw [hstepi]; exact hXst ⟨i + 1, by simp; omega⟩
  constructor
  · intro h x ⟨hsrc, hst⟩
    refine h (x ∘ stateVar 0) (x ∘ stateVar (Fin.last πₛ.length)) hsrc ?_
    exact (htraj πₛ _ _).2 ⟨x, rfl, rfl, hst⟩
  · intro h v v' hsrc hrel
    obtain ⟨x, rfl, rfl, hst⟩ := (htraj πₛ v v').1 hrel
    exact h x ⟨hsrc, hst⟩

/-- Bind the last `k` bound variables of a first-order formula with universal quantifiers `∀`. -/
@[expose] def bindAll {L : Language} {α : Type*} {m : ℕ} :
    ∀ k : ℕ, L.BoundedFormula α (m + k) → L.BoundedFormula α m
  | 0, φ => φ
  | k + 1, φ => bindAll k φ.all

private theorem append_snoc_eq {M : Type*} {m k : ℕ} (xs : Fin m → M) (ys : Fin k → M) (a : M) :
    Fin.append xs (Fin.snoc ys a) = Fin.snoc (Fin.append xs ys) a := by
  ext ⟨i, hi⟩
  by_cases hlt : i < m
  · have hmk : i < m + k := by omega
    have hL : (⟨i, hi⟩ : Fin (m + (k + 1))) = Fin.castAdd (k + 1) ⟨i, hlt⟩ := by ext; rfl
    have hR : (⟨i, hi⟩ : Fin (m + (k + 1))) = Fin.castSucc ⟨i, hmk⟩ := by ext; rfl
    have hR2 : (⟨i, hmk⟩ : Fin (m + k)) = Fin.castAdd k ⟨i, hlt⟩ := by ext; rfl
    conv_lhs => rw [hL, Fin.append_left]
    conv_rhs => rw [hR, Fin.snoc_castSucc, hR2, Fin.append_left]
  · by_cases hlast : i = m + k
    · subst hlast
      have hL : (⟨m + k, hi⟩ : Fin (m + (k + 1))) = Fin.natAdd m (Fin.last k) := by ext; rfl
      have hR : (⟨m + k, hi⟩ : Fin (m + (k + 1))) = Fin.last (m + k) := by ext; rfl
      rw [hL, Fin.append_right, Fin.snoc_last, ← hL, hR]
      exact (Fin.snoc_last (α := fun _ ↦ M) a (Fin.append xs ys)).symm
    · have hmk : i < m + k := by omega
      have hL : (⟨i, hi⟩ : Fin (m + (k + 1))) = Fin.natAdd m (Fin.castSucc ⟨i - m, by omega⟩) := by
        ext; simp; omega
      have hR : (⟨i, hi⟩ : Fin (m + (k + 1))) = Fin.castSucc ⟨i, hmk⟩ := by ext; rfl
      have hR2 : (⟨i, hmk⟩ : Fin (m + k)) = Fin.natAdd m ⟨i - m, by omega⟩ := by
        ext; simp; omega
      conv_lhs => rw [hL, Fin.append_right, Fin.snoc_castSucc]
      conv_rhs => rw [hR, Fin.snoc_castSucc, hR2, Fin.append_right]

theorem realize_bindAll {L : Language} {M : Type*} [L.Structure M] {α : Type*} {m : ℕ} :
    ∀ {k : ℕ} (φ : L.BoundedFormula α (m + k)) (v : α → M) (xs : Fin m → M),
      (bindAll k φ).Realize v xs ↔ ∀ ys : Fin k → M, φ.Realize v (Fin.append xs ys)
  | 0, φ, v, xs => by
    simp only [bindAll]
    have h : Fin.append xs (Fin.elim0 : Fin 0 → M) = xs := by
      ext i; exact Fin.append_left xs Fin.elim0 i
    exact ⟨fun hφ ys ↦ by convert hφ; exact (Subsingleton.elim ys Fin.elim0).symm ▸ h,
      fun hall ↦ by simpa [h] using hall Fin.elim0⟩
  | k + 1, φ, v, xs => by
    simp only [bindAll, realize_bindAll, BoundedFormula.realize_all]
    constructor
    · intro h ys
      have hy := h (Fin.init ys) (ys (Fin.last k))
      rw [← append_snoc_eq, Fin.snoc_init_self] at hy
      exact hy
    · intro h ys a
      rw [← append_snoc_eq]
      exact h (Fin.snoc ys a)

/-- Compatibility instance viewing `ℝ` as a `FirstOrder.Ring.CompatibleRing`. -/
local instance instCompatibleRingReal : FirstOrder.Ring.CompatibleRing ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ

/-- Order language structure on `ℝ` for first-order ordered-ring formulas. -/
local instance instOrderStructureReal : FirstOrder.Language.order.Structure ℝ :=
  FirstOrder.Language.orderStructure ℝ

/-- Step 2 produces a quantifier-free matrix `θ` in `m + K` variables (using only Boolean
combinations of polynomial inequalities, before any quantifier elimination) such that
inductive validity at `tval` holds iff
`∀ v : Fin K → ℝ, θ.Realize (Sum.elim id (Fin.append tval v))`. -/
private theorem exists_step2_qf_matrix {n m : ℕ} {L : Type} [Finite L]
    (Γ : SPTS n m L) (hcut : ∀ tval, (Γ.instantiate tval).IsCutset) :
    ∃ (K : ℕ) (θ : (Language.ring.sum Language.order).Formula (ℝ ⊕ Fin (m + K))),
      θ.IsQF ∧
      ∀ tval : Fin m → ℝ,
        (Γ.instantiate tval).IsInductivelyValid ↔
          ∀ ys : Fin K → ℝ, θ.Realize (Sum.elim id (Fin.append tval ys)) := by
  classical
  obtain ⟨B, hB⟩ := exists_list_symBasicPaths (hcut (fun _ ↦ 0))
  let K : ℕ := B.foldl (fun acc bp ↦ max acc ((bp.2.2.length + 1) * n)) 0
  have hK_le : ∀ bp ∈ B, (bp.2.2.length + 1) * n ≤ K := by
    have hfold : ∀ (l : List (L × L × List (SymTransition n m L))) (acc : ℕ),
        acc ≤ l.foldl (fun a bp ↦ max a ((bp.2.2.length + 1) * n)) acc ∧
        ∀ bp ∈ l, (bp.2.2.length + 1) * n ≤
          l.foldl (fun a bp ↦ max a ((bp.2.2.length + 1) * n)) acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
      | cons a l ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc ((a.2.2.length + 1) * n))
        refine ⟨le_trans (le_max_left _ _) h1, fun bp hbp ↦ ?_⟩
        rcases List.mem_cons.1 hbp with rfl | hbp'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 bp hbp'
    exact (hfold B 0).2
  let embed : ∀ bp ∈ B, Fin (m + (bp.2.2.length + 1) * n) → Fin (m + K) := fun bp hbp i ↦
    Fin.addCases (Fin.castAdd K) (fun j ↦ Fin.natAdd m (Fin.castLE (hK_le bp hbp) j)) i
  let S_bp : ∀ bp ∈ B, Set (Fin (m + K) → ℝ) := fun bp hbp ↦
    (fun z : Fin (m + K) → ℝ ↦ z ∘ embed bp hbp) ⁻¹'
      { w : Fin (m + (bp.2.2.length + 1) * n) → ℝ |
        (PolyDNF.eval (w ∘ Fin.natAdd m ∘ stateVar (n := n) (m := bp.2.2.length) 0)
            (SymDNF.instantiate (w ∘ Fin.castAdd _) (Γ.inv bp.1)) ∧
          ∀ i : Fin bp.2.2.length,
            PolyDNF.eval (w ∘ Fin.natAdd m ∘ stepVar (n := n) (m := bp.2.2.length) i)
              (SymDNF.instantiate (w ∘ Fin.castAdd _) (bp.2.2[i.1].rel))) →
        PolyDNF.eval
          (w ∘ Fin.natAdd m ∘ stateVar (n := n) (m := bp.2.2.length) (Fin.last bp.2.2.length))
          (SymDNF.instantiate (w ∘ Fin.castAdd _) (Γ.inv bp.2.1)) }
  have hS_bp : ∀ bp (hbp : bp ∈ B), IsSemialgebraic (S_bp bp hbp) := fun bp hbp ↦
    (isSemialgebraic_symPathCond Γ bp.1 bp.2.1 bp.2.2).preimage_comp (embed bp hbp)
  let S_matrix : Set (Fin (m + K) → ℝ) := ⋂ bp : { p // p ∈ B }, S_bp bp.1 bp.2
  have hS_matrix : IsSemialgebraic S_matrix := by
    have heq : S_matrix = ⋂ bp ∈ (B.attach.toFinset), S_bp bp.1 bp.2 := by
      ext z; simp [S_matrix]
    rw [heq]
    exact isSetAlgebra_setOf_isSemialgebraic.biInter_mem _ fun bp _ ↦ hS_bp bp.1 bp.2
  obtain ⟨θ, hθ_qf, hθ_eq⟩ := isSemialgebraic_iff_exists_isQF.1 hS_matrix
  refine ⟨K, θ, hθ_qf, fun tval ↦ ?_⟩
  have hθ_app : ∀ ys : Fin K → ℝ,
      θ.Realize (Sum.elim id (Fin.append tval ys)) ↔ Fin.append tval ys ∈ S_matrix := fun ys ↦ by
    have := Set.ext_iff.1 hθ_eq (Fin.append tval ys)
    simpa using this.symm
  simp_rw [hθ_app]
  rw [PTS.isInductivelyValid_iff]
  constructor
  · intro hind ys
    refine Set.mem_iInter.2 fun ⟨⟨src, dst, πₛ⟩, hmemB⟩ ↦ ?_
    have hbpₛ : Γ.IsSymBasicPath src dst πₛ := (hB src dst πₛ).2 hmemB
    have hbp : (Γ.instantiate tval).IsBasicPath src dst (πₛ.map (·.instantiate tval)) :=
      (isBasicPath_iff_exists_symBasicPath Γ tval src dst _).2 ⟨πₛ, hbpₛ, rfl⟩
    have hcond := (symPathCond_holds_iff_inductive Γ tval src dst πₛ).1
      (fun v v' hsrc hrel ↦ hind src dst _ hbp v v' hsrc hrel)
    have h1 : (Fin.append tval ys ∘ embed (src, dst, πₛ) hmemB) ∘ Fin.castAdd _ = tval := by
      ext a; simp [embed]
    have h2 : (Fin.append tval ys ∘ embed (src, dst, πₛ) hmemB) ∘ Fin.natAdd m =
        ys ∘ Fin.castLE (hK_le (src, dst, πₛ) hmemB) := by
      ext b; simp [embed]
    simp only [S_bp, Set.mem_preimage, Set.mem_ofPred_eq, h1, ← Function.comp_assoc, h2]
    exact hcond (ys ∘ Fin.castLE (hK_le (src, dst, πₛ) hmemB))
  · intro hall src dst π hbp v v' hsrc hrel
    obtain ⟨πₛ, hbpₛ, rfl⟩ := (isBasicPath_iff_exists_symBasicPath Γ tval src dst π).1 hbp
    have hmemB : (src, dst, πₛ) ∈ B := (hB src dst πₛ).1 hbpₛ
    refine (symPathCond_holds_iff_inductive Γ tval src dst πₛ).2 (fun x hx ↦ ?_) v v' hsrc hrel
    let ys : Fin K → ℝ := fun j ↦
      if h : j.1 < (πₛ.length + 1) * n then x ⟨j.1, h⟩ else 0
    have hmem := Set.mem_iInter.1 (hall ys) ⟨(src, dst, πₛ), hmemB⟩
    have hcomp_w : Fin.append tval ys ∘ embed (src, dst, πₛ) hmemB = Fin.append tval x := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · simp [embed]
      · simp [embed, ys, b.2]
    have h1 : (Fin.append tval ys ∘ embed (src, dst, πₛ) hmemB) ∘ Fin.castAdd _ = tval := by
      rw [hcomp_w]; ext a; simp
    have h2 : (Fin.append tval ys ∘ embed (src, dst, πₛ) hmemB) ∘ Fin.natAdd m = x := by
      rw [hcomp_w]; ext b; simp
    simp only [S_bp, Set.mem_preimage, Set.mem_ofPred_eq, h1, ← Function.comp_assoc, h2] at hmem
    exact hmem hx

/-- **Semialgebraicity of the SPTS solution set**: for any SPTS `Γ : SPTS n m L` on a finite
location set `L` with a valid cutset, the set of template valuations making `Γ` inductively valid
is semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem SPTS.isSemialgebraic_solvableSet {n m : ℕ} {L : Type} [Finite L]
    (Γ : SPTS n m L) (hcut : ∀ tval, (Γ.instantiate tval).IsCutset) :
    IsSemialgebraic { tval : Fin m → ℝ | (Γ.instantiate tval).IsInductivelyValid } := by
  obtain ⟨K, θ, _, hθ⟩ := exists_step2_qf_matrix Γ hcut
  let g : ℝ ⊕ Fin (m + K) → (ℝ ⊕ Fin m) ⊕ Fin K := fun s ↦
    match s with
    | Sum.inl r => Sum.inl (Sum.inl r)
    | Sum.inr i =>
      Fin.addCases (fun t : Fin m ↦ Sum.inl (Sum.inr t)) (fun y : Fin K ↦ Sum.inr y) i
  let ψ_t : (Language.ring.sum Language.order).Formula (ℝ ⊕ Fin m) :=
    (BoundedFormula.relabel g θ).alls
  have hreal_t : ∀ tval : Fin m → ℝ,
      ψ_t.Realize (Sum.elim id tval) ↔ (Γ.instantiate tval).IsInductivelyValid := by
    intro tval
    rw [hθ tval]
    simp only [ψ_t, BoundedFormula.realize_alls, BoundedFormula.realize_relabel]
    refine forall_congr' fun ys ↦ ?_
    have hys0 : ys ∘ Fin.castAdd 0 = ys := by ext i; rfl
    have hcomp : Sum.elim (Sum.elim id tval) ys ∘ g = Sum.elim id (Fin.append tval ys) := by
      ext (r | i)
      · rfl
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp [g]
    rw [hys0, hcomp, Formula.Realize]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  have hset : { tval : Fin m → ℝ | (Γ.instantiate tval).IsInductivelyValid } =
      { tval : Fin m → ℝ | ψ_t.Realize (Sum.elim id tval) } := by
    ext tval; exact (hreal_t tval).symm
  rw [hset]
  exact ψ_t.isSemialgebraic_setOf_realize_sumElim id

/-- **First-order encoding (Equation 12, `main.tex:1013`) and Tarski quantifier elimination**:
for any SPTS `Γ : SPTS n m L` on a finite location set `L` with a valid cutset:
1. There exists a quantifier-free ordered-ring matrix `θ` in `m` template variables and `K`
   program variables (constructed directly from Step 2) such that the `∃^m ∀^K` sentence
   `φ := (bindAll K θ).exs` realizes `Γ.IsSolvable`, and
2. By Tarski–Seidenberg quantifier elimination (`TauCeti.exists_isQF_realize_iff`), `Γ.IsSolvable`
   is equivalent to a quantifier-free sentence `ψ` (`ψ.IsQF`) with parameters in `ℝ`. -/
theorem tbsp_firstOrder_qe {n m : ℕ} {L : Type} [Finite L]
    (Γ : SPTS n m L) (hcut : ∀ tval, (Γ.instantiate tval).IsCutset) :
    (∃ (K : ℕ) (θ : (Language.ring.sum Language.order).BoundedFormula (ℝ ⊕ Empty) (m + K)),
      θ.IsQF ∧
      (Γ.IsSolvable ↔ (bindAll K θ).exs.Realize (Sum.elim id Empty.elim))) ∧
    (∃ ψ : (Language.ring.sum Language.order).Formula (ℝ ⊕ Empty),
      ψ.IsQF ∧ (Γ.IsSolvable ↔ ψ.Realize (Sum.elim id Empty.elim))) := by
  obtain ⟨K, θ₀, hθ₀_qf, hθ₀_iff⟩ := exists_step2_qf_matrix Γ hcut
  let g : ℝ ⊕ Fin (m + K) → (ℝ ⊕ Empty) ⊕ Fin (m + K) :=
    Sum.map (Sum.inl : ℝ → ℝ ⊕ Empty) id
  let θ : (Language.ring.sum Language.order).BoundedFormula (ℝ ⊕ Empty) (m + K) :=
    BoundedFormula.relabel g θ₀
  have hθ_qf : θ.IsQF := hθ₀_qf.relabel g
  have hφ_iff : Γ.IsSolvable ↔ (bindAll K θ).exs.Realize (Sum.elim id Empty.elim) := by
    rw [SPTS.isSolvable_iff, BoundedFormula.realize_exs]
    refine exists_congr fun tval ↦ ?_
    rw [hθ₀_iff tval, realize_bindAll]
    refine forall_congr' fun ys ↦ ?_
    simp only [θ, BoundedFormula.realize_relabel]
    have hcast0 : Fin.append tval ys ∘ Fin.castAdd 0 = Fin.append tval ys := by ext i; rfl
    have hcomp : Sum.elim (Sum.elim id Empty.elim) (Fin.append tval ys) ∘ g =
        Sum.elim id (Fin.append tval ys) := by
      ext (r | i) <;> rfl
    rw [hcast0, hcomp, Formula.Realize]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  obtain ⟨ψ, hψ_qf, hψ_iff⟩ := exists_isQF_realize_iff (bindAll K θ).exs
  exact ⟨⟨K, θ, hθ_qf, hφ_iff⟩, ⟨ψ, hψ_qf, hφ_iff.trans (hψ_iff Empty.elim)⟩⟩

end FirstOrderDecidability

/-! ### Part 2: Computable Decision Procedure for Rational SPTSs -/

section ComputableRationalTBSP

/-- A rational symbolic inequality `p(x, t) ⋈ 0` with `n` program variables (indices `0 .. n-1`)
and `m` template variables (indices `n .. n+m-1`). -/
@[ext]
structure RatSymIneq (n m : ℕ) where
  /-- Rational polynomial in `n + m` variables. -/
  poly : RatPoly (n + m)
  /-- Comparison operator (`≥ 0` or `> 0`). -/
  op : CmpOp

/-- Rational symbolic conjunction (cube). -/
abbrev RatSymCube (n m : ℕ) := List (RatSymIneq n m)

/-- Rational symbolic DNF assertion. -/
abbrev RatSymDNF (n m : ℕ) := List (RatSymCube n m)

/-- Rational symbolic transition over `Fin N` locations. -/
@[ext]
structure RatSymTransition (n m N : ℕ) where
  /-- Source location. -/
  src : Fin N
  /-- Target location. -/
  dst : Fin N
  /-- Transition relation in DNF over `x, x'` (`n + n` vars) and `t` (`m` vars). -/
  rel : RatSymDNF (n + n) m

/-- A rational-coefficient Symbolic Polynomial Transition System (`RationalSPTS`) over
`Fin numLocs`, providing a genuine finite syntactic input for `decideRationalTBSP`. -/
structure RationalSPTS where
  /-- Number of program variables `n`. -/
  numVars : ℕ
  /-- Number of template variables `m`. -/
  numTmpl : ℕ
  /-- Number of control-flow locations `N`. -/
  numLocs : ℕ
  /-- Initial location `ℓ₀`. -/
  loc₀ : Fin numLocs
  /-- Final location `ℓ_f`. -/
  locf : Fin numLocs
  /-- Initial assertion `θ₀`. -/
  theta₀ : RatSymDNF numVars numTmpl
  /-- Final assertion `θ_f`. -/
  thetaf : RatSymDNF numVars numTmpl
  /-- Finite list of transitions `𝒯`. -/
  transitions : List (RatSymTransition numVars numTmpl numLocs)
  /-- Cutset `𝒞 ⊆ Fin numLocs` (as a finite list). -/
  cutset : List (Fin numLocs)
  /-- Invariant map `𝕀`. -/
  inv : Fin numLocs → RatSymDNF numVars numTmpl
  /-- `ℓ₀ ∈ 𝒞`. -/
  loc₀_mem_cutset : loc₀ ∈ cutset
  /-- `ℓ_f ∈ 𝒞`. -/
  locf_mem_cutset : locf ∈ cutset
  /-- `𝕀(ℓ₀) = θ₀`. -/
  inv_loc₀ : inv loc₀ = theta₀
  /-- `𝕀(ℓ_f) = θ_f`. -/
  inv_locf : inv locf = thetaf

private noncomputable def ratPolyToSymPolyGo {k m : ℕ} :
    ∀ {r : ℕ}, RatPoly r → (Fin r → SymPoly k m) → SymPoly k m
  | 0, q, _ => C (C (q : ℝ))
  | _ + 1, cs, vars =>
    cs.foldr (fun c acc ↦ ratPolyToSymPolyGo c (vars ∘ Fin.succ) + vars 0 * acc) 0

/-- Interpret a `RatPoly (k + m)` as a `SymPoly k m` with program variables `Fin k` and template
variables `Fin m`. -/
noncomputable def ratPolyToSymPoly {k m : ℕ} (p : RatPoly (k + m)) : SymPoly k m :=
  ratPolyToSymPolyGo p (fun i ↦ Fin.addCases X (fun j ↦ C (X j)) i)

private theorem eval_ratPolyToSymPolyGo {k m : ℕ} (tval : Fin m → ℝ) (x : Fin k → ℝ) :
    ∀ {r : ℕ} (p : RatPoly r) (vars : Fin r → SymPoly k m),
      eval x (SymPoly.instantiate tval (ratPolyToSymPolyGo p vars)) =
        evalRatPoly (fun i ↦ eval x (SymPoly.instantiate tval (vars i))) p
  | 0, q, _ => by simp [ratPolyToSymPolyGo, SymPoly.instantiate, evalRatPoly]
  | _ + 1, cs, vars => by
    induction cs with
    | nil => simp [ratPolyToSymPolyGo, evalRatPoly]
    | cons c rest ih =>
      change eval x (SymPoly.instantiate tval
          (ratPolyToSymPolyGo c (vars ∘ Fin.succ) + vars 0 * ratPolyToSymPolyGo rest vars)) =
        evalRatPoly (Fin.tail fun i ↦ eval x (SymPoly.instantiate tval (vars i))) c +
          eval x (SymPoly.instantiate tval (vars 0)) *
            evalRatPoly (fun i ↦ eval x (SymPoly.instantiate tval (vars i))) rest
      rw [map_add, map_add, map_mul, map_mul,
        eval_ratPolyToSymPolyGo tval x c (vars ∘ Fin.succ), ih]
      rfl

theorem eval_ratPolyToSymPoly {k m : ℕ} (tval : Fin m → ℝ) (x : Fin k → ℝ)
    (p : RatPoly (k + m)) :
    eval x (SymPoly.instantiate tval (ratPolyToSymPoly p)) =
      evalRatPoly (Fin.append x tval) p := by
  rw [ratPolyToSymPoly, eval_ratPolyToSymPolyGo]
  congr 1
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp
  · simp

/-- Semantic interpretation of a `RationalSPTS` as a real `SPTS`. -/
noncomputable def RationalSPTS.toSPTS (R : RationalSPTS) :
    SPTS R.numVars R.numTmpl (Fin R.numLocs) where
  loc₀ := R.loc₀
  locf := R.locf
  theta₀ := R.theta₀.map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩)
  thetaf := R.thetaf.map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩)
  transitions := R.transitions.map fun τ ↦
    ⟨τ.src, τ.dst, τ.rel.map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩)⟩
  cutset := R.cutset.toFinset
  inv := fun l ↦ (R.inv l).map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩)
  loc₀_mem_cutset := List.mem_toFinset.2 R.loc₀_mem_cutset
  locf_mem_cutset := List.mem_toFinset.2 R.locf_mem_cutset
  inv_loc₀ := by simp [R.inv_loc₀]
  inv_locf := by simp [R.inv_locf]

private def ratInternalVertices {n m N : ℕ} : List (RatSymTransition n m N) → List (Fin N)
  | [] => []
  | [_] => []
  | τ :: rest => τ.dst :: ratInternalVertices rest

private def isRatChainBool (R : RationalSPTS) (src dst : Fin R.numLocs) :
    List (RatSymTransition R.numVars R.numTmpl R.numLocs) → Bool
  | [] => decide (src = dst)
  | τ :: rest => decide (τ.src = src) && isRatChainBool R τ.dst dst rest

private def isRatBasicPathBool (R : RationalSPTS) (src dst : Fin R.numLocs)
    (π : List (RatSymTransition R.numVars R.numTmpl R.numLocs)) : Bool :=
  R.cutset.contains src && R.cutset.contains dst &&
    isRatChainBool R src dst π &&
    (ratInternalVertices π).all (fun v ↦ !R.cutset.contains v)

private def enumRatBasicPaths (R : RationalSPTS) :
    List (Fin R.numLocs × Fin R.numLocs × List (RatSymTransition R.numVars R.numTmpl R.numLocs)) :=
  let locs := List.finRange R.numLocs
  let paths := symListsUpTo R.transitions (R.numLocs + 1)
  locs.flatMap fun src ↦
    locs.flatMap fun dst ↦
      (paths.filter (isRatBasicPathBool R src dst)).map fun π ↦ (src, dst, π)

/-- Computable Boolean check for a comparison operator applied to a `SignType`. -/
@[expose] def CmpOp.holdsSign : CmpOp → SignType → Bool
  | .ge, .neg => false
  | .ge, .zero => true
  | .ge, .pos => true
  | .gt, .neg => false
  | .gt, .zero => false
  | .gt, .pos => true

private theorem CmpOp.holdsSign_sign_eq_true_iff (op : CmpOp) (r : ℝ) :
    op.holdsSign (SignType.sign r) = true ↔ op.holds r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [sign_neg h]
    cases op
    · simp only [CmpOp.holdsSign, CmpOp.holds_ge, Bool.false_eq_true, false_iff, not_le]; exact h
    · simp only [CmpOp.holdsSign, CmpOp.holds_gt, Bool.false_eq_true, false_iff, not_lt]; linarith
  · rw [sign_zero]
    cases op <;> simp only [CmpOp.holdsSign, CmpOp.holds_ge, CmpOp.holds_gt, Bool.false_eq_true,
      le_refl, lt_irrefl, iff_self]
  · rw [sign_pos h]
    cases op
    · simp only [CmpOp.holdsSign, CmpOp.holds_ge, true_iff]; linarith
    · simp only [CmpOp.holdsSign, CmpOp.holds_gt, true_iff]; exact h

private def ratSymDNFRename {k K m : ℕ} (f : Fin k → Fin K) (d : RatSymDNF k m) :
    RatSymDNF K m :=
  let g : Fin (k + m) → Fin (K + m) :=
    fun i ↦ Fin.addCases (fun a ↦ Fin.castAdd m (f a)) (Fin.natAdd K) i
  d.map (·.map fun e ↦ ⟨ratPolyRename g e.poly, e.op⟩)

private def indexCube {N : ℕ} : ℕ → List (RatPoly N × CmpOp) →
    List (RatPoly N) × List (ℕ × CmpOp)
  | _, [] => ([], [])
  | off, e :: rest =>
    let r := indexCube (off + 1) rest
    (e.1 :: r.1, (off, e.2) :: r.2)

private def indexDNF {N : ℕ} : ℕ → List (List (RatPoly N × CmpOp)) →
    List (RatPoly N) × List (List (ℕ × CmpOp))
  | _, [] => ([], [])
  | off, c :: rest =>
    let rc := indexCube off c
    let rr := indexDNF (off + rc.1.length) rest
    (rc.1 ++ rr.1, rc.2 :: rr.2)

private def indexDNFList {N : ℕ} : ℕ → List (List (List (RatPoly N × CmpOp))) →
    List (RatPoly N) × List (List (List (ℕ × CmpOp)))
  | _, [] => ([], [])
  | off, d :: rest =>
    let rd := indexDNF off d
    let rr := indexDNFList (off + rd.1.length) rest
    (rd.1 ++ rr.1, rd.2 :: rr.2)

private abbrev IdxCond :=
  List (List (ℕ × CmpOp)) × List (List (List (ℕ × CmpOp))) × List (List (ℕ × CmpOp))

private def indexCondList {N : ℕ} :
    ℕ → List (List (List (RatPoly N × CmpOp)) × List (List (List (RatPoly N × CmpOp))) ×
      List (List (RatPoly N × CmpOp))) →
    List (RatPoly N) × List IdxCond
  | _, [] => ([], [])
  | off, cond :: rest =>
    let r1 := indexDNF off cond.1
    let r2 := indexDNFList (off + r1.1.length) cond.2.1
    let r3 := indexDNF (off + r1.1.length + r2.1.length) cond.2.2
    let rr := indexCondList (off + r1.1.length + r2.1.length + r3.1.length) rest
    (r1.1 ++ r2.1 ++ r3.1 ++ rr.1, (r1.2, r2.2, r3.2) :: rr.2)

private def evalIdxCube (s : ℕ → SignType) (c : List (ℕ × CmpOp)) : Bool :=
  c.all fun p ↦ p.2.holdsSign (s p.1)

private def evalIdxDNF (s : ℕ → SignType) (d : List (List (ℕ × CmpOp))) : Bool :=
  d.any (evalIdxCube s)

private def evalIdxCond (s : ℕ → SignType) (cond : IdxCond) : Bool :=
  !(evalIdxDNF s cond.1 && cond.2.1.all (evalIdxDNF s)) || evalIdxDNF s cond.2.2

/-- **Computable (zero-`Classical`) decision procedure for Rational TBSP (`main.tex:1011-1015`)**:
enumerates all basic paths of `R`, builds the combined prenex formula
`∃ t₁ … t_m, ∀ v₁ … v_K, ∧_{π} (pre_π ∧ steps_π → post_π)` in `RatPoly (K + m)`, and runs the
computable Hörmander–Tarski decision procedure `decideSignPrenex`. -/
def decideRationalTBSP (R : RationalSPTS) : Bool :=
  let bps := enumRatBasicPaths R
  let K := bps.foldl (fun acc bp ↦ max acc ((bp.2.2.length + 1) * R.numVars)) 0
  let K' := K + 1
  let liftIdx : ∀ {k : ℕ}, Fin k → Fin K' := fun i ↦
    if h : i.1 < K' then ⟨i.1, h⟩ else ⟨0, Nat.succ_pos K⟩
  let toRaw {k : ℕ} (f : Fin k → Fin K') (d : RatSymDNF k R.numTmpl) :
      List (List (RatPoly (K' + R.numTmpl) × CmpOp)) :=
    (ratSymDNFRename f d).map (·.map fun e ↦ (e.poly, e.op))
  let rawConds := bps.map fun bp ↦
    let src := bp.1; let dst := bp.2.1; let π := bp.2.2
    (toRaw (liftIdx ∘ stateVar (n := R.numVars) (m := π.length) 0) (R.inv src),
     (List.finRange π.length).map fun i ↦
       toRaw (liftIdx ∘ stepVar (n := R.numVars) (m := π.length) i) (π[i.1].rel),
     toRaw (liftIdx ∘ stateVar (n := R.numVars) (m := π.length) (Fin.last π.length)) (R.inv dst))
  let built := indexCondList 0 rawConds
  let qs : Fin (K' + R.numTmpl) → Quantifier :=
    Fin.append (fun _ ↦ .all) (fun _ ↦ .ex)
  decideSignPrenex qs built.1 (fun s ↦ built.2.all (evalIdxCond s))

private noncomputable def signOfPool {N : ℕ} (x : Fin N → ℝ) (Q : List (RatPoly N)) :
    ℕ → SignType :=
  fun i ↦ if i < Q.length then SignType.sign (evalRatPoly x (Q.getD i (ratPolyZero N))) else 0

private theorem eval_indexCube {N : ℕ} (x : Fin N → ℝ) :
    ∀ (c : List (RatPoly N × CmpOp)) (P tail : List (RatPoly N)),
      evalIdxCube (signOfPool x (P ++ (indexCube P.length c).1 ++ tail))
        (indexCube P.length c).2 = true ↔
      ∀ e ∈ c, e.2.holds (evalRatPoly x e.1)
  | [], _, _ => by simp [indexCube, evalIdxCube]
  | e :: rest, P, tail => by
    have ih := eval_indexCube x rest (P ++ [e.1]) tail
    have hlen1 : (P ++ [e.1]).length = P.length + 1 := by simp
    have hQ : P ++ (indexCube P.length (e :: rest)).1 ++ tail =
        (P ++ [e.1]) ++ (indexCube (P ++ [e.1]).length rest).1 ++ tail := by
      simp [indexCube, hlen1, List.append_assoc]
    have hlt : P.length < (P ++ (indexCube P.length (e :: rest)).1 ++ tail).length := by
      simp [indexCube]
    have hget : (P ++ (indexCube P.length (e :: rest)).1 ++ tail).getD P.length (ratPolyZero N) =
        e.1 := by
      rw [List.getD_eq_getElem _ _ hlt]
      have heq : P ++ (indexCube P.length (e :: rest)).1 ++ tail =
          P ++ (e.1 :: ((indexCube (P.length + 1) rest).1 ++ tail)) := by
        simp [indexCube, List.append_assoc]
      simp [heq]
    have hhead : e.2.holdsSign (signOfPool x (P ++ (indexCube P.length (e :: rest)).1 ++ tail)
        P.length) = true ↔ e.2.holds (evalRatPoly x e.1) := by
      simp only [signOfPool, hlt, ↓reduceIte, hget, CmpOp.holdsSign_sign_eq_true_iff]
    have htail : evalIdxCube (signOfPool x (P ++ (indexCube P.length (e :: rest)).1 ++ tail))
        (indexCube (P.length + 1) rest).2 = true ↔
        ∀ e' ∈ rest, e'.2.holds (evalRatPoly x e'.1) := by
      rw [hQ, ← hlen1]
      exact ih
    change (e.2.holdsSign (signOfPool x (P ++ (indexCube P.length (e :: rest)).1 ++ tail)
      P.length) &&
      evalIdxCube (signOfPool x (P ++ (indexCube P.length (e :: rest)).1 ++ tail))
        (indexCube (P.length + 1) rest).2) = true ↔ _
    simp only [Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact and_congr hhead htail

private theorem eval_indexDNF {N : ℕ} (x : Fin N → ℝ) :
    ∀ (d : List (List (RatPoly N × CmpOp))) (P tail : List (RatPoly N)),
      evalIdxDNF (signOfPool x (P ++ (indexDNF P.length d).1 ++ tail))
        (indexDNF P.length d).2 = true ↔
      ∃ c ∈ d, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1)
  | [], _, _ => by simp [indexDNF, evalIdxDNF]
  | c :: rest, P, tail => by
    let rc := indexCube P.length c
    have hc := eval_indexCube x c P ((indexDNF (P.length + rc.1.length) rest).1 ++ tail)
    have hr := eval_indexDNF x rest (P ++ rc.1) tail
    have hlen : (P ++ rc.1).length = P.length + rc.1.length := List.length_append
    set Q := P ++ (indexDNF P.length (c :: rest)).1 ++ tail
    have hQc : Q = P ++ rc.1 ++ ((indexDNF (P.length + rc.1.length) rest).1 ++ tail) := by
      simp [Q, indexDNF, rc, List.append_assoc]
    have hQr : Q = (P ++ rc.1) ++ (indexDNF (P ++ rc.1).length rest).1 ++ tail := by
      simp [Q, indexDNF, rc, hlen, List.append_assoc]
    have h1 : evalIdxCube (signOfPool x Q) rc.2 = true ↔
        ∀ e ∈ c, e.2.holds (evalRatPoly x e.1) := by
      rw [hQc]; exact hc
    have h2 : evalIdxDNF (signOfPool x Q) (indexDNF (P.length + rc.1.length) rest).2 = true ↔
        ∃ c' ∈ rest, ∀ e ∈ c', e.2.holds (evalRatPoly x e.1) := by
      rw [hQr, ← hlen]; exact hr
    change (evalIdxCube (signOfPool x Q) rc.2 ||
      evalIdxDNF (signOfPool x Q) (indexDNF (P.length + rc.1.length) rest).2) = true ↔ _
    simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    exact or_congr h1 h2

private theorem eval_indexDNFList {N : ℕ} (x : Fin N → ℝ) :
    ∀ (ds : List (List (List (RatPoly N × CmpOp)))) (P tail : List (RatPoly N)),
      (indexDNFList P.length ds).2.all
        (evalIdxDNF (signOfPool x (P ++ (indexDNFList P.length ds).1 ++ tail))) = true ↔
      ∀ d ∈ ds, ∃ c ∈ d, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1)
  | [], _, _ => by simp [indexDNFList]
  | d :: rest, P, tail => by
    let rd := indexDNF P.length d
    have hd := eval_indexDNF x d P ((indexDNFList (P.length + rd.1.length) rest).1 ++ tail)
    have hr := eval_indexDNFList x rest (P ++ rd.1) tail
    have hlen : (P ++ rd.1).length = P.length + rd.1.length := List.length_append
    set Q := P ++ (indexDNFList P.length (d :: rest)).1 ++ tail
    have hQd : Q = P ++ rd.1 ++ ((indexDNFList (P.length + rd.1.length) rest).1 ++ tail) := by
      simp [Q, indexDNFList, rd, List.append_assoc]
    have hQr : Q = (P ++ rd.1) ++ (indexDNFList (P ++ rd.1).length rest).1 ++ tail := by
      simp [Q, indexDNFList, rd, hlen, List.append_assoc]
    have h1 : evalIdxDNF (signOfPool x Q) rd.2 = true ↔
        ∃ c ∈ d, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1) := by
      rw [hQd]; exact hd
    have h2 : (indexDNFList (P.length + rd.1.length) rest).2.all (evalIdxDNF (signOfPool x Q)) =
        true ↔ ∀ d' ∈ rest, ∃ c ∈ d', ∀ e ∈ c, e.2.holds (evalRatPoly x e.1) := by
      rw [hQr, ← hlen]; exact hr
    change (evalIdxDNF (signOfPool x Q) rd.2 &&
      (indexDNFList (P.length + rd.1.length) rest).2.all (evalIdxDNF (signOfPool x Q))) = true ↔ _
    simp only [Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact and_congr h1 h2

private theorem eval_indexCondList {N : ℕ} (x : Fin N → ℝ) :
    ∀ (cs : List (List (List (RatPoly N × CmpOp)) × List (List (List (RatPoly N × CmpOp))) ×
        List (List (RatPoly N × CmpOp)))) (P tail : List (RatPoly N)),
      (indexCondList P.length cs).2.all
        (evalIdxCond (signOfPool x (P ++ (indexCondList P.length cs).1 ++ tail))) = true ↔
      ∀ cond ∈ cs,
        ((∃ c ∈ cond.1, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1)) ∧
          (∀ d ∈ cond.2.1, ∃ c ∈ d, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1))) →
        (∃ c ∈ cond.2.2, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1))
  | [], _, _ => by simp [indexCondList]
  | cond :: rest, P, tail => by
    let r1 := indexDNF P.length cond.1
    let r2 := indexDNFList (P.length + r1.1.length) cond.2.1
    let r3 := indexDNF (P.length + r1.1.length + r2.1.length) cond.2.2
    let rr := indexCondList (P.length + r1.1.length + r2.1.length + r3.1.length) rest
    have h1 := eval_indexDNF x cond.1 P (r2.1 ++ r3.1 ++ rr.1 ++ tail)
    have h2 := eval_indexDNFList x cond.2.1 (P ++ r1.1) (r3.1 ++ rr.1 ++ tail)
    have h3 := eval_indexDNF x cond.2.2 (P ++ r1.1 ++ r2.1) (rr.1 ++ tail)
    have hrest := eval_indexCondList x rest (P ++ r1.1 ++ r2.1 ++ r3.1) tail
    have hl1 : (P ++ r1.1).length = P.length + r1.1.length := List.length_append
    have hl2 : (P ++ r1.1 ++ r2.1).length = P.length + r1.1.length + r2.1.length := by
      simp [List.length_append, Nat.add_assoc]
    have hl3 : (P ++ r1.1 ++ r2.1 ++ r3.1).length =
        P.length + r1.1.length + r2.1.length + r3.1.length := by
      simp [List.length_append, Nat.add_assoc]
    set Q := P ++ (indexCondList P.length (cond :: rest)).1 ++ tail
    have hQ1 : Q = P ++ r1.1 ++ (r2.1 ++ r3.1 ++ rr.1 ++ tail) := by
      simp [Q, indexCondList, r1, r2, r3, rr, List.append_assoc]
    have hQ2 : Q = (P ++ r1.1) ++ (indexDNFList (P ++ r1.1).length cond.2.1).1 ++
        (r3.1 ++ rr.1 ++ tail) := by
      have hsub : (indexDNFList (P ++ r1.1).length cond.2.1).1 = r2.1 := by rw [hl1]
      rw [hsub]; simp [Q, indexCondList, r1, r2, r3, rr, List.append_assoc]
    have hQ3 : Q = (P ++ r1.1 ++ r2.1) ++ (indexDNF (P ++ r1.1 ++ r2.1).length cond.2.2).1 ++
        (rr.1 ++ tail) := by
      have hsub : (indexDNF (P ++ r1.1 ++ r2.1).length cond.2.2).1 = r3.1 := by rw [hl2]
      rw [hsub]; simp [Q, indexCondList, r1, r2, r3, rr, List.append_assoc]
    have hQr : Q = (P ++ r1.1 ++ r2.1 ++ r3.1) ++
        (indexCondList (P ++ r1.1 ++ r2.1 ++ r3.1).length rest).1 ++ tail := by
      have hsub : (indexCondList (P ++ r1.1 ++ r2.1 ++ r3.1).length rest).1 = rr.1 := by rw [hl3]
      rw [hsub]; simp [Q, indexCondList, r1, r2, r3, rr, List.append_assoc]
    have ha : evalIdxDNF (signOfPool x Q) r1.2 = true ↔
        ∃ c ∈ cond.1, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1) := by
      rw [hQ1]; exact h1
    have hb : r2.2.all (evalIdxDNF (signOfPool x Q)) = true ↔
        ∀ d ∈ cond.2.1, ∃ c ∈ d, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1) := by
      have hsub : r2.2 = (indexDNFList (P ++ r1.1).length cond.2.1).2 := by rw [hl1]
      rw [hsub, hQ2]; exact h2
    have hc : evalIdxDNF (signOfPool x Q) r3.2 = true ↔
        ∃ c ∈ cond.2.2, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1) := by
      have hsub : r3.2 = (indexDNF (P ++ r1.1 ++ r2.1).length cond.2.2).2 := by rw [hl2]
      rw [hsub, hQ3]; exact h3
    have hhead : evalIdxCond (signOfPool x Q) (r1.2, r2.2, r3.2) = true ↔
        ((∃ c ∈ cond.1, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1)) ∧
          (∀ d ∈ cond.2.1, ∃ c ∈ d, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1))) →
        (∃ c ∈ cond.2.2, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1)) := by
      simp only [evalIdxCond, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        Bool.and_eq_true]
      rw [ha, hb, hc, imp_iff_not_or]
    have htl : rr.2.all (evalIdxCond (signOfPool x Q)) = true ↔
        ∀ c' ∈ rest,
          ((∃ c ∈ c'.1, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1)) ∧
            (∀ d ∈ c'.2.1, ∃ c ∈ d, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1))) →
          (∃ c ∈ c'.2.2, ∀ e ∈ c, e.2.holds (evalRatPoly x e.1)) := by
      have hsub : rr.2 = (indexCondList (P ++ r1.1 ++ r2.1 ++ r3.1).length rest).2 := by rw [hl3]
      rw [hsub, hQr]; exact hrest
    have hcons : (indexCondList P.length (cond :: rest)).2 = (r1.2, r2.2, r3.2) :: rr.2 := rfl
    rw [hcons]
    simp only [List.all_cons, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    exact and_congr hhead htl

/-- **Soundness and completeness of the computable rational TBSP decision procedure
(`main.tex:1011-1015`)**: for any `RationalSPTS` `R` whose cutset is valid, `decideRationalTBSP R`
returns `true` if and only if `R.toSPTS` is solvable. -/
theorem decideRationalTBSP_eq_true_iff (R : RationalSPTS)
    (hcut : (R.toSPTS.instantiate (fun _ ↦ 0)).IsCutset) :
    decideRationalTBSP R = true ↔ R.toSPTS.IsSolvable := by
  unfold decideRationalTBSP
  rw [decideSignPrenex_eq_true_iff_evalPrenex, evalPrenex_all_ex]
  set bps := enumRatBasicPaths R
  set K := bps.foldl (fun acc bp ↦ max acc ((bp.2.2.length + 1) * R.numVars)) 0
  set K' := K + 1
  let liftIdx : ∀ {k : ℕ}, Fin k → Fin K' := fun i ↦
    if h : i.1 < K' then ⟨i.1, h⟩ else ⟨0, Nat.succ_pos K⟩
  let toRaw {k : ℕ} (f : Fin k → Fin K') (d : RatSymDNF k R.numTmpl) :
      List (List (RatPoly (K' + R.numTmpl) × CmpOp)) :=
    (ratSymDNFRename f d).map (·.map fun e ↦ (e.poly, e.op))
  let rawConds := bps.map fun bp ↦
    let src := bp.1; let dst := bp.2.1; let π := bp.2.2
    (toRaw (liftIdx ∘ stateVar (n := R.numVars) (m := π.length) 0) (R.inv src),
     (List.finRange π.length).map fun i ↦
       toRaw (liftIdx ∘ stepVar (n := R.numVars) (m := π.length) i) (π[i.1].rel),
     toRaw (liftIdx ∘ stateVar (n := R.numVars) (m := π.length) (Fin.last π.length)) (R.inv dst))
  have hK_le : ∀ bp ∈ bps, (bp.2.2.length + 1) * R.numVars ≤ K := by
    have hfold : ∀ (l : List (Fin R.numLocs × Fin R.numLocs ×
          List (RatSymTransition R.numVars R.numTmpl R.numLocs))) (acc : ℕ),
        acc ≤ l.foldl (fun a bp ↦ max a ((bp.2.2.length + 1) * R.numVars)) acc ∧
        ∀ bp ∈ l, (bp.2.2.length + 1) * R.numVars ≤
          l.foldl (fun a bp ↦ max a ((bp.2.2.length + 1) * R.numVars)) acc := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
      | cons a l ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc ((a.2.2.length + 1) * R.numVars))
        refine ⟨le_trans (le_max_left _ _) h1, fun bp hbp ↦ ?_⟩
        rcases List.mem_cons.1 hbp with rfl | hbp'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 bp hbp'
    exact (hfold bps 0).2
  have htoRaw_eval : ∀ {k : ℕ} (f : Fin k → Fin K') (d : RatSymDNF k R.numTmpl)
      (x : Fin K' → ℝ) (tval : Fin R.numTmpl → ℝ),
      (∃ c ∈ toRaw f d, ∀ e ∈ c, e.2.holds (evalRatPoly (Fin.append x tval) e.1)) ↔
        PolyDNF.eval (x ∘ f)
          (SymDNF.instantiate tval (d.map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩))) := by
    intro k f d x tval
    simp only [toRaw, ratSymDNFRename, SymDNF.instantiate_eq_map, PolyDNF.eval_iff,
      PolyCube.eval_iff, List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    simp only [forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      SymIneq.instantiate_poly, SymIneq.instantiate_op, PolyIneq.satisfies_iff,
      eval_ratPolyToSymPoly, evalRatPoly_rename]
    refine forall₂_congr fun e _ ↦ ?_
    have hcomp : Fin.append x tval ∘
        (fun i : Fin (k + R.numTmpl) ↦
          Fin.addCases (fun a ↦ Fin.castAdd R.numTmpl (f a)) (Fin.natAdd K') i) =
        Fin.append (x ∘ f) tval := by
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
    rw [hcomp]
  let toSymT : RatSymTransition R.numVars R.numTmpl R.numLocs →
      SymTransition R.numVars R.numTmpl (Fin R.numLocs) := fun τ ↦
    ⟨τ.src, τ.dst, τ.rel.map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩)⟩
  have hbps_sound : ∀ bp ∈ bps, R.toSPTS.IsSymBasicPath bp.1 bp.2.1 (bp.2.2.map toSymT) := by
    intro ⟨src, dst, π⟩ hmem
    simp only [bps, enumRatBasicPaths, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, Prod.mk.injEq] at hmem
    obtain ⟨src', dst', π', ⟨hπ_cand, hbp_bool⟩, rfl, rfl, rfl⟩ := hmem
    simp only [isRatBasicPathBool, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hbp_bool
    rcases hbp_bool with ⟨⟨⟨hsrc, hdst⟩, hch⟩, hno⟩
    have hmemT : ∀ τ ∈ π', τ ∈ R.transitions := by
      clear hsrc hdst hch hno
      have hgen : ∀ (k : ℕ) (p : List (RatSymTransition R.numVars R.numTmpl R.numLocs)),
          p ∈ symListsUpTo R.transitions k → ∀ τ ∈ p, τ ∈ R.transitions := by
        intro k
        induction k with
        | zero =>
          intro p hp τ hτ
          simp only [symListsUpTo, List.mem_singleton] at hp
          subst hp; simp at hτ
        | succ k ih =>
          intro p hp τ hτ
          simp only [symListsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map] at hp
          rcases hp with rfl | ⟨x, hx, rest, hrest, rfl⟩
          · simp at hτ
          · rcases List.mem_cons.1 hτ with rfl | hτ'
            · exact hx
            · exact ih rest hrest τ hτ'
      exact hgen (R.numLocs + 1) π' hπ_cand
    have hchain : R.toSPTS.IsSymChain src' dst' (π'.map toSymT) := by
      clear hsrc hdst hno hπ_cand
      induction π' generalizing src' with
      | nil =>
        simp only [isRatChainBool, decide_eq_true_eq] at hch
        exact hch
      | cons τ rest ih =>
        simp only [isRatChainBool, Bool.and_eq_true, decide_eq_true_eq] at hch
        refine ⟨List.mem_map.2 ⟨τ, hmemT τ (List.mem_cons_self ..), rfl⟩, hch.1,
          ih τ.dst hch.2 fun x hx ↦ hmemT x (List.mem_cons_of_mem _ hx)⟩
    have hint : symInternalVertices (π'.map toSymT) = ratInternalVertices π' := by
      clear hsrc hdst hch hno hπ_cand hmemT hchain
      induction π' with
      | nil => rfl
      | cons τ rest ih =>
        cases rest with
        | nil => rfl
        | cons τ₂ rest₂ =>
          change (toSymT τ).dst :: symInternalVertices ((τ₂ :: rest₂).map toSymT) =
            τ.dst :: ratInternalVertices (τ₂ :: rest₂)
          rw [ih]
    refine ⟨List.mem_toFinset.2 hsrc, List.mem_toFinset.2 hdst, hchain, fun v hv ↦ ?_⟩
    rw [hint] at hv
    have hv' := hno v hv
    simpa [RationalSPTS.toSPTS, List.mem_toFinset] using hv'
  have hbps_complete : ∀ src dst πₛ, R.toSPTS.IsSymBasicPath src dst πₛ →
      ∃ π, (src, dst, π) ∈ bps ∧ π.map toSymT = πₛ := by
    intro src dst πₛ hbp
    have hlen : πₛ.length ≤ R.numLocs + 1 := by
      have := symBasicPath_length_le hcut hbp
      simpa using this
    have hlift : ∀ (a b : Fin R.numLocs)
        (p : List (SymTransition R.numVars R.numTmpl (Fin R.numLocs))),
        R.toSPTS.IsSymChain a b p →
        ∃ q : List (RatSymTransition R.numVars R.numTmpl R.numLocs),
          q.map toSymT = p ∧ (∀ τ ∈ q, τ ∈ R.transitions) ∧ isRatChainBool R a b q = true := by
      intro a b p
      induction p generalizing a with
      | nil =>
        intro h; exact ⟨[], rfl, fun _ h' ↦ False.elim (List.not_mem_nil h'),
          by simp only [isRatChainBool, decide_eq_true_eq]; exact h⟩
      | cons τ rest ih =>
        rintro ⟨hmem, hsrc, hrest⟩
        simp only [RationalSPTS.toSPTS, List.mem_map] at hmem
        obtain ⟨τr, hτr_mem, rfl⟩ := hmem
        obtain ⟨qr, hqr_map, hqr_mem, hqr_ch⟩ := ih τr.dst hrest
        refine ⟨τr :: qr, by simp [toSymT, hqr_map], fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx'
          · exact hτr_mem
          · exact hqr_mem x hx'
        · simp only [isRatChainBool, hqr_ch, Bool.and_true, decide_eq_true_eq]; exact hsrc
    obtain ⟨π, hπ_map, hπ_mem, hπ_ch⟩ := hlift src dst πₛ hbp.2.2.1
    refine ⟨π, ?_, hπ_map⟩
    simp only [bps, enumRatBasicPaths, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, Prod.mk.injEq]
    refine ⟨src, dst, π,
      ⟨mem_symListsUpTo (by rw [← hπ_map, List.length_map] at hlen; exact hlen) hπ_mem, ?_⟩,
      rfl, rfl, rfl⟩
    have hint : symInternalVertices (π.map toSymT) = ratInternalVertices π := by
      clear hlen hπ_map hπ_mem hπ_ch hbp
      induction π with
      | nil => rfl
      | cons τ rest ih =>
        cases rest with
        | nil => rfl
        | cons τ₂ rest₂ =>
          change (toSymT τ).dst :: symInternalVertices ((τ₂ :: rest₂).map toSymT) =
            τ.dst :: ratInternalVertices (τ₂ :: rest₂)
          rw [ih]
    simp only [isRatBasicPathBool, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨⟨List.mem_toFinset.1 hbp.1, List.mem_toFinset.1 hbp.2.1⟩, hπ_ch⟩, fun v hv ↦ ?_⟩
    rw [← hint, hπ_map] at hv
    have := hbp.2.2.2 v hv
    simpa [RationalSPTS.toSPTS, List.mem_toFinset] using this
  rw [SPTS.isSolvable_iff]
  refine exists_congr fun tval ↦ ?_
  have heval_x : ∀ x : Fin K' → ℝ,
      ((indexCondList 0 rawConds).2.all (evalIdxCond
        (signOfPool (Fin.append x tval) (indexCondList 0 rawConds).1))) = true ↔
      ∀ bp ∈ bps,
        (PolyDNF.eval (x ∘ liftIdx ∘ stateVar (n := R.numVars) (m := bp.2.2.length) 0)
            (SymDNF.instantiate tval (R.toSPTS.inv bp.1)) ∧
          ∀ i : Fin bp.2.2.length,
            PolyDNF.eval (x ∘ liftIdx ∘ stepVar (n := R.numVars) (m := bp.2.2.length) i)
              (SymDNF.instantiate tval
                ((bp.2.2[i.1].rel).map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩)))) →
        PolyDNF.eval
          (x ∘ liftIdx ∘ stateVar (n := R.numVars) (m := bp.2.2.length) (Fin.last bp.2.2.length))
          (SymDNF.instantiate tval (R.toSPTS.inv bp.2.1)) := fun x ↦ by
    have h0 := eval_indexCondList (Fin.append x tval) rawConds [] []
    simp only [List.length_nil, List.nil_append, List.append_nil] at h0
    rw [h0]
    simp only [rawConds, List.mem_map]
    constructor
    · intro h bp hbp ⟨hpre, hsteps⟩
      have h1 := h _ ⟨bp, hbp, rfl⟩
      have hpre' : ∃ c ∈ toRaw (liftIdx ∘ stateVar (n := R.numVars) (m := bp.2.2.length) 0)
          (R.inv bp.1), ∀ e ∈ c, e.2.holds (evalRatPoly (Fin.append x tval) e.1) :=
        (htoRaw_eval _ _ x tval).2 hpre
      have hsteps' : ∀ d ∈ (List.finRange bp.2.2.length).map (fun i ↦
          toRaw (liftIdx ∘ stepVar (n := R.numVars) (m := bp.2.2.length) i) bp.2.2[i.1].rel),
          ∃ c ∈ d, ∀ e ∈ c, e.2.holds (evalRatPoly (Fin.append x tval) e.1) := by
        intro d hd
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hd
        exact (htoRaw_eval _ _ x tval).2 (hsteps i)
      exact (htoRaw_eval _ _ x tval).1 (h1 ⟨hpre', hsteps'⟩)
    · rintro h _ ⟨bp, hbp, rfl⟩ ⟨hpre, hsteps⟩
      have hpre' := (htoRaw_eval _ _ x tval).1 hpre
      have hsteps' : ∀ i : Fin bp.2.2.length,
          PolyDNF.eval (x ∘ liftIdx ∘ stepVar (n := R.numVars) (m := bp.2.2.length) i)
            (SymDNF.instantiate tval
              ((bp.2.2[i.1].rel).map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩))) :=
        fun i ↦ (htoRaw_eval _ _ x tval).1
          (hsteps _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
      exact (htoRaw_eval _ _ x tval).2 (h bp hbp ⟨hpre', hsteps'⟩)
  have hstep_all : (∀ x : Fin K' → ℝ,
      ((indexCondList 0 rawConds).2.all (evalIdxCond
        (signOfPool (Fin.append x tval) (indexCondList 0 rawConds).1))) = true) ↔
      (∀ x : Fin K' → ℝ, ∀ bp ∈ bps,
        (PolyDNF.eval (x ∘ liftIdx ∘ stateVar (n := R.numVars) (m := bp.2.2.length) 0)
            (SymDNF.instantiate tval (R.toSPTS.inv bp.1)) ∧
          ∀ i : Fin bp.2.2.length,
            PolyDNF.eval (x ∘ liftIdx ∘ stepVar (n := R.numVars) (m := bp.2.2.length) i)
              (SymDNF.instantiate tval
                ((bp.2.2[i.1].rel).map (·.map fun e ↦ ⟨ratPolyToSymPoly e.poly, e.op⟩)))) →
        PolyDNF.eval
          (x ∘ liftIdx ∘ stateVar (n := R.numVars) (m := bp.2.2.length) (Fin.last bp.2.2.length))
          (SymDNF.instantiate tval (R.toSPTS.inv bp.2.1))) :=
    forall_congr' fun x ↦ heval_x x
  change (∀ x : Fin K' → ℝ,
    ((indexCondList 0 rawConds).2.all (evalIdxCond
      (signOfPool (Fin.append x tval) (indexCondList 0 rawConds).1))) = true) ↔ _
  rw [hstep_all]
  rw [PTS.isInductivelyValid_iff]
  constructor
  · intro hall src dst πc hbp v v' hsrc hrel
    obtain ⟨πₛ, hbpₛ, rfl⟩ := (isBasicPath_iff_exists_symBasicPath R.toSPTS tval src dst πc).1 hbp
    obtain ⟨π, hπ_mem, rfl⟩ := hbps_complete src dst πₛ hbpₛ
    refine (symPathCond_holds_iff_inductive R.toSPTS tval src dst (π.map toSymT)).2
      (fun x hx ↦ ?_) v v' hsrc hrel
    have hle : (π.length + 1) * R.numVars ≤ K := hK_le (src, dst, π) hπ_mem
    let X : Fin K' → ℝ := fun j ↦
      if h : j.1 < ((π.map toSymT).length + 1) * R.numVars then x ⟨j.1, h⟩ else 0
    have hX_lift : ∀ idx : Fin ((π.length + 1) * R.numVars),
        X (liftIdx idx) = x ⟨idx.1, by simp⟩ := fun idx ↦ by
      have h1 : idx.1 < K' := by omega
      simp [X, liftIdx, h1]
    have hbp_x := hall X (src, dst, π) hπ_mem
    have hpre_eq : X ∘ liftIdx ∘ stateVar (n := R.numVars) (m := π.length) 0 =
        x ∘ stateVar (n := R.numVars) (m := (π.map toSymT).length) 0 := by
      ext j; simp only [Function.comp_apply, hX_lift]; rfl
    have hpost_eq : X ∘ liftIdx ∘ stateVar (n := R.numVars) (m := π.length) (Fin.last π.length) =
        x ∘ stateVar (n := R.numVars) (m := (π.map toSymT).length)
          (Fin.last (π.map toSymT).length) := by
      ext j; simp only [Function.comp_apply, hX_lift]
      congr 1; ext; simp
    rw [hpre_eq, hpost_eq] at hbp_x
    refine hbp_x ⟨hx.1, fun i ↦ ?_⟩
    have hi' : i.1 < (π.map toSymT).length := by simp
    have hstep_eq : X ∘ liftIdx ∘ stepVar (n := R.numVars) (m := π.length) i =
        x ∘ stepVar (n := R.numVars) (m := (π.map toSymT).length) ⟨i.1, hi'⟩ := by
      ext j
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · simp only [Function.comp_apply, stepVar_castAdd, hX_lift]
        congr 1
      · simp only [Function.comp_apply, stepVar_natAdd, hX_lift]
        congr 1
    rw [hstep_eq]
    simpa [toSymT] using hx.2 ⟨i.1, hi'⟩
  · intro hind X bp hbp_mem hcond
    have hlift_eq : ∀ {k₁ k₂ : ℕ} (a : Fin k₁) (b : Fin k₂),
        a.1 = b.1 → liftIdx a = liftIdx b := by
      intro _ _ a b h; simp only [liftIdx, h]
    have hbpₛ := hbps_sound bp hbp_mem
    have hbp := (isBasicPath_iff_exists_symBasicPath R.toSPTS tval bp.1 bp.2.1 _).2
      ⟨bp.2.2.map toSymT, hbpₛ, rfl⟩
    have hsym := (symPathCond_holds_iff_inductive R.toSPTS tval bp.1 bp.2.1 (bp.2.2.map toSymT)).1
      (fun v v' hsrc hrel ↦ hind bp.1 bp.2.1 _ hbp v v' hsrc hrel)
    let x : Fin (((bp.2.2.map toSymT).length + 1) * R.numVars) → ℝ := fun idx ↦ X (liftIdx idx)
    have hres := hsym x
    have hpre_eq : x ∘ stateVar (n := R.numVars) (m := (bp.2.2.map toSymT).length) 0 =
        X ∘ liftIdx ∘ stateVar (n := R.numVars) (m := bp.2.2.length) 0 := by
      ext j; exact congrArg X (hlift_eq _ _ (by simp))
    have hpost_eq : x ∘ stateVar (n := R.numVars) (m := (bp.2.2.map toSymT).length)
          (Fin.last (bp.2.2.map toSymT).length) =
        X ∘ liftIdx ∘ stateVar (n := R.numVars) (m := bp.2.2.length) (Fin.last bp.2.2.length) := by
      ext j; exact congrArg X (hlift_eq _ _ (by simp))
    rw [hpre_eq, hpost_eq] at hres
    refine hres ⟨hcond.1, fun i ↦ ?_⟩
    have hi' : i.1 < bp.2.2.length := by simpa using i.2
    have hstep_eq : x ∘ stepVar (n := R.numVars) (m := (bp.2.2.map toSymT).length) i =
        X ∘ liftIdx ∘ stepVar (n := R.numVars) (m := bp.2.2.length) ⟨i.1, hi'⟩ := by
      ext j
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · exact congrArg X (hlift_eq _ _ (by simp only [stepVar_castAdd, stateVar_val]; rfl))
      · exact congrArg X (hlift_eq _ _ (by simp only [stepVar_natAdd, stateVar_val]; rfl))
    rw [hstep_eq]
    simpa [toSymT] using hcond.2 ⟨i.1, hi'⟩

end ComputableRationalTBSP

end

end Papers.arxiv_2209_03602

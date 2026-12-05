module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiqiang Zhang, Xiankun Du,
   "Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets",
   arXiv:2212.00274 (v1), https://arxiv.org/abs/2212.00274. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_00274.Twist

/-!
# Twists of Hom-Quadratic Sets, Iterate-Shift Lemma, and YBE Bridge

This module formalizes the twist of left non-degenerate involutive Hom-quadratic sets, the
categorical twist endofunctor $S \circ T \circ G : \mathsf{HQS} \to \mathsf{HQS}$, the explicit
coordinate formulas for twisted quadratic maps (Theorem 5.11), the $3 \times 3$ affine HYBE
counterexample showing that twists of left non-degenerate involutive HYBE solutions need not
satisfy the Hom-Yang--Baxter equation (Remark 5.12), the iterate-shift characterization (Lemma 5.13
and Corollary 5.14), and the range-restriction YBE--HYBE bridge (Theorem 5.15,
`20221201.tex`, lines 1075--1173), strictly inside
`namespace Papers.«arxiv-2212.00274»`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter
open scoped Papers.arxiv_2212_00274

universe u

/-- A left quasigroup `R` has `LeftQuasigroup.toQuad R` satisfying YBE iff its multiplication
satisfies `YangBaxter.IsCycleSetMul`. -/
theorem isYBESolution_toQuad_iff_isCycleSetMul (R : Type*) [LeftQuasigroup R] :
    IsYBESolution (LeftQuasigroup.toQuad R) ↔ IsCycleSetMul (fun x y : R ↦ x * y) := by
  have hL := LeftQuasigroup.isLeftNondegenerate_toQuad R
  have hI := LeftQuasigroup.involutive_toQuad R
  constructor
  · intro hybe
    have hc := (hL.isYBESolution_iff_of_involutive hI).mp hybe
    refine ⟨LeftQuasigroup.isLeftQuasigroup R, fun x y z ↦ ?_⟩
    simpa only [LeftQuasigroup.leftPerm_toQuad_symm_apply] using hL.cycle_eq_leftPerm_symm hc x y z
  · intro hcs
    let cs : CycleSet R := CycleSet.ofIsCycleSetMul hcs
    have hquad : LeftQuasigroup.toQuad R = @CycleSet.toYBE R cs := funext fun ⟨x, y⟩ ↦ by
      have hsymm : (@CycleSet.sigma R cs x).symm y = LeftQuasigroup.ldiv x y :=
        LeftQuasigroup.mul_left_cancel (x := x) <| by
          have ha := (@CycleSet.sigma R cs x).apply_symm_apply y
          simpa only [CycleSet.ofIsCycleSetMul_sigma_apply, LeftQuasigroup.mul_ldiv_cancel] using ha
      exact Prod.ext hsymm.symm (by
        change LeftQuasigroup.ldiv x y * x =
          @CycleSet.sigma R cs ((@CycleSet.sigma R cs x).symm y) x
        rw [hsymm, CycleSet.ofIsCycleSetMul_sigma_apply])
    rw [hquad]; exact @CycleSet.isYBESolution_toYBE R cs

/-! ### Section 1: Twist of Hom-Quadratic Sets and Theorem 5.11 -/

section QuadTwist
open CategoryTheory

/-- Categorical twist endofunctor $S \circ T \circ G : \mathsf{HQS} \to \mathsf{HQS}$ on left
non-degenerate involutive Hom-quadratic sets. -/
@[expose] noncomputable def lndiHomQuadTwist : LNDIHomQuadCat.{u} ⥤ LNDIHomQuadCat.{u} :=
  lndiHomQuadToHomLeftQuasigroup.{u} ⋙ homLeftQuasigroupTwist.{u} ⋙
    homLeftQuasigroupToLNDIHomQuad.{u}

/-- Compatibility identity $G \circ (S \circ T \circ G) = T \circ G$. -/
theorem lndiHomQuadTwist_comp_lndiHomQuadToHomLeftQuasigroup :
    lndiHomQuadTwist.{u} ⋙ lndiHomQuadToHomLeftQuasigroup.{u} =
      lndiHomQuadToHomLeftQuasigroup.{u} ⋙ homLeftQuasigroupTwist.{u} := by
  calc lndiHomQuadTwist.{u} ⋙ lndiHomQuadToHomLeftQuasigroup.{u}
      = lndiHomQuadToHomLeftQuasigroup.{u} ⋙ homLeftQuasigroupTwist.{u} ⋙
          (homLeftQuasigroupToLNDIHomQuad.{u} ⋙ lndiHomQuadToHomLeftQuasigroup.{u}) := rfl
    _ = lndiHomQuadToHomLeftQuasigroup.{u} ⋙ homLeftQuasigroupTwist.{u} ⋙
          𝟭 HomLeftQuasigroupCat.{u} := by
        rw [homLeftQuasigroupToLNDIHomQuad_comp_lndiHomQuadToHomLeftQuasigroup]
    _ = lndiHomQuadToHomLeftQuasigroup.{u} ⋙ homLeftQuasigroupTwist.{u} := rfl

variable {X : Type*} {r : X × X → X × X} {α : X → X}

/-- Unbundled twisted quadratic map $r'$ of a left non-degenerate Hom-quadratic set
$(X, r, \alpha)$, defined via `LeftQuasigroup.toQuad` of the twisted left Hom-quasigroup. -/
@[expose] noncomputable def twistQuad
    (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α) : X × X → X × X :=
  @LeftQuasigroup.toQuad X
    (@HomLeftQuasigroup.twist X (toHomLeftQuasigroup hL hQ)).toLeftQuasigroup

/-- Definitional formula for `twistQuad`. -/
lemma twistQuad_def (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α) :
    twistQuad hL hQ = @LeftQuasigroup.toQuad X
      (@HomLeftQuasigroup.twist X (toHomLeftQuasigroup hL hQ)).toLeftQuasigroup := rfl

/-- The twisted quadratic map `twistQuad hL hQ` is left non-degenerate. -/
theorem isLeftNondegenerate_twistQuad
    (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α) :
    IsLeftNondegenerate (twistQuad hL hQ) :=
  @LeftQuasigroup.isLeftNondegenerate_toQuad X
    (@HomLeftQuasigroup.twist X (toHomLeftQuasigroup hL hQ)).toLeftQuasigroup

/-- The twisted quadratic map `twistQuad hL hQ` is involutive. -/
theorem involutive_twistQuad
    (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α) :
    Function.Involutive (twistQuad hL hQ) :=
  @LeftQuasigroup.involutive_toQuad X
    (@HomLeftQuasigroup.twist X (toHomLeftQuasigroup hL hQ)).toLeftQuasigroup

/-- The twisted quadratic map `(twistQuad hL hQ, α)` is Hom-quadratic. -/
theorem isHomQuadratic_twistQuad
    (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α) :
    IsHomQuadratic (twistQuad hL hQ) α :=
  @HomLeftQuasigroup.isHomQuadratic_toQuad X
    (@HomLeftQuasigroup.twist X (toHomLeftQuasigroup hL hQ))

/-- The quadratic map of `lndiHomQuadTwist.obj A` is `twistQuad A.isLeftNondegenerate
A.isHomQuadratic`. -/
@[simp, grind =] lemma lndiHomQuadTwist_obj_sol (A : LNDIHomQuadCat.{u}) :
    (lndiHomQuadTwist.obj A).sol = twistQuad A.isLeftNondegenerate A.isHomQuadratic := rfl

/-- The endomorphism of `lndiHomQuadTwist.obj A` is `A.hom`. -/
@[simp, grind =] lemma lndiHomQuadTwist_obj_hom (A : LNDIHomQuadCat.{u}) :
    (lndiHomQuadTwist.obj A).hom = A.hom := rfl

/-- Explicit coordinate formula for the twist of a left non-degenerate Hom-quadratic set
$(X, r, \alpha)$:
$r'(x, y) = (\lambda_{\alpha(x)}(y), \lambda_{\lambda_{\alpha^2(x)}(\alpha(y))}^{-1}(x))$. -/
theorem twistQuad_apply
    (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α) (x y : X) :
    twistQuad hL hQ (x, y) =
      (ybeLeft r (α x) y, (hL.leftPerm (ybeLeft r (α (α x)) (α y))).symm x) := by
  have hα : α (ybeLeft r (α x) y) = ybeLeft r (α (α x)) (α y) :=
    congr_fun (((isHomQuadratic_iff_ybeLeft_ybeRight r α).mp hQ).1 (α x)) y
  change (ybeLeft r (α x) y, (hL.leftPerm (α (ybeLeft r (α x) y))).symm x) = _
  rw [hα]

/-- Simplified coordinate formula for the twist of a left non-degenerate involutive HYBE solution
$(X, r, \alpha)$: $r'(x, y) = (\lambda_{\alpha(x)}(y), \rho_{\alpha(y)}(x))$. -/
theorem IsLNDIHYBESolution.twistQuad_apply (h : IsLNDIHYBESolution r α) (x y : X) :
    twistQuad h.1 h.2.2.1 (x, y) = (ybeLeft r (α x) y, ybeRight r (α y) x) := by
  rw [Papers.arxiv_2212_00274.twistQuad_apply h.1 h.2.2.1 x y,
    ← h.ybeLeft_comp_hom_eq_sq_apply x y,
    ← (IsLeftNondegenerate.involutive_iff_ybeRight h.1).mp h.2.1 x (α y)]

/-- Twisting the affine HYBE solution `(ex58TwistedQuad R, ex58Alpha R)` yields `ex58Quad R`. -/
theorem twistQuad_ex58TwistedQuad (R : Type*) [CommRing R] :
    twistQuad (isLNDIHYBESolution_ex58TwistedQuad R).1
      (isLNDIHYBESolution_ex58TwistedQuad R).2.2.1 = ex58Quad R := by
  let h := isLNDIHYBESolution_ex58TwistedQuad R
  let cTw : HomCycleSet (Fin 3 → R) :=
    HomCycleSet.ofIsHomCycleSetMul (isHomCycleSetMul_ex58TwistedOp R)
  have hhq : toHomLeftQuasigroup h.1 h.2.2.1 = cTw.toHomLeftQuasigroup :=
    @HomLeftQuasigroup.toHomLeftQuasigroup_toQuad (Fin 3 → R) cTw.toHomLeftQuasigroup
  change @LeftQuasigroup.toQuad (Fin 3 → R)
    (@HomLeftQuasigroup.twist (Fin 3 → R)
      (toHomLeftQuasigroup h.1 h.2.2.1)).toLeftQuasigroup = ex58Quad R
  rw [hhq, ex58Quad_def]
  have hlq : (@HomLeftQuasigroup.twist (Fin 3 → R) cTw.toHomLeftQuasigroup).toLeftQuasigroup =
      (HomLeftQuasigroup.ofIsHomLeftQuasigroupMul
        (isHomLeftQuasigroupMul_ex58Op R)).toLeftQuasigroup :=
    LeftQuasigroup.ext fun x y ↦ ex58TwistedOp_alpha_left R x y
  rw [hlq]

/-- Over any commutative ring $R$ with $2 \neq 0$, the twist of `(ex58TwistedQuad R, ex58Alpha R)`
does not satisfy the Hom-Yang--Baxter equation. -/
theorem not_isHYBESolution_twistQuad_ex58TwistedQuad {R : Type*} [CommRing R]
    (hchar : (2 : R) ≠ 0) :
    ¬ IsHYBESolution
      (twistQuad (isLNDIHYBESolution_ex58TwistedQuad R).1
        (isLNDIHYBESolution_ex58TwistedQuad R).2.2.1) (ex58Alpha R) := by
  rw [twistQuad_ex58TwistedQuad]; exact not_isHYBESolution_ex58Quad hchar

/-- Over any field $F$ with `ringChar F ≠ 2`, the twist of `(ex58TwistedQuad F, ex58Alpha F)` does
not satisfy the Hom-Yang--Baxter equation. -/
theorem not_isHYBESolution_twistQuad_ex58TwistedQuad_of_ringChar_ne_two {F : Type*} [Field F]
    (hchar : ringChar F ≠ 2) :
    ¬ IsHYBESolution
      (twistQuad (isLNDIHYBESolution_ex58TwistedQuad F).1
        (isLNDIHYBESolution_ex58TwistedQuad F).2.2.1) (ex58Alpha F) :=
  not_isHYBESolution_twistQuad_ex58TwistedQuad (Ring.two_ne_zero hchar)

/-- The twist of a left non-degenerate involutive HYBE solution need not satisfy the
Hom-Yang--Baxter equation. -/
theorem exists_isLNDIHYBESolution_twist_not_isHYBESolution :
    ∃ (X : Type) (r : X × X → X × X) (α : X → X) (h : IsLNDIHYBESolution r α),
      Nontrivial X ∧ ¬ IsHYBESolution (twistQuad h.1 h.2.2.1) α :=
  ⟨Fin 3 → ℚ, ex58TwistedQuad ℚ, ex58Alpha ℚ, isLNDIHYBESolution_ex58TwistedQuad ℚ,
    inferInstance, not_isHYBESolution_twistQuad_ex58TwistedQuad (by norm_num : (2 : ℚ) ≠ 0)⟩

end QuadTwist

/-! ### Section 2: Iterate-Shift Lemma, Range Restriction, and YBE--HYBE Bridge -/

section IterateShiftAndYBEBridge
variable {X : Type*} {r : X × X → X × X} {α : X → X}

private lemma ybeLeft_iterate_apply (hQ : IsHomQuadratic r α) (n : ℕ) (u v : X) :
    α^[n] (ybeLeft r u v) = ybeLeft r (α^[n] u) (α^[n] v) :=
  congr_fun (((isHomQuadratic_iff_ybeLeft_ybeRight r (α^[n])).mp (hQ.iterate n)).1 u) v

private lemma leftPerm_symm_iterate_apply (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α)
    (n : ℕ) (u v : X) :
    α^[n] ((hL.leftPerm u).symm v) = (hL.leftPerm (α^[n] u)).symm (α^[n] v) :=
  congr_fun ((hL.ybeLeft_comm_iff_leftPerm_symm_comm hL (α^[n])).mp
    ((isHomQuadratic_iff_ybeLeft_ybeRight r (α^[n])).mp (hQ.iterate n)).1 u) v

/-- For a left non-degenerate involutive Hom-quadratic set $(X, r, \alpha)$ and nonnegative
integers $i \le j \le i + 2$,
$r \circ (\alpha^{i+2} \times \alpha^j) = (\mathrm{id} \times \alpha^2) \circ r \circ
(\alpha^i \times \alpha^j)$ iff
$\lambda_{\alpha^{i+2}(x)} \circ \alpha^j = \lambda_{\alpha^i(x)} \circ \alpha^j$ for all $x$. -/
theorem comp_prodMap_iterate_iff
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) (hQ : IsHomQuadratic r α)
    {i j : ℕ} (hij : i ≤ j) (hji : j ≤ i + 2) :
    r ∘ Prod.map (α^[i + 2]) (α^[j]) = Prod.map id (α^[2]) ∘ r ∘ Prod.map (α^[i]) (α^[j]) ↔
      ∀ x : X, ybeLeft r (α^[i + 2] x) ∘ α^[j] = ybeLeft r (α^[i] x) ∘ α^[j] := by
  constructor
  · intro h x
    exact funext fun y ↦ by
      simpa only [Function.comp_apply, Prod.map_apply, Prod.map_fst, id_eq, ybeLeft_apply] using
        congr_arg Prod.fst (congr_fun h (x, y))
  · intro hlam
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hji
    have hlam_pt : ∀ u z : X, ybeLeft r (α^[i + 2] u) (α^[i + k] z) =
        ybeLeft r (α^[i] u) (α^[i + k] z) := fun u z ↦ congr_fun (hlam u) z
    have hR := hL.involutive_iff_ybeRight.mp hI
    have hinv : ∀ u w : X,
        (hL.leftPerm (α^[i + 2] u)).symm (α^[i + k] w) =
          (hL.leftPerm (α^[i] u)).symm (α^[i + k] w) := by
      intro u w
      have hcomm : ∀ z : X, ybeLeft r (α^[i] u) (α^[i + k] z) =
          α^[i + k] (ybeLeft r (α^[m] u) z) := fun z ↦ by
        rw [← hlam_pt u z, hm, Function.iterate_add_apply, ← ybeLeft_iterate_apply hQ]
      have hsymm : α^[i + k] ((hL.leftPerm (α^[m] u)).symm w) =
          (hL.leftPerm (α^[i] u)).symm (α^[i + k] w) := by
        apply (hL.leftPerm (α^[i] u)).injective; rw [Equiv.apply_symm_apply]
        change ybeLeft r (α^[i] u) (α^[i + k] ((hL.leftPerm (α^[m] u)).symm w)) = α^[i + k] w
        rw [hcomm, hL.ybeLeft_leftPerm_symm_apply]
      rw [hm, Function.iterate_add_apply, ← leftPerm_symm_iterate_apply hL hQ, hsymm]
    funext ⟨x, y⟩
    refine Prod.ext (hlam_pt x y) ?_
    change ybeRight r (α^[i + k] y) (α^[i + 2] x) =
      α^[2] (ybeRight r (α^[i + k] y) (α^[i] x))
    rw [hR (α^[i + 2] x) (α^[i + k] y), hR (α^[i] x) (α^[i + k] y),
      leftPerm_symm_iterate_apply hL hQ 2]
    have h1 : α^[2] (α^[i] x) = α^[i + k] (α^[m] x) := by
      rw [← Function.iterate_add_apply, Nat.add_comm 2 i, hm, Function.iterate_add_apply]
    have h2 : ybeLeft r (α^[i] x) (α^[i + k] y) = α^[i] (ybeLeft r x (α^[k] y)) := by
      rw [Function.iterate_add_apply, ← ybeLeft_iterate_apply hQ]
    have h3 : α^[2] (ybeLeft r (α^[i] x) (α^[i + k] y)) =
        α^[i + 2] (ybeLeft r x (α^[k] y)) := by
      rw [h2, ← Function.iterate_add_apply, Nat.add_comm 2 i]
    rw [h1, h3, hinv (ybeLeft r x (α^[k] y)) (α^[m] x), ← h2, ← hlam_pt x y,
      ← Function.iterate_add_apply, ← hm]

/-- Every left non-degenerate involutive HYBE solution $(X, r, \alpha)$ satisfies
$r \circ (\alpha^2 \times \alpha) = (\mathrm{id} \times \alpha^2) \circ r \circ
(\mathrm{id} \times \alpha)$. -/
theorem IsLNDIHYBESolution.comp_prodMap_sq_hom (h : IsLNDIHYBESolution r α) :
    r ∘ Prod.map (α^[2]) α = Prod.map id (α^[2]) ∘ r ∘ Prod.map id α :=
  (comp_prodMap_iterate_iff h.1 h.2.1 h.2.2.1
    (i := 0) (j := 1) (by omega) (by omega)).mpr fun x ↦ (h.ybeLeft_comp_hom_eq_sq x).symm

/-- Induced endomorphism of `Set.range α` obtained by restricting `α` to its own range. -/
@[expose] def rangeEndo (α : X → X) (x : Set.range α) : Set.range α := ⟨α x.1, ⟨x.1, rfl⟩⟩

/-- Definitional formula for `rangeEndo`. -/
lemma rangeEndo_def (α : X → X) :
    rangeEndo α = fun x : Set.range α ↦ ⟨α x.1, ⟨x.1, rfl⟩⟩ := rfl

/-- Underlying value of `rangeEndo α x`. -/
@[simp, grind =] lemma coe_rangeEndo (α : X → X) (x : Set.range α) :
    (rangeEndo α x : X) = α x.1 := rfl

/-- Iterates of `rangeEndo α` agree on underlying values with iterates of `α`. -/
@[simp, grind =] theorem coe_rangeEndo_iterate (α : X → X) (n : ℕ) (x : Set.range α) :
    ((rangeEndo α)^[n] x : X) = α^[n] x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_rangeEndo, ih]

/-- First coordinate of `r (x, y)` lies in `Set.range α` whenever `x, y ∈ Set.range α`. -/
theorem IsHomQuadratic.fst_mem_range (hQ : IsHomQuadratic r α) {x y : X}
    (hx : x ∈ Set.range α) (hy : y ∈ Set.range α) : (r (x, y)).1 ∈ Set.range α := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  exact ⟨(r (a, b)).1, (congr_arg Prod.fst ((isHomQuadratic_iff_forall r α).mp hQ a b)).symm⟩

/-- Second coordinate of `r (x, y)` lies in `Set.range α` whenever `x, y ∈ Set.range α`. -/
theorem IsHomQuadratic.snd_mem_range (hQ : IsHomQuadratic r α) {x y : X}
    (hx : x ∈ Set.range α) (hy : y ∈ Set.range α) : (r (x, y)).2 ∈ Set.range α := by
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  exact ⟨(r (a, b)).2, (congr_arg Prod.snd ((isHomQuadratic_iff_forall r α).mp hQ a b)).symm⟩

/-- Restriction of a Hom-quadratic map $r : X \times X \to X \times X$ to `Set.range α`. -/
@[expose] def IsHomQuadratic.restrictRange (hQ : IsHomQuadratic r α)
    (p : Set.range α × Set.range α) : Set.range α × Set.range α :=
  (⟨(r (p.1.1, p.2.1)).1, hQ.fst_mem_range p.1.2 p.2.2⟩,
   ⟨(r (p.1.1, p.2.1)).2, hQ.snd_mem_range p.1.2 p.2.2⟩)

/-- Definitional formula for `IsHomQuadratic.restrictRange`. -/
lemma IsHomQuadratic.restrictRange_def (hQ : IsHomQuadratic r α) (p : Set.range α × Set.range α) :
    hQ.restrictRange p =
      (⟨(r (p.1.1, p.2.1)).1, hQ.fst_mem_range p.1.2 p.2.2⟩,
       ⟨(r (p.1.1, p.2.1)).2, hQ.snd_mem_range p.1.2 p.2.2⟩) := rfl

/-- First coordinate value of `hQ.restrictRange (x, y)`. -/
@[simp, grind =] lemma IsHomQuadratic.coe_fst_restrictRange
    (hQ : IsHomQuadratic r α) (x y : Set.range α) :
    ((hQ.restrictRange (x, y)).1 : X) = (r (x.1, y.1)).1 := rfl

/-- Second coordinate value of `hQ.restrictRange (x, y)`. -/
@[simp, grind =] lemma IsHomQuadratic.coe_snd_restrictRange
    (hQ : IsHomQuadratic r α) (x y : Set.range α) :
    ((hQ.restrictRange (x, y)).2 : X) = (r (x.1, y.1)).2 := rfl

/-- The restriction `hQ.restrictRange` forms a Hom-quadratic set with `rangeEndo α`. -/
theorem IsHomQuadratic.isHomQuadratic_restrictRange (hQ : IsHomQuadratic r α) :
    IsHomQuadratic hQ.restrictRange (rangeEndo α) :=
  (isHomQuadratic_iff_forall _ _).mpr fun x y ↦ Prod.ext
    (Subtype.ext (congr_arg Prod.fst ((isHomQuadratic_iff_forall r α).mp hQ x.1 y.1)))
    (Subtype.ext (congr_arg Prod.snd ((isHomQuadratic_iff_forall r α).mp hQ x.1 y.1)))

/-- The restriction of an involutive Hom-quadratic map to `Set.range α` is involutive. -/
theorem IsHomQuadratic.involutive_restrictRange (hQ : IsHomQuadratic r α)
    (hI : Function.Involutive r) : Function.Involutive hQ.restrictRange := fun ⟨x, y⟩ ↦
  Prod.ext (Subtype.ext (congr_arg Prod.fst (hI (x.1, y.1))))
    (Subtype.ext (congr_arg Prod.snd (hI (x.1, y.1))))

/-- The restriction of a left non-degenerate Hom-quadratic map to `Set.range α` is left
non-degenerate. -/
theorem isLeftNondegenerate_restrictRange
    (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α) :
    IsLeftNondegenerate hQ.restrictRange := by
  rintro ⟨_, ⟨a, rfl⟩⟩
  refine ⟨fun u v huv ↦ Subtype.ext ((hL (α a)).1 (congr_arg Subtype.val huv)), ?_⟩
  rintro ⟨_, ⟨c, rfl⟩⟩
  refine ⟨⟨α ((hL.leftPerm a).symm c), ⟨(hL.leftPerm a).symm c, rfl⟩⟩, Subtype.ext ?_⟩
  have hqa : α (ybeLeft r a ((hL.leftPerm a).symm c)) =
      ybeLeft r (α a) (α ((hL.leftPerm a).symm c)) :=
    congr_fun (((isHomQuadratic_iff_ybeLeft_ybeRight r α).mp hQ).1 a) ((hL.leftPerm a).symm c)
  change ybeLeft r (α a) (α ((hL.leftPerm a).symm c)) = α c
  rw [← hqa, hL.ybeLeft_leftPerm_symm_apply]

/-- The restriction of a YBE solution on `X` to `Set.range α` is a YBE solution. -/
theorem IsHomQuadratic.isYBESolution_restrictRange (hQ : IsHomQuadratic r α)
    (hY : IsYBESolution r) : IsYBESolution hQ.restrictRange :=
  (isYBESolution_iff_forall _).mpr fun x y z ↦ by
    have hxyz := (isYBESolution_iff_forall r).mp hY x.1 y.1 z.1
    simp only [map12_apply, map23_apply] at hxyz
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · simpa only [map12_apply, map23_apply, coe_fst_restrictRange, coe_snd_restrictRange] using
        congr_arg Prod.fst hxyz
    · simpa only [map12_apply, map23_apply, coe_fst_restrictRange, coe_snd_restrictRange] using
        congr_arg (fun t ↦ t.2.1) hxyz
    · simpa only [map12_apply, map23_apply, coe_fst_restrictRange, coe_snd_restrictRange] using
        congr_arg (fun t ↦ t.2.2) hxyz

/-- Restricting `LeftQuasigroup.toQuad Q` to `Set.range hom` coincides with `LeftQuasigroup.toQuad`
of the range left quasigroup `↥(Set.range (HomLeftQuasigroup.homMulHom Q))`. -/
theorem restrictRange_toQuad (Q : Type*) [HomLeftQuasigroup Q] :
    (HomLeftQuasigroup.isHomQuadratic_toQuad Q).restrictRange =
      LeftQuasigroup.toQuad ↥(Set.range (HomLeftQuasigroup.homMulHom Q)) :=
  funext fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private lemma isImCycleSet_iff_restrictRange_ybe_and_shift
    (Q : Type*) [HomLeftQuasigroup Q] :
    IsImCycleSet Q HomLeftQuasigroup.hom ↔
      IsYBESolution (HomLeftQuasigroup.isHomQuadratic_toQuad Q).restrictRange ∧
        (HomLeftQuasigroup.isHomQuadratic_toQuad Q).restrictRange ∘
            Prod.map ((rangeEndo (HomLeftQuasigroup.hom : Q → Q))^[2]) id =
          Prod.map id ((rangeEndo (HomLeftQuasigroup.hom : Q → Q))^[2]) ∘
            (HomLeftQuasigroup.isHomQuadratic_toQuad Q).restrictRange := by
  have hQ := HomLeftQuasigroup.isHomQuadratic_toQuad Q
  have hL := LeftQuasigroup.isLeftNondegenerate_toQuad Q
  have hI := LeftQuasigroup.involutive_toQuad Q
  rw [HomLeftQuasigroup.isImCycleSet_iff_isCycleSetMul_range,
    ← isYBESolution_toQuad_iff_isCycleSetMul, ← restrictRange_toQuad Q]
  refine and_congr Iff.rfl ?_
  have hshift := comp_prodMap_iterate_iff (isLeftNondegenerate_restrictRange hL hQ)
    (hQ.involutive_restrictRange hI) hQ.isHomQuadratic_restrictRange
    (i := 0) (j := 0) (by omega) (by omega)
  simp only [Function.iterate_zero, Nat.zero_add, Prod.map_id, Function.comp_id] at hshift
  rw [hshift]
  let α : Q → Q := HomLeftQuasigroup.hom
  constructor
  · intro h3 u; funext v
    rcases u with ⟨_, ⟨x, rfl⟩⟩; rcases v with ⟨_, ⟨y, rfl⟩⟩
    apply Subtype.ext
    change LeftQuasigroup.ldiv (α (α (α x))) (α y) = LeftQuasigroup.ldiv (α x) (α y)
    apply LeftQuasigroup.mul_left_cancel (x := α (α (α x)))
    rw [LeftQuasigroup.mul_ldiv_cancel, ← HomLeftQuasigroup.hom_ldiv x y,
      h3 x (LeftQuasigroup.ldiv x y), HomLeftQuasigroup.hom_ldiv, LeftQuasigroup.mul_ldiv_cancel]
  · intro hlam x y
    have hxy := congr_arg Subtype.val
      (congr_fun (hlam ⟨α x, ⟨x, rfl⟩⟩) ⟨α (x * y), ⟨x * y, rfl⟩⟩)
    change LeftQuasigroup.ldiv (HomLeftQuasigroup.hom (HomLeftQuasigroup.hom
        (HomLeftQuasigroup.hom x))) (HomLeftQuasigroup.hom (x * y)) =
      LeftQuasigroup.ldiv (HomLeftQuasigroup.hom x) (HomLeftQuasigroup.hom (x * y)) at hxy
    rw [HomLeftQuasigroup.hom_mul x y, LeftQuasigroup.ldiv_mul_cancel] at hxy
    exact LeftQuasigroup.ldiv_eq_iff.mp hxy

/-- If $(X, r, \alpha)$ is a left non-degenerate involutive HYBE solution, then the restriction of
its twist $r'$ to `Set.range α` is a YBE solution satisfying
$r' \circ (\alpha^2 \times \mathrm{id}) = (\mathrm{id} \times \alpha^2) \circ r'$ on
`Set.range α`. -/
theorem twistQuad_restrictRange_of_isHYBESolution
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) (hY : IsHYBESolution r α) :
    IsYBESolution (isHomQuadratic_twistQuad hL hY.1).restrictRange ∧
      (isHomQuadratic_twistQuad hL hY.1).restrictRange ∘ Prod.map ((rangeEndo α)^[2]) id =
        Prod.map id ((rangeEndo α)^[2]) ∘ (isHomQuadratic_twistQuad hL hY.1).restrictRange := by
  have hlndi : IsLNDIHYBESolution r α := (isLNDIHYBESolution_iff_isLeftNondegenerate r α).mpr
    ⟨hL, hI, hY⟩
  let c : HomCycleSet X := hlndi.toHomCycleSet
  exact (@isImCycleSet_iff_restrictRange_ybe_and_shift X
    (@HomLeftQuasigroup.twist X c.toHomLeftQuasigroup)).mp (@HomCycleSet.isImCycleSet_twist X c)

/-- Ambient shift identity on $X$: if $(X, r, \alpha)$ is a left non-degenerate involutive HYBE
solution with twist $r'$, then
$r' \circ (\alpha^3 \times \alpha) = (\mathrm{id} \times \alpha^2) \circ r' \circ
(\alpha \times \alpha)$. -/
theorem twistQuad_comp_prodMap_cube_of_isHYBESolution
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) (hY : IsHYBESolution r α) :
    twistQuad hL hY.1 ∘ Prod.map (α^[3]) α =
      Prod.map id (α^[2]) ∘ twistQuad hL hY.1 ∘ Prod.map α α := by
  have hshift := (twistQuad_restrictRange_of_isHYBESolution hL hI hY).2
  funext ⟨x, y⟩
  have hxy := congr_fun hshift (⟨α x, ⟨x, rfl⟩⟩, ⟨α y, ⟨y, rfl⟩⟩)
  exact Prod.ext (congr_arg (fun p ↦ p.1.1) hxy) (congr_arg (fun p ↦ p.2.1) hxy)

/-- For a left non-degenerate involutive Hom-quadratic set $(X, r, \alpha)$, the twist
$(X, r', \alpha)$ satisfies HYBE iff the restriction of $r$ to `Set.range α` is a YBE solution
satisfying $r \circ (\alpha^2 \times \mathrm{id}) = (\mathrm{id} \times \alpha^2) \circ r$ on
`Set.range α`. -/
theorem isHYBESolution_twistQuad_iff
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) (hQ : IsHomQuadratic r α) :
    IsHYBESolution (twistQuad hL hQ) α ↔
      IsYBESolution hQ.restrictRange ∧
        hQ.restrictRange ∘ Prod.map ((rangeEndo α)^[2]) id =
          Prod.map id ((rangeEndo α)^[2]) ∘ hQ.restrictRange := by
  let hq : HomLeftQuasigroup X := toHomLeftQuasigroup hL hQ
  have hquad : @LeftQuasigroup.toQuad X hq.toLeftQuasigroup = r :=
    toQuad_toHomLeftQuasigroup hL hI hQ
  have h1 : IsHYBESolution (twistQuad hL hQ) α ↔ IsLNDIHYBESolution (twistQuad hL hQ) α :=
    ⟨fun hY ↦ (isLNDIHYBESolution_iff_isLeftNondegenerate _ _).mpr
        ⟨isLeftNondegenerate_twistQuad hL hQ, involutive_twistQuad hL hQ, hY⟩,
      fun h ↦ h.2.2⟩
  have h2 : IsLNDIHYBESolution (twistQuad hL hQ) α ↔
      @IsHomCycleSet X (@HomLeftQuasigroup.twist X hq).toLeftQuasigroup α :=
    @HomLeftQuasigroup.isLNDIHYBESolution_toQuad_iff_isHomCycleSet X
      (@HomLeftQuasigroup.twist X hq)
  have h3 : @IsHomCycleSet X (@HomLeftQuasigroup.twist X hq).toLeftQuasigroup α ↔
      @IsImCycleSet X hq.toLeftQuasigroup α :=
    (@HomLeftQuasigroup.isImCycleSet_iff_isHomCycleSet_twist X hq).symm
  have h4 := @isImCycleSet_iff_restrictRange_ybe_and_shift X hq
  have hres : (@HomLeftQuasigroup.isHomQuadratic_toQuad X hq).restrictRange = hQ.restrictRange :=
    funext fun ⟨x, y⟩ ↦ Prod.ext
      (Subtype.ext (congr_arg Prod.fst (congr_fun hquad (x.1, y.1))))
      (Subtype.ext (congr_arg Prod.snd (congr_fun hquad (x.1, y.1))))
  rw [hres] at h4; exact h1.trans (h2.trans (h3.trans h4))

/-- For a left non-degenerate involutive Hom-quadratic set $(X, r, \alpha)$, the twist
$(X, r', \alpha)$ is a left non-degenerate involutive HYBE solution iff `hQ.restrictRange` is a YBE
solution satisfying
$r \circ (\alpha^2 \times \mathrm{id}) = (\mathrm{id} \times \alpha^2) \circ r$ on
`Set.range α`. -/
theorem isLNDIHYBESolution_twistQuad_iff
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) (hQ : IsHomQuadratic r α) :
    IsLNDIHYBESolution (twistQuad hL hQ) α ↔
      IsYBESolution hQ.restrictRange ∧
        hQ.restrictRange ∘ Prod.map ((rangeEndo α)^[2]) id =
          Prod.map id ((rangeEndo α)^[2]) ∘ hQ.restrictRange := by
  rw [← isHYBESolution_twistQuad_iff hL hI hQ]
  exact ⟨fun h ↦ h.2.2, fun hY ↦ (isLNDIHYBESolution_iff_isLeftNondegenerate _ _).mpr
    ⟨isLeftNondegenerate_twistQuad hL hQ, involutive_twistQuad hL hQ, hY⟩⟩

/-- If $(X, r, \alpha)$ is a left non-degenerate involutive Hom-quadratic set such that $r$ is a
YBE solution and $r \circ (\alpha^3 \times \alpha) = (\alpha \times \alpha^3) \circ r$, then the
twist $(X, r', \alpha)$ is a left non-degenerate involutive HYBE solution. -/
theorem isLNDIHYBESolution_twistQuad_of_isYBESolution
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) (hQ : IsHomQuadratic r α)
    (hY : IsYBESolution r) (h3 : r ∘ Prod.map (α^[3]) α = Prod.map α (α^[3]) ∘ r) :
    IsLNDIHYBESolution (twistQuad hL hQ) α := by
  refine (isLNDIHYBESolution_twistQuad_iff hL hI hQ).mpr ⟨hQ.isYBESolution_restrictRange hY, ?_⟩
  funext ⟨⟨_, ⟨x, rfl⟩⟩, ⟨_, ⟨y, rfl⟩⟩⟩
  have hxy := congr_fun h3 (x, y)
  have hqxy := (isHomQuadratic_iff_forall r α).mp hQ x y
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (r (α (α (α x)), α y)).1 = (r (α x, α y)).1
    exact (congr_arg Prod.fst hxy).trans (congr_arg Prod.fst hqxy).symm
  · change (r (α (α (α x)), α y)).2 = α (α (r (α x, α y)).2)
    have hsnd : (r (α (α (α x)), α y)).2 = α (α (α (r (x, y)).2)) := congr_arg Prod.snd hxy
    have hqsnd : (r (α x, α y)).2 = α (r (x, y)).2 := congr_arg Prod.snd hqxy
    rw [hsnd, hqsnd]

end IterateShiftAndYBEBridge

end Papers.arxiv_2212_00274

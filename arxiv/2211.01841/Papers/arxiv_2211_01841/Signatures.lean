module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémie Koenig, "Grounding Game Semantics
   in Categorical Algebra", arXiv:2211.01841, https://arxiv.org/abs/2211.01841, DOI:
   https://doi.org/10.4204/EPTCS.372.26. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.PFunctor.Free
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.PFunctor.Univariate.Basic
public import Mathlib.Data.PFunctor.Univariate.M

/-!
# Effect Signatures, Free Algebras, and Final Coalgebras

Formalization of Section 2 ("Models of computational side-effects") of Jérémie Koenig,
*Grounding Game Semantics in Categorical Algebra* (`arXiv:2211.01841`, EPTCS 372, 2022).

## Main definitions

- `Papers.arxiv_2211_01841.EffectSignature`: effect signatures, identified 1:1 with Mathlib's
  `PFunctor` (`main.tex:404-416`).
- `Papers.arxiv_2211_01841.Term`: finite terms over an effect signature, identified 1:1 with
  Cslib's `PFunctor.FreeM` (`main.tex:465-478`).
- `Papers.arxiv_2211_01841.sigFunctor` and `Papers.arxiv_2211_01841.sigPlusFunctor`: the
  `Set`-endofunctors $X \mapsto E X$ and $Y \mapsto E Y + X$ (`main.tex:435-442, 542-546`).
- `Papers.arxiv_2211_01841.freeAlgFunctor` and `Papers.arxiv_2211_01841.freeAlgAdjunction`:
  the left adjoint to the forgetful functor $\mathbf{Set}^E \to \mathbf{Set}$ (`main.tex:505-536`).
- `Papers.arxiv_2211_01841.Coterm` and `Papers.arxiv_2211_01841.cotermCoalg`: the final
  coalgebra $E^\infty X = \nu Y.\, E Y + X$ via Mathlib's `PFunctor.M` (`main.tex:685-695`).
- `Papers.arxiv_2211_01841.GreetingMonad` and `Papers.arxiv_2211_01841.greetingSig`:
  running monadic and algebraic Examples 1 and 2 (`main.tex:287-331, 355-386`).

## Main results

- `Papers.arxiv_2211_01841.termAlg_initial`: $\langle E^* \varnothing, c^E_\varnothing \rangle$
  is initial in $\mathbf{Set}^E$ (`main.tex:538-541`).
- `Papers.arxiv_2211_01841.termPlusAlg_initial`: $\langle E^* X, [c^E_X, \eta^E_X] \rangle$ is
  initial for $Y \mapsto E Y + X$, with $\phi_{\alpha,\rho} = \epsilon_\alpha \circ E^*\rho$ and
  $\epsilon_\alpha = \phi_{\alpha, \mathrm{id}_A}$ (`main.tex:542-572`).
- `Papers.arxiv_2211_01841.cotermCoalg_terminal`: $\langle E^\infty X, d^E_X \rangle$ is
  terminal for $Y \mapsto E Y + X$ (`main.tex:685-695`).
-/

public section

universe u v

namespace Papers.arxiv_2211_01841

open CategoryTheory

/-! ### Running Examples (Examples 1 and 2) -/

/-- The monad $T X := (\Sigma^* \times X_\bot)^\mathbbm{2}$ from Example 1 (`main.tex:287-331`). -/
@[expose]
def GreetingMonad (α : Type u) (X : Type u) : Type u :=
  Bool → List α × Option X

namespace GreetingMonad

/-- Functorial action of `GreetingMonad α`. -/
@[expose]
def map {α X Y : Type u} (f : X → Y) (t : GreetingMonad α X) : GreetingMonad α Y :=
  fun b ↦ ((t b).1, Option.map f (t b).2)

/-- Unit $\eta(x) := b \mapsto (\epsilon, x)$ of `GreetingMonad α`. -/
@[expose]
def eta {α X : Type u} (x : X) : GreetingMonad α X :=
  fun _ ↦ ([], some x)

/-- Multiplication $\mu : T (T X) \to T X$ of `GreetingMonad α`. -/
@[expose]
def mu {α X : Type u} (t : GreetingMonad α (GreetingMonad α X)) : GreetingMonad α X :=
  fun b ↦
    match t b with
    | (s, none) => (s, none)
    | (s, some g) => (s ++ (g b).1, (g b).2)

/-- Kleisli composition $\mu \circ T g \circ f$ in `GreetingMonad α`. -/
@[expose]
def kleisliComp {α A B C : Type u}
    (f : A → GreetingMonad α B) (g : B → GreetingMonad α C) : A → GreetingMonad α C :=
  fun a ↦ mu (map g (f a))

/-- Left unit law $\mu \circ \eta = \mathrm{id}$ for `GreetingMonad`. -/
theorem mu_eta {α X : Type u} (t : GreetingMonad α X) : mu (eta t) = t := by
  funext b
  rfl

/-- Right unit law $\mu \circ T \eta = \mathrm{id}$ for `GreetingMonad`. -/
theorem mu_map_eta {α X : Type u} (t : GreetingMonad α X) : mu (map eta t) = t := by
  funext b
  simp only [mu, map]
  cases h : t b with
  | mk s o =>
    cases o with
    | none => rfl
    | some x => simp [eta]

/-- Associativity law $\mu \circ \mu = \mu \circ T \mu$ for `GreetingMonad`. -/
theorem mu_assoc {α X : Type u}
    (t : GreetingMonad α (GreetingMonad α (GreetingMonad α X))) :
    mu (mu t) = mu (map mu t) := by
  funext b
  simp only [mu, map]
  cases h1 : t b with
  | mk s1 o1 =>
    cases o1 with
    | none => rfl
    | some g1 =>
      simp only [Option.map_some]
      cases h2 : g1 b with
      | mk s2 o2 =>
        cases o2 with
        | none => simp [mu, h2]
        | some g2 => simp [mu, h2, List.append_assoc]

/-- The $\mathsf{readbit} \in T \mathbbm{2}$ operation of Example 1 (`main.tex:311-315`). -/
@[expose]
def readbit {α : Type u} : GreetingMonad α (ULift Bool) :=
  fun b ↦ ([], some ⟨b⟩)

/-- The $\mathsf{print} : \Sigma^* \to T \mathbbm{1}$ operation of Example 1
(`main.tex:312-316`). -/
@[expose]
def print {α : Type u} (s : List α) : GreetingMonad α PUnit :=
  fun _ ↦ (s, some PUnit.unit)

/-- The $\mathsf{stop} \in T \varnothing$ operation of Example 1 (`main.tex:313-317`). -/
@[expose]
def stop {α : Type u} : GreetingMonad α PEmpty :=
  fun _ ↦ ([], none)

/-- The running imperative program `greeting` of (2) interpreted in `GreetingMonad Char`
(`main.tex:247-254, 320-330`). -/
@[expose]
def greeting : PUnit.{1} → GreetingMonad Char PEmpty.{1} :=
  kleisliComp
    (kleisliComp (fun _ ↦ readbit)
      (fun b ↦ if b.down then print "Hi".toList else print "Hello".toList))
    (fun _ ↦ stop)

/-- Evaluation of `greeting PUnit.unit` matches the piecewise formula of Example 1
(`main.tex:325-329`). -/
theorem greeting_apply (b : Bool) :
    greeting PUnit.unit b = if b then ("Hi".toList, none) else ("Hello".toList, none) := by
  cases b <;> rfl

end GreetingMonad

/-! ### Effect Signatures and Finite Terms (Sections 2.2 and 2.3) -/

/-- An effect signature consists of a set of function symbols and an arity set for each symbol;
this is literally Mathlib's polynomial functor `PFunctor.{u, u}` (`main.tex:404-416`). -/
abbrev EffectSignature := PFunctor.{u, u}

/-- Finite terms $E^* X$ over an effect signature $E$ with variables in $X$, identified 1:1 with
Cslib's `PFunctor.FreeM` (`main.tex:465-478`). -/
abbrev Term (E : EffectSignature.{u}) (X : Type v) := PFunctor.FreeM E X

/-- Function symbols for Example 2 (`main.tex:355-386`): $\mathsf{readbit} : 2$,
$\mathsf{print}[s] : 1$ for $s \in \Sigma^*$, and $\mathsf{stop} : 0$. -/
inductive GreetingOp (α : Type u) : Type u
  | readbit
  | print (s : List α)
  | stop

/-- The algebraic effect signature of Example 2 (`main.tex:355-386`). -/
@[expose]
def greetingSig (α : Type u) : EffectSignature.{u} where
  A := GreetingOp α
  B
    | .readbit => ULift Bool
    | .print _ => PUnit
    | .stop => PEmpty

/-- The term representing `greeting` in Example 2 (`main.tex:364-369`). -/
@[expose]
def greetingTerm : Term (greetingSig Char) PEmpty.{1} :=
  PFunctor.FreeM.liftBind .readbit fun b ↦
    match b.down with
    | true => PFunctor.FreeM.liftBind (.print "Hi".toList) fun _ ↦
        PFunctor.FreeM.liftBind .stop PEmpty.elim
    | false => PFunctor.FreeM.liftBind (.print "Hello".toList) fun _ ↦
        PFunctor.FreeM.liftBind .stop PEmpty.elim

/-- The signature `readnat : ℕ` mentioned in Section 2.2 (`main.tex:419-424`), having a single
function symbol of countably infinite arity `ULift ℕ`. -/
@[expose]
def readnatSig : EffectSignature.{u} where
  A := PUnit
  B _ := ULift ℕ

/-- The `Set`-endofunctor $E X := \sum_{m \in E} \prod_{n \in \mathsf{ar}(m)} X$ associated with
an effect signature $E$ (Definition `\ref{def:sigendo}`, `main.tex:435-442`). -/
@[expose]
def sigFunctor (E : EffectSignature.{u}) : Type u ⥤ Type u where
  obj X := E.Obj X
  map f := TypeCat.ofHom (E.map f)
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

/-- The `Set`-endofunctor $Y \mapsto E Y + X$ used to characterize $E^* X$ as an initial algebra
and $E^\infty X$ as a terminal coalgebra (`main.tex:542-546, 661-687`). -/
@[expose]
def sigPlusFunctor (E : EffectSignature.{u}) (X : Type u) : Type u ⥤ Type u where
  obj Y := E.Obj Y ⊕ X
  map f := TypeCat.ofHom (Sum.map (E.map f) id)
  map_id _ := by
    ext y
    cases y <;> rfl
  map_comp _ _ := by
    ext y
    cases y <;> rfl

/-- Term-algebra structure map $c^E_X : E (E^* X) \to E^* X$ (`main.tex:510-517`). -/
@[expose]
def termAlgStr (E : EffectSignature.{u}) (X : Type u) : E.Obj (Term E X) → Term E X :=
  fun p ↦ PFunctor.FreeM.liftBind p.fst p.snd

/-- The free $E$-algebra $\langle E^* X, c^E_X \rangle$ in $\mathbf{Set}^E$
(`main.tex:509-518`). -/
@[expose]
def termAlg (E : EffectSignature.{u}) (X : Type u) :
    Endofunctor.Algebra (sigFunctor E) where
  a := Term E X
  str := TypeCat.ofHom (termAlgStr E X)

/-- Evaluation map $\phi_{\alpha,\rho} : E^* X \to A$ of terms into an $E$-algebra
$\alpha : E A \to A$ under variable assignment $\rho : X \to A$ (`main.tex:547-572`). -/
@[expose]
def evalTerm {E : EffectSignature.{u}} {X A : Type u}
    (α : E.Obj A → A) (ρ : X → A) : Term E X → A
  | .pure x => ρ x
  | .liftBind m k => α ⟨m, fun n ↦ evalTerm α ρ (k n)⟩

lemma evalTerm_pure {E : EffectSignature.{u}} {X A : Type u}
    (α : E.Obj A → A) (ρ : X → A) (x : X) :
    evalTerm α ρ (PFunctor.FreeM.pure x) = ρ x :=
  rfl

lemma evalTerm_liftBind {E : EffectSignature.{u}} {X A : Type u}
    (α : E.Obj A → A) (ρ : X → A) (m : E.A) (k : E.B m → Term E X) :
    evalTerm α ρ (PFunctor.FreeM.liftBind m k) = α ⟨m, fun n ↦ evalTerm α ρ (k n)⟩ :=
  rfl

/-- Algebra-homomorphism uniqueness for `evalTerm`: any $E$-algebra morphism agreeing with $\rho$
on variables equals `evalTerm α ρ`. -/
theorem evalTerm_unique {E : EffectSignature.{u}} {X A : Type u}
    (α : E.Obj A → A) (ρ : X → A) (f : Term E X → A)
    (hvar : ∀ x, f (PFunctor.FreeM.pure x) = ρ x)
    (hop : ∀ m k, f (PFunctor.FreeM.liftBind m k) = α ⟨m, fun n ↦ f (k n)⟩) :
    f = evalTerm α ρ := by
  funext t
  induction t with
  | pure x => exact hvar x
  | liftBind m k ih =>
    rw [hop, evalTerm_liftBind]
    congr 1
    exact Sigma.ext rfl (heq_of_eq (funext ih))

/-- Counit evaluation $\epsilon^E_\alpha : E^* A \to A$ for an $E$-algebra
$\langle A, \alpha \rangle$ (`main.tex:521-530`). -/
@[expose]
def evalCounit {E : EffectSignature.{u}} (A : Endofunctor.Algebra (sigFunctor E)) :
    Term E A.a → A.a :=
  evalTerm (fun p ↦ A.str p) id

/-- Relation $\phi_{\alpha,\rho} = \epsilon^E_\alpha \circ E^* \rho$ (`main.tex:571`). -/
theorem evalTerm_eq_evalCounit_comp_map {E : EffectSignature.{u}} {X : Type u}
    (A : Endofunctor.Algebra (sigFunctor E)) (ρ : X → A.a) (t : Term E X) :
    evalTerm (fun p ↦ A.str p) ρ t = evalCounit A (PFunctor.FreeM.map ρ t) := by
  induction t with
  | pure x => rfl
  | liftBind m k ih =>
    change evalTerm (fun p ↦ A.str p) ρ (PFunctor.FreeM.liftBind m k) =
      evalCounit A (PFunctor.FreeM.liftBind m fun n ↦ PFunctor.FreeM.map ρ (k n))
    simp only [evalCounit, evalTerm_liftBind]
    congr 1
    exact Sigma.ext rfl (heq_of_eq (funext ih))

/-- Relation $\epsilon^E_\alpha = \phi_{\alpha, \mathrm{id}_A}$ (`main.tex:572`). -/
theorem evalCounit_eq_evalTerm_id {E : EffectSignature.{u}}
    (A : Endofunctor.Algebra (sigFunctor E)) :
    evalCounit A = evalTerm (fun p ↦ A.str p) id :=
  rfl

/-- The free $E$-algebra functor $\mathbf{Set} \to \mathbf{Set}^E$ mapping $X \mapsto
\langle E^* X, c^E_X \rangle$ (`main.tex:505-520`). -/
@[expose]
def freeAlgFunctor (E : EffectSignature.{u}) :
    Type u ⥤ Endofunctor.Algebra (sigFunctor E) where
  obj X := termAlg E X
  map f :=
    { f := TypeCat.ofHom (PFunctor.FreeM.map f)
      h := by
        ext p
        cases p
        rfl }
  map_id X := by
    apply Endofunctor.Algebra.Hom.ext
    ext t
    exact PFunctor.FreeM.id_map t
  map_comp f g := by
    apply Endofunctor.Algebra.Hom.ext
    ext t
    exact PFunctor.FreeM.comp_map g f t

/-- Free-forgetful adjunction $\langle E^*, c^E \rangle \dashv U : \mathbf{Set}^E \to \mathbf{Set}$
(`main.tex:505-536`). -/
@[expose]
def freeAlgAdjunction (E : EffectSignature.{u}) :
    freeAlgFunctor E ⊣ Endofunctor.Algebra.forget (sigFunctor E) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A ↦
        { toFun := fun g ↦ TypeCat.ofHom fun x ↦ g.f (PFunctor.FreeM.pure x)
          invFun := fun ρ ↦
            { f := TypeCat.ofHom (evalTerm (fun p ↦ A.str p) ρ)
              h := by
                ext p
                cases p
                rfl }
          left_inv := fun g ↦ by
            apply Endofunctor.Algebra.Hom.ext
            ext t
            have hfun := evalTerm_unique (fun p ↦ A.str p)
              (fun x ↦ g.f (PFunctor.FreeM.pure x)) (fun t ↦ g.f t)
              (fun _ ↦ rfl)
              (fun m k ↦ by
                have h := congrArg (fun φ ↦ φ ⟨m, k⟩) g.h
                exact h.symm)
            exact (congrFun hfun t).symm
          right_inv := fun ρ ↦ by
            ext x
            rfl }
      homEquiv_naturality_left_symm := fun {X' X Y} f ρ ↦ by
        apply Endofunctor.Algebra.Hom.ext
        ext t
        change evalTerm (fun p ↦ Y.str p) (fun x ↦ ρ (f x)) t =
          evalTerm (fun p ↦ Y.str p) ρ (PFunctor.FreeM.map f t)
        induction t with
        | pure x => rfl
        | liftBind m k ih =>
          change Y.str ⟨m, fun n ↦ evalTerm (fun p ↦ Y.str p) (fun x ↦ ρ (f x)) (k n)⟩ =
            Y.str ⟨m, fun n ↦ evalTerm (fun p ↦ Y.str p) ρ (PFunctor.FreeM.map f (k n))⟩
          congr 1
          exact Sigma.ext rfl (heq_of_eq (funext ih))
      homEquiv_naturality_right := fun g h ↦ by
        ext x
        rfl }

/-- Initiality of $\mu E = \langle E^* \varnothing, c^E_\varnothing \rangle$ in $\mathbf{Set}^E$
(`main.tex:538-541`). -/
def termAlg_initial (E : EffectSignature.{u}) :
    Limits.IsInitial (termAlg E PEmpty) :=
  Limits.IsInitial.ofUniqueHom
    (fun A ↦
      { f := TypeCat.ofHom (evalTerm (fun p ↦ A.str p) PEmpty.elim)
        h := by
          ext p
          cases p
          rfl })
    (fun A g ↦ by
      apply Endofunctor.Algebra.Hom.ext
      ext t
      have hfun := evalTerm_unique (fun p ↦ A.str p) PEmpty.elim (fun t ↦ g.f t)
        (fun x ↦ PEmpty.elim x)
        (fun m k ↦ by
          have h := congrArg (fun φ ↦ φ ⟨m, k⟩) g.h
          exact h.symm)
      exact congrFun hfun t)

/-- The algebra $\langle E^* X, [c^E_X, \eta^E_X] \rangle$ for the endofunctor $Y \mapsto E Y + X$
(`main.tex:542-546`). -/
@[expose]
def termPlusAlg (E : EffectSignature.{u}) (X : Type u) :
    Endofunctor.Algebra (sigPlusFunctor E X) where
  a := Term E X
  str := TypeCat.ofHom (Sum.elim (termAlgStr E X) PFunctor.FreeM.pure)

/-- Initiality of $\langle E^* X, [c^E_X, \eta^E_X] \rangle$ for the endofunctor $Y \mapsto E Y + X$
(`main.tex:542-572`). -/
def termPlusAlg_initial (E : EffectSignature.{u}) (X : Type u) :
    Limits.IsInitial (termPlusAlg E X) :=
  Limits.IsInitial.ofUniqueHom
    (fun A ↦
      { f := TypeCat.ofHom
          (evalTerm (fun p ↦ A.str (Sum.inl p)) (fun x ↦ A.str (Sum.inr x)))
        h := by
          ext y
          cases y with
          | inl p => cases p; rfl
          | inr x => rfl })
    (fun A g ↦ by
      apply Endofunctor.Algebra.Hom.ext
      ext t
      have hfun := evalTerm_unique
        (fun p ↦ A.str (Sum.inl p))
        (fun x ↦ A.str (Sum.inr x))
        (fun t ↦ g.f t)
        (fun x ↦ by
          have h := congrArg (fun φ ↦ φ (Sum.inr x)) g.h
          exact h.symm)
        (fun m k ↦ by
          have h := congrArg (fun φ ↦ φ (Sum.inl ⟨m, k⟩)) g.h
          exact h.symm)
      exact congrFun hfun t)

/-! ### Final Coalgebras (Section 2.4) -/

/-- The polynomial functor representing $Y \mapsto E Y + X$, obtained by adjoining nullary symbols
indexed by $X$. -/
@[expose]
def plusConstSig (E : EffectSignature.{u}) (X : Type u) : EffectSignature.{u} where
  A := E.A ⊕ X
  B
    | .inl m => E.B m
    | .inr _ => PEmpty

/-- Equivalence between `(plusConstSig E X).Obj Y` and `E.Obj Y ⊕ X`. -/
@[expose]
def plusConstObjEquiv (E : EffectSignature.{u}) (X Y : Type u) :
    (plusConstSig E X).Obj Y ≃ E.Obj Y ⊕ X where
  toFun
    | ⟨.inl m, k⟩ => Sum.inl ⟨m, k⟩
    | ⟨.inr x, _⟩ => Sum.inr x
  invFun
    | .inl ⟨m, k⟩ => ⟨.inl m, k⟩
    | .inr x => ⟨.inr x, PEmpty.elim⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => Sigma.ext rfl (heq_of_eq (funext fun e ↦ PEmpty.elim e))
  right_inv
    | .inl ⟨_, _⟩ => rfl
    | .inr _ => rfl

/-- The final coalgebra carrier $E^\infty X := \nu Y.\, E Y + X$, built via Mathlib's `PFunctor.M`
(`main.tex:685-695`). -/
abbrev Coterm (E : EffectSignature.{u}) (X : Type u) : Type u :=
  PFunctor.M (plusConstSig E X)

/-- Structure map $d^E_X : E^\infty X \to E (E^\infty X) + X$ of the final coalgebra
(`main.tex:685-695`). -/
@[expose]
def cotermDest (E : EffectSignature.{u}) (X : Type u) :
    Coterm E X → E.Obj (Coterm E X) ⊕ X :=
  fun t ↦ plusConstObjEquiv E X (Coterm E X) (PFunctor.M.dest t)

/-- The coalgebra $\langle E^\infty X, d^E_X \rangle$ for $Y \mapsto E Y + X$
(`main.tex:685-695`). -/
@[expose]
def cotermCoalg (E : EffectSignature.{u}) (X : Type u) :
    Endofunctor.Coalgebra (sigPlusFunctor E X) where
  V := Coterm E X
  str := TypeCat.ofHom (cotermDest E X)

/-- Unique coalgebra morphism $\psi_\delta : Q \to E^\infty X$ into the final coalgebra
(`main.tex:688-695`). -/
@[expose]
def cotermCorec {E : EffectSignature.{u}} {X Q : Type u}
    (δ : Q → E.Obj Q ⊕ X) : Q → Coterm E X :=
  PFunctor.M.corec fun q ↦ (plusConstObjEquiv E X Q).symm (δ q)

/-- Destructor computation rule for `cotermCorec`. -/
theorem cotermDest_cotermCorec {E : EffectSignature.{u}} {X Q : Type u}
    (δ : Q → E.Obj Q ⊕ X) (q : Q) :
    cotermDest E X (cotermCorec δ q) = Sum.map (E.map (cotermCorec δ)) id (δ q) := by
  unfold cotermDest cotermCorec
  rw [PFunctor.M.dest_corec]
  cases h : δ q with
  | inl p =>
    cases p
    rfl
  | inr v => rfl

/-- Terminality of $\langle E^\infty X, d^E_X \rangle = \nu Y.\, E Y + X$ in the category of
coalgebras for $Y \mapsto E Y + X$ (`main.tex:685-695`). -/
def cotermCoalg_terminal (E : EffectSignature.{u}) (X : Type u) :
    Limits.IsTerminal (cotermCoalg E X) :=
  Limits.IsTerminal.ofUniqueHom
    (fun Q ↦
      { f := TypeCat.ofHom (cotermCorec fun q ↦ Q.str q)
        h := by
          ext q
          change Sum.map (E.map (cotermCorec fun q' ↦ Q.str q')) id (Q.str q) =
            plusConstObjEquiv E X (Coterm E X)
              (PFunctor.M.dest (PFunctor.M.corec
                (fun q' ↦ (plusConstObjEquiv E X Q.V).symm (Q.str q')) q))
          rw [PFunctor.M.dest_corec]
          cases hq : Q.str q with
          | inl p =>
            cases p
            rfl
          | inr x => rfl })
    (fun Q g ↦ by
      apply Endofunctor.Coalgebra.Hom.ext
      ext q
      have huniq := PFunctor.M.corec_unique
        (g := fun q' ↦ (plusConstObjEquiv E X Q.V).symm (Q.str q'))
        (f := fun q' : Q.V ↦ (g.f q' : Coterm E X))
        (fun q' ↦ by
          have hg : Sum.map (E.map fun q'' : Q.V ↦ (g.f q'' : Coterm E X)) id (Q.str q') =
              plusConstObjEquiv E X (Coterm E X) (PFunctor.M.dest (g.f q' : Coterm E X)) :=
            congrArg (fun φ ↦ φ q') g.h
          have hg' := congrArg (plusConstObjEquiv E X (Coterm E X)).symm hg
          simp only [Equiv.symm_apply_apply] at hg'
          rw [← hg']
          cases hq : Q.str q' with
          | inl p =>
            cases p
            rfl
          | inr x =>
            simp only [plusConstObjEquiv, Equiv.coe_fn_symm_mk, Sum.map_inr, id_eq]
            exact Sigma.ext rfl (heq_of_eq (funext fun e ↦ PEmpty.elim e)))
      exact congrFun huniq q)

end Papers.arxiv_2211_01841

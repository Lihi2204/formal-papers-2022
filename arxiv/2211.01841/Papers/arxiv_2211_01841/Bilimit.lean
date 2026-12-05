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

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Papers.arxiv_2211_01841.PointedDCPO

/-!
# Minimal Invariance and Initial-Algebra / Terminal-Coalgebra Coincidence in $\mathbf{DCPO}_{\bot!}$

Formalization of the coincidence of initial algebras and terminal coalgebras for locally
Scott-continuous ($\mathbf{DCPO}_{\bot!}$-enriched) endofunctors on $\mathbf{DCPO}_{\bot!}$,
Section 3.3 (`main.tex:1150-1157`) of Jérémie Koenig,
*Grounding Game Semantics in Categorical Algebra* (`arXiv:2211.01841`, EPTCS 372, 2022).

## Main definitions

- `Papers.arxiv_2211_01841.LocallyContinuous`: locally Scott-continuous endofunctors on
  `PointedDCPO`.
- `Papers.arxiv_2211_01841.truncIter`: finite-depth truncation iterates $\pi_k$ of an
  algebra-coalgebra isomorphism `F.obj A ≅ A`.
- `Papers.arxiv_2211_01841.bilimit` and `Papers.arxiv_2211_01841.bilimitIso`: the
  Smyth–Plotkin projective bilimit $\varprojlim_n F^n(0)$ and its canonical isomorphism
  $F(\varprojlim_n F^n(0)) \cong \varprojlim_n F^n(0)$.

## Main results

- `Papers.arxiv_2211_01841.isInitial_of_minimalInvariant` and
  `Papers.arxiv_2211_01841.isTerminal_of_minimalInvariant`: any minimal-invariant fixed point
  of a locally continuous endofunctor carries both the initial algebra and the terminal coalgebra.
- `Papers.arxiv_2211_01841.exists_coinciding_initial_algebra_terminal_coalgebra`: every locally
  continuous endofunctor $F : \mathbf{DCPO}_{\bot!} \to \mathbf{DCPO}_{\bot!}$ admits a
  coinciding initial algebra and terminal coalgebra $\mu F = \nu F$ with $c^{-1} = d$
  (`main.tex:1150-1157`).
-/

public section

universe u

namespace Papers.arxiv_2211_01841

open CategoryTheory

/-! ### Locally Continuous Endofunctors and Minimal Invariance -/

/-- An endofunctor $F : \mathbf{DCPO}_{\bot!} \to \mathbf{DCPO}_{\bot!}$ is locally
Scott-continuous ($\mathbf{DCPO}_{\bot!}$-enriched) when its action on hom-posets is
Scott-continuous (`main.tex:1150-1157`). -/
@[expose]
def LocallyContinuous (F : PointedDCPO.{u} ⥤ PointedDCPO.{u}) : Prop :=
  ∀ A B : PointedDCPO.{u}, ScottContinuous (fun f : A ⟶ B ↦ F.map f)

namespace LocallyContinuous

variable {F : PointedDCPO.{u} ⥤ PointedDCPO.{u}}

/-- A locally continuous endofunctor is monotone on morphisms. -/
theorem monotone (hF : LocallyContinuous F) {A B : PointedDCPO.{u}} {f g : A ⟶ B} (h : f ≤ g) :
    F.map f ≤ F.map g :=
  (hF A B).monotone h

/-- A locally continuous endofunctor preserves directed suprema of morphisms indexed by `ℕ`. -/
theorem map_iSup (hF : LocallyContinuous F) {A B : PointedDCPO.{u}}
    {f : ℕ → (A ⟶ B)} (hf : Monotone f) :
    F.map (⨆ n, f n) = ⨆ n, F.map (f n) := by
  have h1 : IsLUB ((fun g ↦ F.map g) '' Set.range f) (F.map (⨆ n, f n)) :=
    (CompletePartialOrder.scottContinuous.mp (hF A B)) (Set.range_nonempty f)
      hf.directed_le.directedOn_range
  have hmono : Monotone (fun n ↦ F.map (f n)) := fun _ _ hmn ↦ hF.monotone (hf hmn)
  have h2 : IsLUB (Set.range fun n ↦ F.map (f n)) (⨆ n, F.map (f n)) :=
    hmono.directed_le.directedOn_range.isLUB_sSup
  rw [← Set.range_comp] at h1
  exact h1.unique h2

end LocallyContinuous

/-- Finite-depth truncation iterates $\pi_k : A \to A$ of an algebra-coalgebra isomorphism
`iso : F.obj A ≅ A`, defined by $\pi_0 = \bot$ and $\pi_{k+1} = d \circ F(\pi_k) \circ c$. -/
@[expose]
def truncIter {F : PointedDCPO.{u} ⥤ PointedDCPO.{u}} {A : PointedDCPO.{u}}
    (iso : F.obj A ≅ A) : ℕ → (A ⟶ A)
  | 0 => ⊥
  | k + 1 => iso.inv ≫ F.map (truncIter iso k) ≫ iso.hom

/-- The truncation iterates `truncIter iso` form a monotone sequence. -/
theorem truncIter_mono {F : PointedDCPO.{u} ⥤ PointedDCPO.{u}} (hF : LocallyContinuous F)
    {A : PointedDCPO.{u}} (iso : F.obj A ≅ A) : Monotone (truncIter iso) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    intro a
    exact PointedDCPO.hom_monotone iso.hom (hF.monotone ih (iso.inv a))

private lemma iSup_shift {α : Type*} [CompletePartialOrder α] {f : ℕ → α} (hf : Monotone f) :
    (⨆ k, f (k + 1)) = ⨆ k, f k := by
  have hS : Monotone (fun k ↦ f (k + 1)) := fun _ _ hle ↦ hf (Nat.succ_le_succ hle)
  apply le_antisymm
  · exact hS.directed_le.iSup_le fun k ↦ hf.directed_le.le_iSup (k + 1)
  · exact hf.directed_le.iSup_le fun k ↦ (hf (Nat.le_succ k)).trans (hS.directed_le.le_iSup k)

private lemma iSup_comp_right {A B C : PointedDCPO.{u}} {f : ℕ → (A ⟶ B)} (hf : Monotone f)
    (g : B ⟶ C) : (⨆ k, f k) ≫ g = ⨆ k, (f k ≫ g) := by
  have hlub := (CompletePartialOrder.scottContinuous.mp
    (PointedDCPO.scottContinuous_comp_right g)) (Set.range_nonempty f)
    hf.directed_le.directedOn_range
  have hmono : Monotone (fun k ↦ f k ≫ g) := fun _ _ hle a ↦
    PointedDCPO.hom_monotone g (hf hle a)
  rw [← Set.range_comp] at hlub
  exact hlub.unique hmono.directed_le.directedOn_range.isLUB_sSup

private lemma iSup_comp_left {A B C : PointedDCPO.{u}} (f : A ⟶ B) {g : ℕ → (B ⟶ C)}
    (hg : Monotone g) : f ≫ (⨆ k, g k) = ⨆ k, (f ≫ g k) := by
  have hlub := (CompletePartialOrder.scottContinuous.mp
    (PointedDCPO.scottContinuous_comp_left f)) (Set.range_nonempty g)
    hg.directed_le.directedOn_range
  have hmono : Monotone (fun k ↦ f ≫ g k) := fun _ _ hle a ↦ hg hle (f a)
  rw [← Set.range_comp] at hlub
  exact hlub.unique hmono.directed_le.directedOn_range.isLUB_sSup

/-- Minimal invariance implies initiality of the algebra $\langle A, c \rangle$: if $F$ is locally
continuous and $\bigsqcup^\uparrow_k \pi_k = \mathrm{id}_A$, then $\langle A, \mathrm{iso.hom}
\rangle$ is the initial $F$-algebra in $\mathbf{DCPO}_{\bot!}$. -/
noncomputable def isInitial_of_minimalInvariant
    {F : PointedDCPO.{u} ⥤ PointedDCPO.{u}} (hF : LocallyContinuous F)
    {A : PointedDCPO.{u}} (iso : F.obj A ≅ A)
    (hmin : ⨆ k, truncIter iso k = 𝟙 A) :
    Limits.IsInitial (⟨A, iso.hom⟩ : Endofunctor.Algebra F) := by
  let hSeq (B : Endofunctor.Algebra F) : ℕ → (A ⟶ B.a) :=
    Nat.rec ⊥ fun _ prev ↦ iso.inv ≫ F.map prev ≫ B.str
  have hSeq_mono : ∀ B : Endofunctor.Algebra F, Monotone (hSeq B) := by
    intro B
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      intro a
      exact PointedDCPO.hom_monotone B.str (hF.monotone ih (iso.inv a))
  refine Limits.IsInitial.ofUniqueHom
    (fun B ↦
      { f := ⨆ k, hSeq B k
        h := by
          have hmF : Monotone (fun k ↦ F.map (hSeq B k)) :=
            fun _ _ hle ↦ hF.monotone (hSeq_mono B hle)
          have hmFS : Monotone (fun k ↦ F.map (hSeq B k) ≫ B.str) :=
            fun _ _ hle a ↦ PointedDCPO.hom_monotone B.str (hmF hle a)
          have hFix : iso.inv ≫ F.map (⨆ k, hSeq B k) ≫ B.str = ⨆ k, hSeq B k := by
            rw [hF.map_iSup (hSeq_mono B), iSup_comp_right hmF B.str,
              iSup_comp_left iso.inv hmFS]
            exact iSup_shift (hSeq_mono B)
          calc
            F.map (⨆ k, hSeq B k) ≫ B.str
              = (iso.hom ≫ iso.inv) ≫ F.map (⨆ k, hSeq B k) ≫ B.str := by
                rw [iso.hom_inv_id, Category.id_comp]
            _ = iso.hom ≫ (iso.inv ≫ F.map (⨆ k, hSeq B k) ≫ B.str) := by
                rw [Category.assoc]
            _ = iso.hom ≫ (⨆ k, hSeq B k) := by rw [hFix] })
    (fun B g ↦ by
      apply Endofunctor.Algebra.Hom.ext
      have hTrunc : ∀ k, truncIter iso k ≫ g.f = hSeq B k := by
        intro k
        induction k with
        | zero =>
          ext a
          exact PointedDCPO.hom_map_bot g.f
        | succ k ih =>
          calc
            truncIter iso (k + 1) ≫ g.f
              = iso.inv ≫ F.map (truncIter iso k) ≫ (iso.hom ≫ g.f) := by
                simp only [truncIter, Category.assoc]
            _ = iso.inv ≫ F.map (truncIter iso k) ≫ (F.map g.f ≫ B.str) := by
                rw [← g.h]
            _ = iso.inv ≫ (F.map (truncIter iso k) ≫ F.map g.f) ≫ B.str := by
                simp only [Category.assoc]
            _ = iso.inv ≫ F.map (truncIter iso k ≫ g.f) ≫ B.str := by
                rw [← F.map_comp]
            _ = iso.inv ≫ F.map (hSeq B k) ≫ B.str := by rw [ih]
            _ = hSeq B (k + 1) := rfl
      calc
        g.f = (𝟙 A) ≫ g.f := (Category.id_comp g.f).symm
        _ = (⨆ k, truncIter iso k) ≫ g.f := by rw [hmin]
        _ = ⨆ k, (truncIter iso k ≫ g.f) := iSup_comp_right (truncIter_mono hF iso) g.f
        _ = ⨆ k, hSeq B k := by simp_rw [hTrunc])

/-- Minimal invariance implies terminality of the coalgebra $\langle A, d \rangle$: if $F$ is
locally continuous and $\bigsqcup^\uparrow_k \pi_k = \mathrm{id}_A$, then
$\langle A, \mathrm{iso.inv} \rangle$ is the terminal $F$-coalgebra in $\mathbf{DCPO}_{\bot!}$. -/
noncomputable def isTerminal_of_minimalInvariant
    {F : PointedDCPO.{u} ⥤ PointedDCPO.{u}} (hF : LocallyContinuous F)
    {A : PointedDCPO.{u}} (iso : F.obj A ≅ A)
    (hmin : ⨆ k, truncIter iso k = 𝟙 A) :
    Limits.IsTerminal (⟨A, iso.inv⟩ : Endofunctor.Coalgebra F) := by
  let uSeq (Q : Endofunctor.Coalgebra F) : ℕ → (Q.V ⟶ A) :=
    Nat.rec ⊥ fun _ prev ↦ Q.str ≫ F.map prev ≫ iso.hom
  have uSeq_mono : ∀ Q : Endofunctor.Coalgebra F, Monotone (uSeq Q) := by
    intro Q
    apply monotone_nat_of_le_succ
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      intro q
      exact PointedDCPO.hom_monotone iso.hom (hF.monotone ih (Q.str q))
  refine Limits.IsTerminal.ofUniqueHom
    (fun Q ↦
      { f := ⨆ k, uSeq Q k
        h := by
          have hmF : Monotone (fun k ↦ F.map (uSeq Q k)) :=
            fun _ _ hle ↦ hF.monotone (uSeq_mono Q hle)
          have hmFH : Monotone (fun k ↦ F.map (uSeq Q k) ≫ iso.hom) :=
            fun _ _ hle x ↦ PointedDCPO.hom_monotone iso.hom (hmF hle x)
          have hFix : Q.str ≫ F.map (⨆ k, uSeq Q k) ≫ iso.hom = ⨆ k, uSeq Q k := by
            rw [hF.map_iSup (uSeq_mono Q), iSup_comp_right hmF iso.hom,
              iSup_comp_left Q.str hmFH]
            exact iSup_shift (uSeq_mono Q)
          calc
            Q.str ≫ F.map (⨆ k, uSeq Q k)
              = Q.str ≫ F.map (⨆ k, uSeq Q k) ≫ (iso.hom ≫ iso.inv) := by
                rw [iso.hom_inv_id, Category.comp_id]
            _ = (Q.str ≫ F.map (⨆ k, uSeq Q k) ≫ iso.hom) ≫ iso.inv := by
                simp only [Category.assoc]
            _ = (⨆ k, uSeq Q k) ≫ iso.inv := by rw [hFix] })
    (fun Q g ↦ by
      apply Endofunctor.Coalgebra.Hom.ext
      have hTrunc : ∀ k, g.f ≫ truncIter iso k = uSeq Q k := by
        intro k
        induction k with
        | zero =>
          ext q
          rfl
        | succ k ih =>
          calc
            g.f ≫ truncIter iso (k + 1)
              = (g.f ≫ iso.inv) ≫ F.map (truncIter iso k) ≫ iso.hom := by
                simp only [truncIter, Category.assoc]
            _ = (Q.str ≫ F.map g.f) ≫ F.map (truncIter iso k) ≫ iso.hom := by
                rw [← g.h]
            _ = Q.str ≫ (F.map g.f ≫ F.map (truncIter iso k)) ≫ iso.hom := by
                simp only [Category.assoc]
            _ = Q.str ≫ F.map (g.f ≫ truncIter iso k) ≫ iso.hom := by
                rw [← F.map_comp]
            _ = Q.str ≫ F.map (uSeq Q k) ≫ iso.hom := by rw [ih]
            _ = uSeq Q (k + 1) := rfl
      calc
        g.f = g.f ≫ 𝟙 A := (Category.comp_id g.f).symm
        _ = g.f ≫ (⨆ k, truncIter iso k) := by rw [hmin]
        _ = ⨆ k, (g.f ≫ truncIter iso k) := iSup_comp_left g.f (truncIter_mono hF iso)
        _ = ⨆ k, uSeq Q k := by simp_rw [hTrunc])

/-! ### Smyth–Plotkin Bilimit and Algebra–Coalgebra Coincidence in $\mathbf{DCPO}_{\bot!}$ -/

section Bilimit

variable (F : PointedDCPO.{u} ⥤ PointedDCPO.{u})

/-- Iterated application $F^n(0)$ of an endofunctor starting from the zero object $0 = \{\bot\}$. -/
@[reducible, expose]
def iterObj : ℕ → PointedDCPO.{u}
  | 0 => PointedDCPO.zero
  | n + 1 => F.obj (iterObj n)

/-- Embedding chain $e_n : F^n(0) \to F^{n+1}(0)$. -/
@[expose]
def iterEmb : ∀ n, iterObj F n ⟶ iterObj F (n + 1)
  | 0 => PointedDCPO.zeroTo (F.obj PointedDCPO.zero)
  | n + 1 => F.map (iterEmb n)

/-- Projection chain $p_n : F^{n+1}(0) \to F^n(0)$. -/
@[expose]
def iterProj : ∀ n, iterObj F (n + 1) ⟶ iterObj F n
  | 0 => PointedDCPO.toZero (F.obj PointedDCPO.zero)
  | n + 1 => F.map (iterProj n)

lemma iterEmb_comp_iterProj : ∀ n, iterEmb F n ≫ iterProj F n = 𝟙 (iterObj F n)
  | 0 => PointedDCPO.toZero_unique _
  | n + 1 => by
    change F.map (iterEmb F n) ≫ F.map (iterProj F n) = 𝟙 (F.obj (iterObj F n))
    rw [← F.map_comp, iterEmb_comp_iterProj n, F.map_id]

lemma iterProj_comp_iterEmb_le (hF : LocallyContinuous F) :
    ∀ n, iterProj F n ≫ iterEmb F n ≤ 𝟙 (iterObj F (n + 1))
  | 0 => fun _ ↦ bot_le
  | n + 1 => by
    change F.map (iterProj F n) ≫ F.map (iterEmb F n) ≤ 𝟙 (F.obj (iterObj F (n + 1)))
    rw [← F.map_comp, ← F.map_id]
    exact hF.monotone (iterProj_comp_iterEmb_le hF n)

/-- Connecting morphism $F^m(0) \to F^n(0)$ along the embedding-projection chain, defined by
structural recursion on $(m, n)$ so functorial shifting is definitional. -/
@[expose]
def iterTrans : ∀ m n : ℕ, iterObj F m ⟶ iterObj F n
  | 0, n => PointedDCPO.zeroTo (iterObj F n)
  | m + 1, 0 => PointedDCPO.toZero (iterObj F (m + 1))
  | m + 1, n + 1 => F.map (iterTrans m n)

lemma iterTrans_self : ∀ n, iterTrans F n n = 𝟙 (iterObj F n)
  | 0 => PointedDCPO.toZero_unique _
  | n + 1 => by
    change F.map (iterTrans F n n) = 𝟙 (F.obj (iterObj F n))
    rw [iterTrans_self n, F.map_id]

lemma iterTrans_comp_proj : ∀ m k, iterTrans F m (k + 1) ≫ iterProj F k = iterTrans F m k
  | 0, _ => PointedDCPO.zeroTo_unique _
  | _ + 1, 0 => PointedDCPO.toZero_unique _
  | m + 1, k + 1 => by
    change F.map (iterTrans F m (k + 1)) ≫ F.map (iterProj F k) = F.map (iterTrans F m k)
    rw [← F.map_comp, iterTrans_comp_proj m k]

lemma iterEmb_comp_iterTrans : ∀ m k, iterEmb F m ≫ iterTrans F (m + 1) k = iterTrans F m k
  | 0, _ => PointedDCPO.zeroTo_unique _
  | _ + 1, 0 => PointedDCPO.toZero_unique _
  | m + 1, k + 1 => by
    change F.map (iterEmb F m) ≫ F.map (iterTrans F (m + 1) k) = F.map (iterTrans F m k)
    rw [← F.map_comp, iterEmb_comp_iterTrans m k]

lemma iterProj_comp_iterTrans_of_le :
    ∀ {k n : ℕ}, k ≤ n → iterProj F n ≫ iterTrans F n k = iterTrans F (n + 1) k
  | 0, _, _ => PointedDCPO.toZero_unique _
  | _ + 1, 0, h => (Nat.not_succ_le_zero _ h).elim
  | k + 1, n + 1, h => by
    change F.map (iterProj F n) ≫ F.map (iterTrans F n k) = F.map (iterTrans F (n + 1) k)
    rw [← F.map_comp, iterProj_comp_iterTrans_of_le (Nat.le_of_succ_le_succ h)]

/-- Carrier of the Smyth–Plotkin projective bilimit $\varprojlim_n F^n(0)$ in
$\mathbf{DCPO}_{\bot!}$. -/
@[ext]
structure BilimitObj : Type u where
  /-- Component at each finite stage $n$. -/
  val : ∀ n, iterObj F n
  /-- Projection compatibility $p_n(x_{n+1}) = x_n$. -/
  compat : ∀ n, iterProj F n (val (n + 1)) = val n

instance : PartialOrder (BilimitObj F) :=
  PartialOrder.lift BilimitObj.val fun _ _ h ↦ BilimitObj.ext h

instance : OrderBot (BilimitObj F) where
  bot := ⟨fun _ ↦ ⊥, fun n ↦ PointedDCPO.hom_map_bot (iterProj F n)⟩
  bot_le _ _ := bot_le

noncomputable instance : SupSet (BilimitObj F) where
  sSup D := by
    classical
    exact if h : D.Nonempty ∧ DirectedOn (· ≤ ·) D then
      { val := fun n ↦ sSup ((fun x : BilimitObj F ↦ x.val n) '' D)
        compat := fun n ↦ by
          have hdir : DirectedOn (· ≤ ·) ((fun x : BilimitObj F ↦ x.val (n + 1)) '' D) :=
            h.2.mono_comp (fun a b hab ↦ hab (n + 1))
          rw [PointedDCPO.hom_map_sSup (iterProj F n) (h.1.image _) hdir]
          congr 1
          ext y
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, (x.compat n).symm⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x.val (n + 1), ⟨x, hx, rfl⟩, x.compat n⟩ }
    else ⊥

private lemma bilimitObj_sSup_val {D : Set (BilimitObj F)} (hD : DirectedOn (· ≤ ·) D) (n : ℕ) :
    (sSup D).val n = sSup ((fun x : BilimitObj F ↦ x.val n) '' D) := by
  classical
  change (if h : D.Nonempty ∧ DirectedOn (· ≤ ·) D then _ else (⊥ : BilimitObj F)).val n = _
  split_ifs with h
  · rfl
  · have hne : ¬ D.Nonempty := fun hn ↦ h ⟨hn, hD⟩
    have hDe : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hDe
    simp only [Set.image_empty]
    have h0 : DirectedOn (· ≤ ·) (∅ : Set (iterObj F n)) := fun _ hx ↦ hx.elim
    exact (h0.isLUB_sSup.unique (isLUB_empty_iff.mpr isBot_bot)).symm

noncomputable instance : CompletePartialOrder (BilimitObj F) where
  lubOfDirected D hD := by
    refine ⟨?_, ?_⟩
    · intro x hx n
      change x.val n ≤ (sSup D).val n
      rw [bilimitObj_sSup_val F hD n]
      exact (hD.mono_comp (fun a b h ↦ h n)).le_sSup ⟨x, hx, rfl⟩
    · intro y hy n
      change (sSup D).val n ≤ y.val n
      rw [bilimitObj_sSup_val F hD n]
      apply (hD.mono_comp (fun a b h ↦ h n)).sSup_le
      rintro _ ⟨x, hx, rfl⟩
      exact hy hx n

/-- The Smyth–Plotkin bilimit object $\varprojlim_n F^n(0)$ in `PointedDCPO`. -/
noncomputable abbrev bilimit : PointedDCPO.{u} :=
  PointedDCPO.of (BilimitObj F)

/-- Projection $\rho_n : \varprojlim F^k(0) \to F^n(0)$. -/
@[expose]
noncomputable def bilimitProj (n : ℕ) : bilimit F ⟶ iterObj F n where
  toFun x := x.val n
  map_bot' := rfl
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    rw [bilimitObj_sSup_val F hD n]
    exact (hD.mono_comp (fun a b h ↦ h n)).isLUB_sSup

/-- Embedding $\varepsilon_n : F^n(0) \to \varprojlim F^k(0)$. -/
@[expose]
noncomputable def bilimitEmb (n : ℕ) : iterObj F n ⟶ bilimit F where
  toFun a :=
    { val := fun k ↦ iterTrans F n k a
      compat := fun k ↦ DFunLike.congr_fun (iterTrans_comp_proj F n k) a }
  map_bot' := by
    ext k
    exact PointedDCPO.hom_map_bot (iterTrans F n k)
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D hne hD
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ k
      exact PointedDCPO.hom_monotone (iterTrans F n k) (hD.le_sSup ha)
    · intro y hy k
      change iterTrans F n k (sSup D) ≤ y.val k
      rw [PointedDCPO.hom_map_sSup (iterTrans F n k) hne hD]
      apply (hD.mono_comp (PointedDCPO.hom_monotone (iterTrans F n k))).sSup_le
      rintro _ ⟨a, ha, rfl⟩
      exact hy ⟨a, ha, rfl⟩ k

lemma bilimitEmb_comp_bilimitProj (n : ℕ) :
    bilimitEmb F n ≫ bilimitProj F n = 𝟙 (iterObj F n) := by
  ext a
  exact DFunLike.congr_fun (iterTrans_self F n) a

lemma bilimitProj_succ_comp_proj (n : ℕ) :
    bilimitProj F (n + 1) ≫ iterProj F n = bilimitProj F n := by
  ext x
  exact x.compat n

lemma iterEmb_comp_bilimitEmb (n : ℕ) :
    iterEmb F n ≫ bilimitEmb F (n + 1) = bilimitEmb F n := by
  ext a k
  exact DFunLike.congr_fun (iterEmb_comp_iterTrans F n k) a

lemma bilimitProj_comp_iterTrans (x : BilimitObj F) (k : ℕ) :
    ∀ n, k ≤ n → iterTrans F n k (x.val n) = x.val k := by
  intro n
  induction n with
  | zero =>
    intro hle
    have hk : k = 0 := Nat.eq_zero_of_le_zero hle
    subst hk
    exact DFunLike.congr_fun (iterTrans_self F 0) (x.val 0)
  | succ n ih =>
    intro hle
    by_cases hkn : k ≤ n
    · have h1 := DFunLike.congr_fun (iterProj_comp_iterTrans_of_le F hkn) (x.val (n + 1))
      rw [PointedDCPO.comp_apply, x.compat n] at h1
      rw [← h1]
      exact ih hkn
    · have heq : k = n + 1 := Nat.le_antisymm hle (Nat.lt_of_not_ge hkn)
      subst heq
      exact DFunLike.congr_fun (iterTrans_self F (n + 1)) (x.val (n + 1))

lemma bilimitProj_comp_bilimitEmb_mono (hF : LocallyContinuous F) :
    Monotone (fun n ↦ bilimitProj F n ≫ bilimitEmb F n) := by
  apply monotone_nat_of_le_succ
  intro n x
  calc
    (bilimitProj F n ≫ bilimitEmb F n) x
      = (bilimitProj F (n + 1) ≫ iterProj F n ≫ iterEmb F n ≫ bilimitEmb F (n + 1)) x := by
        rw [iterEmb_comp_bilimitEmb, ← Category.assoc, bilimitProj_succ_comp_proj]
    _ ≤ (bilimitProj F (n + 1) ≫ 𝟙 _ ≫ bilimitEmb F (n + 1)) x :=
        PointedDCPO.hom_monotone (bilimitEmb F (n + 1))
          (iterProj_comp_iterEmb_le F hF n (x.val (n + 1)))
    _ = (bilimitProj F (n + 1) ≫ bilimitEmb F (n + 1)) x := by simp

lemma bilimitProj_comp_bilimitEmb_le (hF : LocallyContinuous F) (n : ℕ) :
    bilimitProj F n ≫ bilimitEmb F n ≤ 𝟙 (bilimit F) := by
  intro x k
  by_cases hkn : k ≤ n
  · exact (bilimitProj_comp_iterTrans F x k n hkn).le
  · have hnk : n ≤ k := Nat.le_of_not_ge hkn
    have hmono := bilimitProj_comp_bilimitEmb_mono F hF hnk x k
    have hkk : ((bilimitProj F k ≫ bilimitEmb F k) x).val k = x.val k :=
      bilimitProj_comp_iterTrans F x k k le_rfl
    exact hmono.trans hkk.le

lemma iSup_bilimitProj_comp_bilimitEmb (hF : LocallyContinuous F) :
    ⨆ n, (bilimitProj F n ≫ bilimitEmb F n) = 𝟙 (bilimit F) := by
  have hdir := (bilimitProj_comp_bilimitEmb_mono F hF).directed_le
  apply le_antisymm
  · exact hdir.iSup_le (bilimitProj_comp_bilimitEmb_le F hF)
  · intro x k
    have hle := hdir.le_iSup k x k
    have hkk : ((bilimitProj F k ≫ bilimitEmb F k) x).val k = x.val k :=
      bilimitProj_comp_iterTrans F x k k le_rfl
    exact hkk.symm.le.trans hle

private lemma bilimitHomSeq_mono (hF : LocallyContinuous F) :
    Monotone (fun n ↦ F.map (bilimitProj F n) ≫ bilimitEmb F (n + 1)) := by
  apply monotone_nat_of_le_succ
  intro n x
  have h1 : F.map (bilimitProj F n) ≫ bilimitEmb F (n + 1) =
      F.map (bilimitProj F (n + 1)) ≫ iterProj F (n + 1) ≫ iterEmb F (n + 1) ≫
        bilimitEmb F (n + 2) := by
    rw [iterEmb_comp_bilimitEmb, ← Category.assoc]
    change F.map (bilimitProj F n) ≫ bilimitEmb F (n + 1) =
      (F.map (bilimitProj F (n + 1)) ≫ F.map (iterProj F n)) ≫ bilimitEmb F (n + 1)
    rw [← F.map_comp, bilimitProj_succ_comp_proj]
  rw [h1]
  exact PointedDCPO.hom_monotone (bilimitEmb F (n + 2))
    (iterProj_comp_iterEmb_le F hF (n + 1) (F.map (bilimitProj F (n + 1)) x))

private lemma bilimitInvSeq_mono (hF : LocallyContinuous F) :
    Monotone (fun n ↦ bilimitProj F (n + 1) ≫ F.map (bilimitEmb F n)) := by
  apply monotone_nat_of_le_succ
  intro n x
  have h1 : bilimitProj F (n + 1) ≫ F.map (bilimitEmb F n) =
      bilimitProj F (n + 2) ≫ F.map (iterProj F n ≫ iterEmb F n) ≫
        F.map (bilimitEmb F (n + 1)) := by
    rw [F.map_comp, Category.assoc, ← F.map_comp, iterEmb_comp_bilimitEmb, ← Category.assoc]
    change bilimitProj F (n + 1) ≫ F.map (bilimitEmb F n) =
      (bilimitProj F (n + 2) ≫ iterProj F (n + 1)) ≫ F.map (bilimitEmb F n)
    rw [bilimitProj_succ_comp_proj]
  rw [h1]
  have hle : F.map (iterProj F n ≫ iterEmb F n) (x.val (n + 2)) ≤ x.val (n + 2) := by
    have := hF.monotone (iterProj_comp_iterEmb_le F hF n) (x.val (n + 2))
    rw [F.map_id] at this
    exact this
  exact PointedDCPO.hom_monotone (F.map (bilimitEmb F (n + 1))) hle

/-- Canonical isomorphism $F(\varprojlim F^n(0)) \cong \varprojlim F^n(0)$ in
$\mathbf{DCPO}_{\bot!}$. -/
@[expose]
noncomputable def bilimitIso (hF : LocallyContinuous F) : F.obj (bilimit F) ≅ bilimit F where
  hom := ⨆ n, (F.map (bilimitProj F n) ≫ bilimitEmb F (n + 1))
  inv := ⨆ n, (bilimitProj F (n + 1) ≫ F.map (bilimitEmb F n))
  hom_inv_id := by
    rw [PointedDCPO.iSup_comp_iSup (bilimitHomSeq_mono F hF) (bilimitInvSeq_mono F hF)]
    have hsimp : (fun n ↦ (F.map (bilimitProj F n) ≫ bilimitEmb F (n + 1)) ≫
        (bilimitProj F (n + 1) ≫ F.map (bilimitEmb F n))) =
        fun n ↦ F.map (bilimitProj F n ≫ bilimitEmb F n) := by
      funext n
      rw [Category.assoc, ← Category.assoc (bilimitEmb F (n + 1)),
        bilimitEmb_comp_bilimitProj, Category.id_comp, ← F.map_comp]
    rw [hsimp, ← hF.map_iSup (bilimitProj_comp_bilimitEmb_mono F hF),
      iSup_bilimitProj_comp_bilimitEmb F hF, F.map_id]
  inv_hom_id := by
    rw [PointedDCPO.iSup_comp_iSup (bilimitInvSeq_mono F hF) (bilimitHomSeq_mono F hF)]
    have hsimp : (fun n ↦ (bilimitProj F (n + 1) ≫ F.map (bilimitEmb F n)) ≫
        (F.map (bilimitProj F n) ≫ bilimitEmb F (n + 1))) =
        fun n ↦ bilimitProj F (n + 1) ≫ bilimitEmb F (n + 1) := by
      funext n
      rw [Category.assoc, ← Category.assoc (F.map (bilimitEmb F n)), ← F.map_comp,
        bilimitEmb_comp_bilimitProj, F.map_id, Category.id_comp]
    rw [hsimp, iSup_shift (bilimitProj_comp_bilimitEmb_mono F hF),
      iSup_bilimitProj_comp_bilimitEmb F hF]

lemma bilimitIso_inv_comp_map_proj (hF : LocallyContinuous F) (n : ℕ) :
    (bilimitIso F hF).inv ≫ F.map (bilimitProj F n) = bilimitProj F (n + 1) := by
  change (⨆ k, (bilimitProj F (k + 1) ≫ F.map (bilimitEmb F k))) ≫ F.map (bilimitProj F n) = _
  rw [iSup_comp_right (bilimitInvSeq_mono F hF) (F.map (bilimitProj F n))]
  have hmono : Monotone (fun k ↦
      (bilimitProj F (k + 1) ≫ F.map (bilimitEmb F k)) ≫ F.map (bilimitProj F n)) :=
    fun _ _ hle x ↦ PointedDCPO.hom_monotone (F.map (bilimitProj F n))
      (bilimitInvSeq_mono F hF hle x)
  apply le_antisymm
  · apply hmono.directed_le.iSup_le
    intro k x
    have hstep : (bilimitProj F (k + 1) ≫ F.map (bilimitEmb F k)) ≫ F.map (bilimitProj F n) =
        bilimitProj F (k + 1) ≫ iterTrans F (k + 1) (n + 1) := by
      rw [Category.assoc, ← F.map_comp]
      have hEP : bilimitEmb F k ≫ bilimitProj F n = iterTrans F k n := by ext a; rfl
      rw [hEP]
      rfl
    rw [hstep]
    exact bilimitProj_comp_bilimitEmb_le F hF (k + 1) x (n + 1)
  · have hle := hmono.directed_le.le_iSup n
    have hstep : (bilimitProj F (n + 1) ≫ F.map (bilimitEmb F n)) ≫ F.map (bilimitProj F n) =
        bilimitProj F (n + 1) := by
      rw [Category.assoc, ← F.map_comp, bilimitEmb_comp_bilimitProj, F.map_id, Category.comp_id]
    rwa [hstep] at hle

lemma map_emb_comp_bilimitIso_hom (hF : LocallyContinuous F) (n : ℕ) :
    F.map (bilimitEmb F n) ≫ (bilimitIso F hF).hom = bilimitEmb F (n + 1) := by
  change F.map (bilimitEmb F n) ≫ (⨆ k, (F.map (bilimitProj F k) ≫ bilimitEmb F (k + 1))) = _
  rw [iSup_comp_left (F.map (bilimitEmb F n)) (bilimitHomSeq_mono F hF)]
  have hmono : Monotone (fun k ↦
      F.map (bilimitEmb F n) ≫ (F.map (bilimitProj F k) ≫ bilimitEmb F (k + 1))) :=
    fun _ _ hle a ↦ bilimitHomSeq_mono F hF hle (F.map (bilimitEmb F n) a)
  apply le_antisymm
  · apply hmono.directed_le.iSup_le
    intro k a
    have hstep : F.map (bilimitEmb F n) ≫ (F.map (bilimitProj F k) ≫ bilimitEmb F (k + 1)) =
        bilimitEmb F (n + 1) ≫ bilimitProj F (k + 1) ≫ bilimitEmb F (k + 1) := by
      change (F.map (bilimitEmb F n) ≫ F.map (bilimitProj F k)) ≫ bilimitEmb F (k + 1) =
        (bilimitEmb F (n + 1) ≫ bilimitProj F (k + 1)) ≫ bilimitEmb F (k + 1)
      rw [← F.map_comp]
      have hEP : bilimitEmb F n ≫ bilimitProj F k = iterTrans F n k := by ext b; rfl
      have hEP2 : bilimitEmb F (n + 1) ≫ bilimitProj F (k + 1) = iterTrans F (n + 1) (k + 1) := by
        ext b; rfl
      rw [hEP, hEP2]
      rfl
    rw [hstep]
    exact bilimitProj_comp_bilimitEmb_le F hF (k + 1) (bilimitEmb F (n + 1) a)
  · have hle := hmono.directed_le.le_iSup n
    have hstep : F.map (bilimitEmb F n) ≫ (F.map (bilimitProj F n) ≫ bilimitEmb F (n + 1)) =
        bilimitEmb F (n + 1) := by
      change (F.map (bilimitEmb F n) ≫ F.map (bilimitProj F n)) ≫ bilimitEmb F (n + 1) =
        bilimitEmb F (n + 1)
      rw [← F.map_comp, bilimitEmb_comp_bilimitProj, F.map_id, Category.id_comp]
    rwa [hstep] at hle

/-- Coincidence of initial algebras and terminal coalgebras for every locally Scott-continuous
endofunctor on $\mathbf{DCPO}_{\bot!}$ (`main.tex:1150-1157`): $\mu F = \nu F$ with $c^{-1} = d$.
-/
theorem exists_coinciding_initial_algebra_terminal_coalgebra (hF : LocallyContinuous F) :
    ∃ (A : PointedDCPO.{u}) (iso : F.obj A ≅ A),
      Nonempty (Limits.IsInitial (⟨A, iso.hom⟩ : Endofunctor.Algebra F)) ∧
      Nonempty (Limits.IsTerminal (⟨A, iso.inv⟩ : Endofunctor.Coalgebra F)) := by
  have htrunc : ∀ n, truncIter (bilimitIso F hF) n = bilimitProj F n ≫ bilimitEmb F n := by
    intro n
    induction n with
    | zero =>
      ext x k
      have hx0 : x.val 0 = ⊥ := by cases x.val 0; rfl
      change ⊥ = iterTrans F 0 k (x.val 0)
      rw [hx0, PointedDCPO.hom_map_bot]
    | succ n ih =>
      calc
        truncIter (bilimitIso F hF) (n + 1)
          = (bilimitIso F hF).inv ≫ F.map (bilimitProj F n ≫ bilimitEmb F n) ≫
              (bilimitIso F hF).hom := by rw [truncIter, ih]
        _ = ((bilimitIso F hF).inv ≫ F.map (bilimitProj F n)) ≫
              (F.map (bilimitEmb F n) ≫ (bilimitIso F hF).hom) := by
            rw [F.map_comp, Category.assoc, Category.assoc]
        _ = bilimitProj F (n + 1) ≫ bilimitEmb F (n + 1) := by
            rw [bilimitIso_inv_comp_map_proj F hF n, map_emb_comp_bilimitIso_hom F hF n]
  have hmin : ⨆ n, truncIter (bilimitIso F hF) n = 𝟙 (bilimit F) := by
    simp_rw [htrunc]
    exact iSup_bilimitProj_comp_bilimitEmb F hF
  exact ⟨bilimit F, bilimitIso F hF,
    ⟨isInitial_of_minimalInvariant hF (bilimitIso F hF) hmin⟩,
    ⟨isTerminal_of_minimalInvariant hF (bilimitIso F hF) hmin⟩⟩

end Bilimit

end Papers.arxiv_2211_01841

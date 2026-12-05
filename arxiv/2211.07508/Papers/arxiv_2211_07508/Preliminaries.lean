module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Brandenburg, "A simple proof of the
   fundamental theorem of Galois theory", arXiv:2211.07508, https://arxiv.org/abs/2211.07508.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Preliminaries for Galois Theory (`arXiv:2211.07508`, Section 2)

Formalizes the universal property of simple algebraic extensions (`\label{univ}`), the degree bound
on `K`-homomorphisms (`\label{atmost}`), and bijectivity of algebraic `K`-endomorphisms
(`\label{auto}`) from Section 2 (*Preliminaries*) of Martin Brandenburg, *A simple proof of the
fundamental theorem of Galois theory* (`arXiv:2211.07508`). Homomorphism extensions
(`\label{extend}`) and the accompanying remark are formalized in
`Papers.«arxiv-2211.07508».Extension`.

## Main declarations

- `Papers.«arxiv-2211.07508».simpleAlgHomEquivRootSet`,
  `Papers.«arxiv-2211.07508».natCard_algHom_adjoinSimple_le_natDegree`,
  `Papers.«arxiv-2211.07508».natCard_algHom_adjoinSimple_le_finrank`: universal property and
  cardinality bound for `K`-homomorphisms out of a simple algebraic extension `K⟮a⟯`.
- `Papers.«arxiv-2211.07508».finite_algHom_of_finiteDimensional`,
  `Papers.«arxiv-2211.07508».natCard_algHom_le_finrank`: finiteness and degree bound
  `#(L →ₐ[K] M) ≤ [L : K]` for finite extensions `L / K` via strong induction on `[L : K]`.
- `Papers.«arxiv-2211.07508».algHom_bijective_of_isAlgebraic`,
  `Papers.«arxiv-2211.07508».algEquivEquivAlgHom`: every `K`-endomorphism of an algebraic
  extension `L / K` is a `K`-automorphism.

## Source correspondence

- `proof-galois-theorem.tex` (`arXiv:2211.07508v2`):
  - `\label{univ}`: `simpleAlgHomEquivRootSet`, `natCard_algHom_adjoinSimple_le_natDegree`,
    `natCard_algHom_adjoinSimple_le_finrank`.
  - `\label{atmost}`: `finite_algHom_of_finiteDimensional`, `natCard_algHom_le_finrank`.
  - `\label{auto}`: `algHom_bijective_of_isAlgebraic`, `algEquivEquivAlgHom`.
-/

public section

namespace Papers.arxiv_2211_07508

open Polynomial Module
open scoped IntermediateField

section Univ

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]

/-- For field extensions `L / K` and `M / K` and an algebraic element `a : L` with minimal
polynomial `f = minpoly K a`, evaluation at the generator defines a bijection
`(K⟮a⟯ →ₐ[K] M) ≃ { m : M // aeval m f = 0 }`, constructed via `K⟮a⟯ ≃ K[T]/⟨f⟩`. -/
noncomputable def simpleAlgHomEquivRootSet {a : L} (ha : IsAlgebraic K a) :
    (K⟮a⟯ →ₐ[K] M) ≃ { m : M // aeval m (minpoly K a) = 0 } :=
  let iso : K⟮a⟯ ≃ₐ[K] AdjoinRoot (minpoly K a) :=
    (IntermediateField.adjoinRootEquivAdjoin K ha.isIntegral).symm
  { toFun := fun σ ↦ ⟨σ (IntermediateField.AdjoinSimple.gen K a), by
      have h0 : aeval (IntermediateField.AdjoinSimple.gen K a) (minpoly K a) = 0 := by
        simpa [IntermediateField.minpoly_gen] using
          minpoly.aeval K (IntermediateField.AdjoinSimple.gen K a)
      rw [Polynomial.aeval_algHom_apply σ (IntermediateField.AdjoinSimple.gen K a)
        (minpoly K a), h0, map_zero]⟩
    invFun := fun m ↦
      (AdjoinRoot.liftAlgHom (minpoly K a) (Algebra.ofId K M) m.1 (by
        simpa [Polynomial.aeval_def] using m.2)).comp iso.toAlgHom
    left_inv := fun σ ↦ by
      apply AlgHom.ext
      intro x
      obtain ⟨y, rfl⟩ := iso.symm.surjective x
      dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [AlgEquiv.apply_symm_apply]
      induction y using AdjoinRoot.induction_on with
      | ih p =>
        have hiso_symm_root : iso.symm (AdjoinRoot.root (minpoly K a)) =
            IntermediateField.AdjoinSimple.gen K a :=
          IntermediateField.adjoinRootEquivAdjoin_apply_root K ha.isIntegral
        have hmk : AdjoinRoot.mk (minpoly K a) p =
            aeval (AdjoinRoot.root (minpoly K a)) p := (AdjoinRoot.aeval_eq p).symm
        let lift : AdjoinRoot (minpoly K a) →ₐ[K] M :=
          AdjoinRoot.liftAlgHom (minpoly K a) (Algebra.ofId K M)
            (σ (IntermediateField.AdjoinSimple.gen K a)) (by
              have h0 : aeval (IntermediateField.AdjoinSimple.gen K a) (minpoly K a) = 0 := by
                simpa [IntermediateField.minpoly_gen] using
                  minpoly.aeval K (IntermediateField.AdjoinSimple.gen K a)
              have h : aeval (σ (IntermediateField.AdjoinSimple.gen K a)) (minpoly K a) = 0 := by
                rw [Polynomial.aeval_algHom_apply, h0, map_zero]
              simpa [Polynomial.aeval_def] using h)
        change lift (AdjoinRoot.mk (minpoly K a) p) =
          σ (iso.symm (AdjoinRoot.mk (minpoly K a) p))
        have hlift_root : lift (AdjoinRoot.root (minpoly K a)) =
            σ (IntermediateField.AdjoinSimple.gen K a) :=
          AdjoinRoot.liftAlgHom_root (minpoly K a) (Algebra.ofId K M) _ _
        have hiso_aeval : iso.symm (aeval (AdjoinRoot.root (minpoly K a)) p) =
            aeval (iso.symm (AdjoinRoot.root (minpoly K a))) p :=
          (Polynomial.aeval_algHom_apply iso.symm.toAlgHom _ p).symm
        rw [hmk, ← Polynomial.aeval_algHom_apply lift, hiso_aeval,
          ← Polynomial.aeval_algHom_apply σ, hlift_root, hiso_symm_root]
    right_inv := fun m ↦ by
      apply Subtype.ext
      dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      have hiso_gen : iso (IntermediateField.AdjoinSimple.gen K a) =
          AdjoinRoot.root (minpoly K a) :=
        IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen K ha.isIntegral
      rw [hiso_gen]
      exact AdjoinRoot.liftAlgHom_root (minpoly K a) (Algebra.ofId K M) m.1 _ }

@[simp]
theorem simpleAlgHomEquivRootSet_apply {a : L} (ha : IsAlgebraic K a) (σ : K⟮a⟯ →ₐ[K] M) :
    ((simpleAlgHomEquivRootSet (M := M) ha σ : { m : M // aeval m (minpoly K a) = 0 }) : M) =
      σ (IntermediateField.AdjoinSimple.gen K a) := by
  rfl

@[simp]
theorem simpleAlgHomEquivRootSet_symm_apply_gen {a : L} (ha : IsAlgebraic K a)
    (m : { m : M // aeval m (minpoly K a) = 0 }) :
    (simpleAlgHomEquivRootSet (M := M) ha).symm m (IntermediateField.AdjoinSimple.gen K a) =
      m.1 := by
  change ((simpleAlgHomEquivRootSet (M := M) ha)
      ((simpleAlgHomEquivRootSet (M := M) ha).symm m)).1 = m.1
  rw [Equiv.apply_symm_apply]

/-- A `K`-algebra homomorphism `K⟮a⟯ →ₐ[K] M` is uniquely determined by its value on the generator
`AdjoinSimple.gen K a`. -/
theorem algHom_adjoinSimple_injective_eval_gen {a : L} (ha : IsAlgebraic K a) :
    Function.Injective fun σ : K⟮a⟯ →ₐ[K] M ↦ σ (IntermediateField.AdjoinSimple.gen K a) := by
  intro σ₁ σ₂ h
  apply (simpleAlgHomEquivRootSet (M := M) ha).injective
  exact Subtype.ext h

/-- The set of `K`-homomorphisms `K⟮a⟯ →ₐ[K] M` is finite for any algebraic `a : L`. -/
theorem finite_algHom_adjoinSimple {a : L} (ha : IsAlgebraic K a) : Finite (K⟮a⟯ →ₐ[K] M) := by
  classical
  let f := minpoly K a
  have hf : f ≠ 0 := minpoly.ne_zero ha.isIntegral
  have hf_map : f.map (algebraMap K M) ≠ 0 := Polynomial.map_ne_zero hf
  let emb : { m : M // aeval m f = 0 } → (f.map (algebraMap K M)).roots.toFinset :=
    fun m ↦ ⟨m.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_map).mpr (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact m.2))⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext congr(($h : M))
  have _ : Finite { m : M // aeval m f = 0 } := Finite.of_injective emb hemb
  exact Finite.of_equiv _ (simpleAlgHomEquivRootSet (M := M) ha).symm

/-- For an algebraic element `a : L`, the number of `K`-homomorphisms `K⟮a⟯ →ₐ[K] M` is at most
`(minpoly K a).natDegree`. -/
theorem natCard_algHom_adjoinSimple_le_natDegree {a : L} (ha : IsAlgebraic K a) :
    Nat.card (K⟮a⟯ →ₐ[K] M) ≤ (minpoly K a).natDegree := by
  classical
  have _ : Finite (K⟮a⟯ →ₐ[K] M) := finite_algHom_adjoinSimple ha
  let f := minpoly K a
  have hf : f ≠ 0 := minpoly.ne_zero ha.isIntegral
  have hf_map : f.map (algebraMap K M) ≠ 0 := Polynomial.map_ne_zero hf
  let emb : { m : M // aeval m f = 0 } → (f.map (algebraMap K M)).roots.toFinset :=
    fun m ↦ ⟨m.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_map).mpr (by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact m.2))⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext congr(($h : M))
  have _ : Finite { m : M // aeval m f = 0 } := Finite.of_injective emb hemb
  calc
    Nat.card (K⟮a⟯ →ₐ[K] M)
        = Nat.card { m : M // aeval m f = 0 } :=
      Nat.card_congr (simpleAlgHomEquivRootSet (M := M) ha)
    _ ≤ Nat.card ((f.map (algebraMap K M)).roots.toFinset) :=
      Nat.card_le_card_of_injective emb hemb
    _ = (f.map (algebraMap K M)).roots.toFinset.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ (f.map (algebraMap K M)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f.map (algebraMap K M)).natDegree := Polynomial.card_roots' _
    _ = f.natDegree := Polynomial.natDegree_map _

/-- For an algebraic element `a : L`, the number of `K`-homomorphisms `K⟮a⟯ →ₐ[K] M` is at most
the degree `[K⟮a⟯ : K]`. -/
theorem natCard_algHom_adjoinSimple_le_finrank {a : L} (ha : IsAlgebraic K a) :
    Nat.card (K⟮a⟯ →ₐ[K] M) ≤ Module.finrank K K⟮a⟯ := by
  rw [IntermediateField.adjoin.finrank ha.isIntegral]
  exact natCard_algHom_adjoinSimple_le_natDegree ha

end Univ

section AtMost

private lemma natCard_algHom_le_finrank_intermediateField_ind
    {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] :
    ∀ n : ℕ, ∀ E : IntermediateField K L, [FiniteDimensional E L] →
      Module.finrank E L = n →
      ∀ (σ : E →ₐ[K] M),
      Finite (@AlgHom E L M _ _ _ _ σ.toRingHom.toAlgebra) ∧
      Nat.card (@AlgHom E L M _ _ _ _ σ.toRingHom.toAlgebra) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ hn σ
    let _ : Algebra E M := σ.toRingHom.toAlgebra
    have hpos : 0 < n := hn ▸ Module.finrank_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with rfl | hn1
    · have htop : (⊥ : IntermediateField E L) = ⊤ :=
        IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr hn
      have hbij : Function.Bijective (algebraMap E L) := by
        refine ⟨(algebraMap E L).injective, fun x ↦ ?_⟩
        exact IntermediateField.mem_bot.mp (htop ▸ IntermediateField.mem_top)
      let e : (L →ₐ[E] M) ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ (Algebra.ofId E M).comp
            ((AlgEquiv.ofBijective (Algebra.ofId E L) hbij).symm.toAlgHom)
          left_inv := fun τ ↦ by
            apply AlgHom.ext
            intro x
            obtain ⟨c, rfl⟩ := hbij.2 x
            change (Algebra.ofId E M) ((AlgEquiv.ofBijective (Algebra.ofId E L) hbij).symm
              (AlgEquiv.ofBijective (Algebra.ofId E L) hbij c)) = τ (algebraMap E L c)
            rw [AlgEquiv.symm_apply_apply]
            exact (τ.commutes c).symm
          right_inv := fun _ ↦ rfl }
      have hfin : Finite (L →ₐ[E] M) := Finite.of_equiv Unit e.symm
      have hcard : Nat.card (L →ₐ[E] M) ≤ 1 := by
        rw [Nat.card_congr e]
        simp
      exact ⟨hfin, hcard⟩
    · have hnot_bot : (⊥ : IntermediateField E L) ≠ ⊤ := by
        intro heq
        have h1 : Module.finrank E L = 1 :=
          IntermediateField.bot_eq_top_iff_finrank_eq_one.mp heq
        omega
      obtain ⟨a, -, ha_not_bot⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hnot_bot)
      have ha_int : IsIntegral E a := Algebra.IsIntegral.isIntegral a
      have ha_alg : IsAlgebraic E a := ha_int.isAlgebraic
      have hEa_gt : 1 < Module.finrank E E⟮a⟯ := by
        have hpos_Ea : 0 < Module.finrank E E⟮a⟯ := Module.finrank_pos
        have hne1 : Module.finrank E E⟮a⟯ ≠ 1 := by
          intro h1
          have hbot := IntermediateField.finrank_eq_one_iff.mp h1
          have ha_mem : a ∈ E⟮a⟯ := IntermediateField.mem_adjoin_simple_self E a
          rw [hbot] at ha_mem
          exact ha_not_bot ha_mem
        omega
      let d := Module.finrank E E⟮a⟯
      let E' : IntermediateField K L := E⟮a⟯.restrictScalars K
      have _ : FiniteDimensional E' L := by
        change FiniteDimensional E⟮a⟯ L
        exact Module.Finite.of_restrictScalars_finite E E⟮a⟯ L
      let m := Module.finrank E' L
      have hmul : d * m = n := by
        rw [← hn]
        exact Module.finrank_mul_finrank E E⟮a⟯ L
      have hm_lt : m < n := by
        have hm_pos : 0 < m := Module.finrank_pos
        nlinarith
      let eqv : (L →ₐ[E] M) ≃ Σ f : E⟮a⟯ →ₐ[E] M,
          @AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra := algHomEquivSigma
      have _ : Finite (E⟮a⟯ →ₐ[E] M) := finite_algHom_adjoinSimple ha_alg
      have hfib : ∀ f : E⟮a⟯ →ₐ[E] M,
          Finite (@AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra) ∧
          Nat.card (@AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra) ≤ m := by
        intro f
        let f' : E' →ₐ[K] M :=
          { toRingHom := f.toRingHom
            commutes' := fun c ↦ by
              change f (algebraMap E E⟮a⟯ (algebraMap K E c)) = algebraMap K M c
              rw [f.commutes]
              exact σ.commutes c }
        exact ih m hm_lt E' rfl f'
      have _ : Finite
          (Σ f : E⟮a⟯ →ₐ[E] M, @AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra) := by
        have _ := fun f ↦ (hfib f).1
        infer_instance
      have hfin : Finite (L →ₐ[E] M) := Finite.of_equiv _ eqv.symm
      have hcard_Ea : Nat.card (E⟮a⟯ →ₐ[E] M) ≤ d :=
        natCard_algHom_adjoinSimple_le_finrank ha_alg
      have hcard : Nat.card (L →ₐ[E] M) ≤ n := by
        have _ := fun f ↦ (hfib f).1
        rw [Nat.card_congr eqv, Nat.card_sigma]
        classical
        have hsum_le : ∑ f : E⟮a⟯ →ₐ[E] M,
            Nat.card (@AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra) ≤
            ∑ _f : E⟮a⟯ →ₐ[E] M, m :=
          Finset.sum_le_sum fun f _ ↦ (hfib f).2
        have hconst : (∑ _f : E⟮a⟯ →ₐ[E] M, m) =
            Nat.card (E⟮a⟯ →ₐ[E] M) * m := by
          rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
        calc
          ∑ f : E⟮a⟯ →ₐ[E] M,
              Nat.card (@AlgHom E⟮a⟯ L M _ _ _ _ f.toRingHom.toAlgebra)
              ≤ Nat.card (E⟮a⟯ →ₐ[E] M) * m := hsum_le.trans_eq hconst
          _ ≤ d * m := Nat.mul_le_mul_right m hcard_Ea
          _ = n := hmul
      exact ⟨hfin, hcard⟩

/-- For a finite field extension `L / K` and any field extension `M / K`, the set of
`K`-homomorphisms `L →ₐ[K] M` is finite. -/
theorem finite_algHom_of_finiteDimensional (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [FiniteDimensional K L] : Finite (L →ₐ[K] M) := by
  let e_bot := (IntermediateField.botEquiv K L).symm
  have _ : FiniteDimensional (⊥ : IntermediateField K L) L :=
    Module.Finite.of_restrictScalars_finite K (⊥ : IntermediateField K L) L
  let σ₀ : (⊥ : IntermediateField K L) →ₐ[K] M :=
    (Algebra.ofId K M).comp (IntermediateField.botEquiv K L).toAlgHom
  have hbot := natCard_algHom_le_finrank_intermediateField_ind
    (K := K) (L := L) (M := M) (Module.finrank (⊥ : IntermediateField K L) L) ⊥ rfl σ₀
  let _ : Algebra (⊥ : IntermediateField K L) M := σ₀.toRingHom.toAlgebra
  have _ : Finite (L →ₐ[(⊥ : IntermediateField K L)] M) := hbot.1
  let eqv : (L →ₐ[K] M) ≃ (L →ₐ[(⊥ : IntermediateField K L)] M) :=
    { toFun := fun φ ↦
        { toRingHom := φ.toRingHom
          commutes' := fun x ↦ by
            obtain ⟨c, rfl⟩ := e_bot.surjective x
            have hL : (algebraMap (⊥ : IntermediateField K L) L) (e_bot c) = algebraMap K L c :=
              rfl
            have hM : (algebraMap (⊥ : IntermediateField K L) M) (e_bot c) = algebraMap K M c := by
              change σ₀ (e_bot c) = algebraMap K M c
              simp [σ₀, e_bot]
            change φ ((algebraMap (⊥ : IntermediateField K L) L) (e_bot c)) = _
            rw [hL, hM, φ.commutes] }
      invFun := fun φ ↦
        { toRingHom := φ.toRingHom
          commutes' := fun c ↦ by
            have hL : (algebraMap (⊥ : IntermediateField K L) L) (e_bot c) = algebraMap K L c :=
              rfl
            have hM : (algebraMap (⊥ : IntermediateField K L) M) (e_bot c) = algebraMap K M c := by
              change σ₀ (e_bot c) = algebraMap K M c
              simp [σ₀, e_bot]
            change φ (algebraMap K L c) = algebraMap K M c
            rw [← hL, ← hM]
            exact φ.commutes (e_bot c) }
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
  exact Finite.of_equiv _ eqv.symm

/-- For a finite field extension `L / K` and any field extension `M / K`, the number of
`K`-homomorphisms `L →ₐ[K] M` is at most the degree `[L : K]`. -/
theorem natCard_algHom_le_finrank (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [FiniteDimensional K L] :
    Nat.card (L →ₐ[K] M) ≤ Module.finrank K L := by
  let e_bot := (IntermediateField.botEquiv K L).symm
  have _ : FiniteDimensional (⊥ : IntermediateField K L) L :=
    Module.Finite.of_restrictScalars_finite K (⊥ : IntermediateField K L) L
  let σ₀ : (⊥ : IntermediateField K L) →ₐ[K] M :=
    (Algebra.ofId K M).comp (IntermediateField.botEquiv K L).toAlgHom
  have hbot := natCard_algHom_le_finrank_intermediateField_ind
    (K := K) (L := L) (M := M) (Module.finrank (⊥ : IntermediateField K L) L) ⊥ rfl σ₀
  let _ : Algebra (⊥ : IntermediateField K L) M := σ₀.toRingHom.toAlgebra
  let eqv : (L →ₐ[K] M) ≃ (L →ₐ[(⊥ : IntermediateField K L)] M) :=
    { toFun := fun φ ↦
        { toRingHom := φ.toRingHom
          commutes' := fun x ↦ by
            obtain ⟨c, rfl⟩ := e_bot.surjective x
            have hL : (algebraMap (⊥ : IntermediateField K L) L) (e_bot c) = algebraMap K L c :=
              rfl
            have hM : (algebraMap (⊥ : IntermediateField K L) M) (e_bot c) = algebraMap K M c := by
              change σ₀ (e_bot c) = algebraMap K M c
              simp [σ₀, e_bot]
            change φ ((algebraMap (⊥ : IntermediateField K L) L) (e_bot c)) = _
            rw [hL, hM, φ.commutes] }
      invFun := fun φ ↦
        { toRingHom := φ.toRingHom
          commutes' := fun c ↦ by
            have hL : (algebraMap (⊥ : IntermediateField K L) L) (e_bot c) = algebraMap K L c :=
              rfl
            have hM : (algebraMap (⊥ : IntermediateField K L) M) (e_bot c) = algebraMap K M c := by
              change σ₀ (e_bot c) = algebraMap K M c
              simp [σ₀, e_bot]
            change φ (algebraMap K L c) = algebraMap K M c
            rw [← hL, ← hM]
            exact φ.commutes (e_bot c) }
      left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
  rw [Nat.card_congr eqv, ← IntermediateField.finrank_bot' (F := K) (E := L)]
  exact hbot.2

end AtMost

section Auto

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- If `L / K` is an algebraic field extension, then every `K`-homomorphism `σ : L →ₐ[K] L` is
bijective (hence a `K`-automorphism), proved directly by injecting the finite root set of
`minpoly K a` into itself. -/
theorem algHom_bijective_of_isAlgebraic [Algebra.IsAlgebraic K L] (σ : L →ₐ[K] L) :
    Function.Bijective σ := by
  classical
  refine ⟨σ.injective, fun a ↦ ?_⟩
  let f := minpoly K a
  have ha_int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hf : f ≠ 0 := minpoly.ne_zero ha_int
  let N : Set L := { x : L | aeval x f = 0 }
  have hN_fin : N.Finite := by
    let emb : N → (f.map (algebraMap K L)).roots.toFinset :=
      fun x ↦ ⟨x.1, Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Polynomial.map_ne_zero hf)).mpr
          (by rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]; exact x.2))⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext congr(($h : L))
    have _ : Finite N := Finite.of_injective emb hemb
    exact Set.toFinite N
  let fN : N → N := fun x ↦ ⟨σ x.1, by
    change aeval (σ x.1) f = 0
    rw [Polynomial.aeval_algHom_apply σ x.1, x.2, map_zero]⟩
  have hfN_inj : Function.Injective fN := fun _ _ h ↦
    Subtype.ext (σ.injective (congrArg Subtype.val h))
  have hfN_surj : Function.Surjective fN := hN_fin.injective_iff_surjective.mp hfN_inj
  have ha_N : a ∈ N := minpoly.aeval K a
  obtain ⟨x, hx⟩ := hfN_surj ⟨a, ha_N⟩
  exact ⟨x.1, congrArg Subtype.val hx⟩

/-- For an algebraic extension `L / K`, `L ≃ₐ[K] L` is in canonical bijection with
`L →ₐ[K] L`. -/
noncomputable def algEquivEquivAlgHom [Algebra.IsAlgebraic K L] :
    (L ≃ₐ[K] L) ≃ (L →ₐ[K] L) where
  toFun := AlgEquiv.toAlgHom
  invFun σ := AlgEquiv.ofBijective σ (algHom_bijective_of_isAlgebraic σ)
  left_inv _ := AlgEquiv.ext fun _ ↦ rfl
  right_inv _ := AlgHom.ext fun _ ↦ rfl

@[simp]
theorem algEquivEquivAlgHom_apply [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) (x : L) :
    (algEquivEquivAlgHom σ) x = σ x := by
  rfl

@[simp]
theorem algEquivEquivAlgHom_symm_apply [Algebra.IsAlgebraic K L] (σ : L →ₐ[K] L) (x : L) :
    (algEquivEquivAlgHom.symm σ) x = σ x := by
  rfl

end Auto

end Papers.arxiv_2211_07508

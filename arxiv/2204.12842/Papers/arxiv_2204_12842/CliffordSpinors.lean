module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Plymen, "$2$-Spinors via Linear
   Algebra", arXiv:2204.12842 (v1), https://arxiv.org/abs/2204.12842. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.SymplecticForm
public import Papers.arxiv_2204_12842.WorldMetric

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# $4$-Spinors and the Clifford Map $\phi$

This module formalizes the first half of Section 2.1 (`4-spinors as a Clifford module`, lines
511--585) of Roger Plymen, "$2$-Spinors via Linear Algebra" (`arXiv:2204.12842v1`).

We construct the $4$-spinor space $\mathfrak{S} = S \oplus \overline{S}$, its natural basis
$\{e_1, e_2, \overline{e_1}, \overline{e_2}\}$, and its $\mathbb{Z}/2\mathbb{Z}$-grading; prove
the cyclic identity; define the Clifford map $\phi : S \otimes_\mathbb{C}
\overline{S} \to \mathrm{End}_\mathbb{C}(\mathfrak{S})$; prove the sharp anticommutation
identity $\phi(X)\phi(Y) + \phi(Y)\phi(X) = 2 h(X, Y) I_\mathfrak{S}$; and formalize a
counterexample to the literal compiled `Lemma \ref{quadratic}` (`main.tex` line 549), which
omits the factor of $2$.

## Main declarations

- `Papers.arxiv_2204_12842.DiracSpinorSpace`,
  `Papers.arxiv_2204_12842.diracBasis`,
  `Papers.arxiv_2204_12842.diracGrading`: $\mathfrak{S} = S \oplus \overline{S}$ (`main.tex` line
  514), its natural basis, and its $\mathbb{Z}/2\mathbb{Z}$-grading.
- `Papers.arxiv_2204_12842.cyclic_identity`,
  `Papers.arxiv_2204_12842.conj_cyclic_identity`: cyclic identity (`\label{cyclic}`, `main.tex`
  line 524) on $S$ and $\overline{S}$.
- `Papers.arxiv_2204_12842.cliffordMapComplex`,
  `Papers.arxiv_2204_12842.cliffordMapComplex_anticomm`,
  `Papers.arxiv_2204_12842.cliffordMapComplex_literal_quadratic_false`,
  `Papers.arxiv_2204_12842.literal_quadratic_lemma_counterexample`: the Clifford map $\phi$,
  its sharp anticommutation law, and refutations of the literal `Lemma \ref{quadratic}`.

## Source correspondence

- `main.tex` lines 511--585.

## Formalization Notes

- `main.tex` line 549: the displayed identity writes
  $\phi(X)\phi(Y) + \phi(Y)\phi(X) = h(X, Y) I_{\mathfrak{S}}$, omitting a factor of $2$ on the
  right-hand side (whereas the proof at line 581 derives
  $\frac{1}{2}(\phi(X)\phi(Y) + \phi(Y)\phi(X)) = h(X, Y) I$).
  See `Papers/arxiv_2204_12842/README.md` (`## Formalization Notes`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2204_12842

open ConjugateSpace

/-! ### $4$-spinor space $\mathfrak{S} = S \oplus \overline{S}$ and $\mathbb{Z}/2\mathbb{Z}$-grading
(`main.tex` L511-515, L593, L842) -/

section DiracSpace

/-- The complex vector space of $4$-spinors $\mathfrak{S} := S \oplus \overline{S}$
(`main.tex` lines 511--515). -/
abbrev DiracSpinorSpace (S : Type*) := S × ConjugateSpace S

theorem finrank_diracSpinorSpace {S : Type*} [AddCommGroup S] [Module ℂ S]
    (hS : Module.finrank ℂ S = 2) :
    Module.finrank ℂ (DiracSpinorSpace S) = 4 := by
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℂ (ConjugateSpace S) :=
    (finite_iff_finite_conjugateSpace).mpr inferInstance
  rw [Module.finrank_prod, finrank_conjugateSpace, hS]

/-- The natural basis $\{e_1, e_2, \overline{e_1}, \overline{e_2}\}$ of $\mathfrak{S}$
induced by a basis $\{e_1, e_2\}$ of $S$ (`main.tex` line 842). -/
noncomputable def diracBasis {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) :
    Module.Basis (Fin 4) ℂ (DiracSpinorSpace S) :=
  (e.prod (conjBasis e)).reindex finSumFinEquiv

@[simp] theorem diracBasis_zero {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) : diracBasis e 0 = (e 0, 0) := by
  rw [diracBasis, Module.Basis.reindex_apply,
    show finSumFinEquiv.symm 0 = Sum.inl 0 by decide, Module.Basis.prod_apply]
  rfl

@[simp] theorem diracBasis_one {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) : diracBasis e 1 = (e 1, 0) := by
  rw [diracBasis, Module.Basis.reindex_apply,
    show finSumFinEquiv.symm 1 = Sum.inl 1 by decide, Module.Basis.prod_apply]
  rfl

@[simp] theorem diracBasis_two {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) : diracBasis e 2 = (0, toConj (e 0)) := by
  rw [diracBasis, Module.Basis.reindex_apply,
    show finSumFinEquiv.symm 2 = Sum.inr 0 by decide, Module.Basis.prod_apply, Sum.elim_inr,
    Function.comp_apply, conjBasis_apply]
  rfl

@[simp] theorem diracBasis_three {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) : diracBasis e 3 = (0, toConj (e 1)) := by
  rw [diracBasis, Module.Basis.reindex_apply,
    show finSumFinEquiv.symm 3 = Sum.inr 1 by decide, Module.Basis.prod_apply, Sum.elim_inr,
    Function.comp_apply, conjBasis_apply]
  rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-grading of $\mathfrak{S} = S \oplus \overline{S}$, placing $S$ in
even degree `0` and $\overline{S}$ in odd degree `1` (`main.tex` line 593). -/
def diracGrading (S : Type*) [AddCommGroup S] [Module ℂ S] (i : ZMod 2) :
    Submodule ℂ (DiracSpinorSpace S) :=
  if i = 0 then LinearMap.range (LinearMap.inl ℂ S (ConjugateSpace S))
  else LinearMap.range (LinearMap.inr ℂ S (ConjugateSpace S))

@[simp] theorem mem_diracGrading_zero {S : Type*} [AddCommGroup S] [Module ℂ S]
    {x : DiracSpinorSpace S} : x ∈ diracGrading S 0 ↔ x.2 = 0 := by
  simp only [diracGrading, ↓reduceIte, LinearMap.mem_range, LinearMap.inl_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha], fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩⟩

@[simp] theorem mem_diracGrading_one {S : Type*} [AddCommGroup S] [Module ℂ S]
    {x : DiracSpinorSpace S} : x ∈ diracGrading S 1 ↔ x.1 = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [diracGrading, h10, ↓reduceIte, LinearMap.mem_range, LinearMap.inr_apply]
  exact ⟨fun ⟨b, hb⟩ ↦ by rw [← hb], fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩⟩

theorem diracGrading_isCompl (S : Type*) [AddCommGroup S] [Module ℂ S] :
    IsCompl (diracGrading S 0) (diracGrading S 1) := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro ⟨a, b⟩ ⟨h0, h1⟩
    rw [SetLike.mem_coe, mem_diracGrading_zero] at h0
    rw [SetLike.mem_coe, mem_diracGrading_one] at h1
    exact Prod.ext h1 h0
  · rw [codisjoint_iff_le_sup]
    rintro ⟨a, b⟩ _
    have hx : (a, b) = (a, 0) + (0, b) := by ext <;> simp
    rw [hx]
    exact Submodule.add_mem_sup (mem_diracGrading_zero.mpr rfl) (mem_diracGrading_one.mpr rfl)

end DiracSpace

/-! ### Cyclic identity and Clifford map (`main.tex` L520-585) -/

section CliffordMap

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

private theorem alternatingMap_eq_zero_of_finrank_eq_two (hS : Module.finrank ℂ S = 2)
    (α : S [⋀^Fin 3]→ₗ[ℂ] ℂ) : α = 0 := by
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  ext v
  refine α.map_linearDependent v fun hli ↦ ?_
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hS] at hcard
  omega

private noncomputable def cyclicVec (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (v : Fin 3 → S) : S :=
  symplecticForm φ (v 1) (v 2) • v 0 + symplecticForm φ (v 2) (v 0) • v 1 +
    symplecticForm φ (v 0) (v 1) • v 2

private lemma cyclicVec_update_add [DecidableEq (Fin 3)] (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (v : Fin 3 → S)
    (i : Fin 3) (x y : S) :
    cyclicVec φ (Function.update v i (x + y)) =
      cyclicVec φ (Function.update v i x) + cyclicVec φ (Function.update v i y) := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simp [cyclicVec, Fin.ext_iff, map_add, smul_add, add_smul]; abel
  · simp [cyclicVec, Fin.ext_iff, map_add, smul_add, add_smul]; abel
  · simp [cyclicVec, Fin.ext_iff, map_add, smul_add, add_smul]; abel
  · omega

private lemma cyclicVec_update_smul [DecidableEq (Fin 3)] (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (v : Fin 3 → S) (i : Fin 3) (c : ℂ) (x : S) :
    cyclicVec φ (Function.update v i (c • x)) = c • cyclicVec φ (Function.update v i x) := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · simp [cyclicVec, Fin.ext_iff, map_smul, smul_add, smul_smul]; ring_nf
  · simp [cyclicVec, Fin.ext_iff, map_smul, smul_add, smul_smul]; ring_nf
  · simp [cyclicVec, Fin.ext_iff, map_smul, smul_add, smul_smul]; ring_nf
  · omega

private lemma cyclicVec_eq_zero_of_eq (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (v : Fin 3 → S) {i j : Fin 3}
    (hv : v i = v j) (hij : i ≠ j) : cyclicVec φ v = 0 := by
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _, hj⟩ <;> try omega
  · dsimp at hv; rw [cyclicVec, hv, symplecticForm_self, symplecticForm_skew φ (v 2) (v 1)]; module
  · dsimp at hv; rw [cyclicVec, hv, symplecticForm_self, symplecticForm_skew φ (v 2) (v 1)]; module
  · dsimp at hv; rw [cyclicVec, hv, symplecticForm_self, symplecticForm_skew φ (v 2) (v 0)]; module
  · dsimp at hv; rw [cyclicVec, hv, symplecticForm_self, symplecticForm_skew φ (v 0) (v 2)]; module
  · dsimp at hv; rw [cyclicVec, hv, symplecticForm_self, symplecticForm_skew φ (v 1) (v 0)]; module
  · dsimp at hv; rw [cyclicVec, hv, symplecticForm_self, symplecticForm_skew φ (v 0) (v 1)]; module

private noncomputable def cyclicAlternatingForm (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (s : S) :
    S [⋀^Fin 3]→ₗ[ℂ] ℂ where
  toFun v := symplecticForm φ s (cyclicVec φ v)
  map_update_add' v i x y := by rw [cyclicVec_update_add, map_add]
  map_update_smul' v i c x := by rw [cyclicVec_update_smul, map_smul, RingHom.id_apply]
  map_eq_zero_of_eq' v i j hv hij := by rw [cyclicVec_eq_zero_of_eq φ v hv hij, map_zero]

/-- **Cyclic identity** (`main.tex` line 524): for any $a, b, c \in S$ with
$\dim_\mathbb{C} S = 2$,
$\varepsilon(b, c) a + \varepsilon(c, a) b + \varepsilon(a, b) c = 0$. -/
theorem cyclic_identity (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (a b c : S) :
    symplecticForm φ b c • a + symplecticForm φ c a • b + symplecticForm φ a b • c = 0 := by
  change cyclicVec φ ![a, b, c] = 0
  apply (symplecticForm_nondegenerate hS φ).2
  intro s
  have hzero := alternatingMap_eq_zero_of_finrank_eq_two hS (cyclicAlternatingForm φ s)
  exact congrArg (fun f : S [⋀^Fin 3]→ₗ[ℂ] ℂ ↦ f ![a, b, c]) hzero

/-- Cyclic identity on the conjugate spinor space $\overline{S}$ with $\overline{\varepsilon}$. -/
theorem conj_cyclic_identity (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (a b c : ConjugateSpace S) :
    conjSymplecticForm φ b c • a + conjSymplecticForm φ c a • b +
      conjSymplecticForm φ a b • c = 0 := by
  simp only [conjSymplecticForm_apply]
  exact cyclic_identity (finrank_conjugateSpace.trans hS) (conjSymplecticIso φ) a b c

private noncomputable def cliffordMapComplexBilin (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    S →ₗ[ℂ] ConjugateSpace S →ₗ[ℂ] Module.End ℂ (DiracSpinorSpace S) where
  toFun p :=
    { toFun q :=
        { toFun x :=
            ((Real.sqrt 2 : ℂ) • conjSymplecticForm φ x.2 q • p,
             (Real.sqrt 2 : ℂ) • symplecticForm φ p x.1 • q)
          map_add' x y := by
            ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
              add_smul, smul_add]
          map_smul' c x := by
            ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul,
              LinearMap.smul_apply, smul_eq_mul, smul_smul] <;> ring_nf }
      map_add' q₁ q₂ := by
        refine LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext ?_ ?_ <;>
          simp [map_add, add_smul, smul_add]
      map_smul' c q := by
        refine LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext ?_ ?_ <;>
          simp [map_smul, smul_smul] <;> ring_nf }
  map_add' p₁ p₂ := by
    refine LinearMap.ext fun q ↦ LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext ?_ ?_ <;>
      simp [map_add, add_smul, smul_add]
  map_smul' c p := by
    refine LinearMap.ext fun q ↦ LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext ?_ ?_ <;>
      simp [map_smul, smul_smul] <;> ring_nf

/-- The Clifford map $\phi : S \otimes_\mathbb{C} \overline{S} \to_\mathbb{C}
\mathrm{End}_\mathbb{C}(\mathfrak{S})$ defined by
$\phi(p \otimes \overline{q})(a \oplus \overline{b}) = \sqrt{2}(\overline{\varepsilon}(\overline{b},
\overline{q}) p \oplus \varepsilon(p, a)\overline{q})$ (`main.tex` line 543). -/
noncomputable def cliffordMapComplex (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    (S ⊗[ℂ] ConjugateSpace S) →ₗ[ℂ] Module.End ℂ (DiracSpinorSpace S) :=
  TensorProduct.lift (cliffordMapComplexBilin φ)

@[simp] theorem cliffordMapComplex_tmul_apply (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (p : S) (q : ConjugateSpace S) (a : S) (b : ConjugateSpace S) :
    cliffordMapComplex φ (p ⊗ₜ[ℂ] q) (a, b) =
      ((Real.sqrt 2 : ℂ) • conjSymplecticForm φ b q • p,
       (Real.sqrt 2 : ℂ) • symplecticForm φ p a • q) :=
  (rfl)

theorem cliffordMapComplex_mem_diracGrading_one (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (X : S ⊗[ℂ] ConjugateSpace S) {x : DiracSpinorSpace S} (hx : x ∈ diracGrading S 0) :
    cliffordMapComplex φ X x ∈ diracGrading S 1 := by
  rw [mem_diracGrading_zero] at hx
  rw [mem_diracGrading_one]
  induction X using TensorProduct.inductionOn with
  | tmul p q =>
    have h0 : x = (x.1, 0) := Prod.ext rfl hx
    rw [h0, cliffordMapComplex_tmul_apply]
    simp only [map_zero, LinearMap.zero_apply, zero_smul, smul_zero]
  | add X₁ X₂ hX₁ hX₂ => simp [map_add, hX₁, hX₂]

theorem cliffordMapComplex_mem_diracGrading_zero (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (X : S ⊗[ℂ] ConjugateSpace S) {x : DiracSpinorSpace S} (hx : x ∈ diracGrading S 1) :
    cliffordMapComplex φ X x ∈ diracGrading S 0 := by
  rw [mem_diracGrading_one] at hx
  rw [mem_diracGrading_zero]
  induction X using TensorProduct.inductionOn with
  | tmul p q =>
    have h0 : x = (0, x.2) := Prod.ext hx rfl
    rw [h0, cliffordMapComplex_tmul_apply]
    simp only [map_zero, zero_smul, smul_zero]
  | add X₁ X₂ hX₁ hX₂ => simp [map_add, hX₁, hX₂]

private lemma cliffordMapComplex_tmul_anticomm (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (p r : S) (q s : ConjugateSpace S) :
    cliffordMapComplex φ (p ⊗ₜ[ℂ] q) * cliffordMapComplex φ (r ⊗ₜ[ℂ] s) +
      cliffordMapComplex φ (r ⊗ₜ[ℂ] s) * cliffordMapComplex φ (p ⊗ₜ[ℂ] q) =
      (2 * worldBilinComplex φ (p ⊗ₜ[ℂ] q) (r ⊗ₜ[ℂ] s)) • 1 := by
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hcyc1 : ∀ a : S,
      symplecticForm φ p a • r - symplecticForm φ r a • p = symplecticForm φ p r • a := by
    intro a
    have hc := cyclic_identity hS φ p r a
    rw [symplecticForm_skew φ a p, neg_smul] at hc
    apply eq_of_sub_eq_zero
    calc
      symplecticForm φ p a • r - symplecticForm φ r a • p - symplecticForm φ p r • a
        = -(symplecticForm φ r a • p + -(symplecticForm φ p a • r) +
            symplecticForm φ p r • a) := by abel
      _ = 0 := by rw [hc, neg_zero]
  have hcyc2 : ∀ b : ConjugateSpace S,
      conjSymplecticForm φ b s • q - conjSymplecticForm φ b q • s =
        conjSymplecticForm φ q s • b := by
    intro b
    have hc := conj_cyclic_identity hS φ q s b
    rw [conjSymplecticForm_skew φ s b, neg_smul] at hc
    apply eq_of_sub_eq_zero
    calc
      conjSymplecticForm φ b s • q - conjSymplecticForm φ b q • s -
          conjSymplecticForm φ q s • b
        = -(conjSymplecticForm φ b q • s + -(conjSymplecticForm φ b s • q) +
            conjSymplecticForm φ q s • b) := by abel
      _ = -(conjSymplecticForm φ q s • b + -(conjSymplecticForm φ b s • q) +
            conjSymplecticForm φ b q • s) := by congr 1; abel
      _ = 0 := by
        rw [show conjSymplecticForm φ q s • b + -(conjSymplecticForm φ b s • q) +
            conjSymplecticForm φ b q • s =
            -(conjSymplecticForm φ b s • q) + conjSymplecticForm φ b q • s +
              conjSymplecticForm φ q s • b from by abel, hc, neg_zero]
  refine LinearMap.ext fun ⟨a, b⟩ ↦ Prod.ext ?_ ?_
  · simp only [LinearMap.add_apply, mul_apply_eq_comp, cliffordMapComplex_tmul_apply,
      LinearMap.smul_apply, one_apply_eq_self, worldBilinComplex_tmul, Prod.fst_add, Prod.smul_fst]
    have hswap1 : conjSymplecticForm φ s q = -conjSymplecticForm φ q s :=
      conjSymplecticForm_skew φ s q
    calc
      (Real.sqrt 2 : ℂ) •
            conjSymplecticForm φ ((Real.sqrt 2 : ℂ) • symplecticForm φ r a • s) q • p +
          (Real.sqrt 2 : ℂ) •
            conjSymplecticForm φ ((Real.sqrt 2 : ℂ) • symplecticForm φ p a • q) s • r
        = (2 * conjSymplecticForm φ q s) •
            (symplecticForm φ p a • r - symplecticForm φ r a • p) := by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hswap1]
          rw [smul_smul, smul_smul]
          have hleft : ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) *
              (symplecticForm φ r a * -conjSymplecticForm φ q s))) • p =
              (-((2 * conjSymplecticForm φ q s) * symplecticForm φ r a)) • p := by
            congr 1; rw [← mul_assoc, ← sq, hsqrt]; ring
          have hright : ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) *
              (symplecticForm φ p a * conjSymplecticForm φ q s))) • r =
              ((2 * conjSymplecticForm φ q s) * symplecticForm φ p a) • r := by
            congr 1; rw [← mul_assoc, ← sq, hsqrt]; ring
          rw [hleft, hright, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, add_comm]
      _ = (2 * (symplecticForm φ p r * conjSymplecticForm φ q s)) • a := by
          rw [hcyc1 a, smul_smul]
          ring_nf
  · simp only [LinearMap.add_apply, mul_apply_eq_comp, cliffordMapComplex_tmul_apply,
      LinearMap.smul_apply, one_apply_eq_self, worldBilinComplex_tmul, Prod.snd_add, Prod.smul_snd]
    calc
      (Real.sqrt 2 : ℂ) •
            symplecticForm φ p ((Real.sqrt 2 : ℂ) • conjSymplecticForm φ b s • r) • q +
          (Real.sqrt 2 : ℂ) •
            symplecticForm φ r ((Real.sqrt 2 : ℂ) • conjSymplecticForm φ b q • p) • s
        = (2 * symplecticForm φ p r) •
            (conjSymplecticForm φ b s • q - conjSymplecticForm φ b q • s) := by
          simp only [map_smul, smul_eq_mul, symplecticForm_skew φ r p]
          rw [smul_smul, smul_smul]
          have hleft : ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) *
              (conjSymplecticForm φ b s * symplecticForm φ p r))) • q =
              ((2 * symplecticForm φ p r) * conjSymplecticForm φ b s) • q := by
            congr 1; rw [← mul_assoc, ← sq, hsqrt]; ring
          have hright : ((Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) *
              (conjSymplecticForm φ b q * -symplecticForm φ p r))) • s =
              (-((2 * symplecticForm φ p r) * conjSymplecticForm φ b q)) • s := by
            congr 1; rw [← mul_assoc, ← sq, hsqrt]; ring
          rw [hleft, hright, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      _ = (2 * (symplecticForm φ p r * conjSymplecticForm φ q s)) • b := by
          rw [hcyc2 b, smul_smul]
          ring_nf

/-- **Sharp repair of Lemma `\label{quadratic}`** (`main.tex` line 549):
for all $X, Y \in S \otimes_\mathbb{C} \overline{S}$,
$\phi(X)\phi(Y) + \phi(Y)\phi(X) = 2 h(X, Y) I_\mathfrak{S}$. -/
theorem cliffordMapComplex_anticomm (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (X Y : S ⊗[ℂ] ConjugateSpace S) :
    cliffordMapComplex φ X * cliffordMapComplex φ Y +
      cliffordMapComplex φ Y * cliffordMapComplex φ X =
      (2 * worldBilinComplex φ X Y) • 1 := by
  induction X using TensorProduct.inductionOn with
  | tmul p q =>
    induction Y using TensorProduct.inductionOn with
    | tmul r s => exact cliffordMapComplex_tmul_anticomm hS φ p r q s
    | add Y₁ Y₂ h₁ h₂ =>
      simp only [map_add, mul_add, add_mul, add_smul]
      calc
        cliffordMapComplex φ (p ⊗ₜ q) * cliffordMapComplex φ Y₁ +
            cliffordMapComplex φ (p ⊗ₜ q) * cliffordMapComplex φ Y₂ +
            (cliffordMapComplex φ Y₁ * cliffordMapComplex φ (p ⊗ₜ q) +
            cliffordMapComplex φ Y₂ * cliffordMapComplex φ (p ⊗ₜ q))
          = (cliffordMapComplex φ (p ⊗ₜ q) * cliffordMapComplex φ Y₁ +
              cliffordMapComplex φ Y₁ * cliffordMapComplex φ (p ⊗ₜ q)) +
            (cliffordMapComplex φ (p ⊗ₜ q) * cliffordMapComplex φ Y₂ +
              cliffordMapComplex φ Y₂ * cliffordMapComplex φ (p ⊗ₜ q)) := by abel
        _ = _ := by rw [h₁, h₂, ← add_smul]
  | add X₁ X₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, add_smul]
    calc
      cliffordMapComplex φ X₁ * cliffordMapComplex φ Y +
          cliffordMapComplex φ X₂ * cliffordMapComplex φ Y +
          (cliffordMapComplex φ Y * cliffordMapComplex φ X₁ +
          cliffordMapComplex φ Y * cliffordMapComplex φ X₂)
        = (cliffordMapComplex φ X₁ * cliffordMapComplex φ Y +
            cliffordMapComplex φ Y * cliffordMapComplex φ X₁) +
          (cliffordMapComplex φ X₂ * cliffordMapComplex φ Y +
            cliffordMapComplex φ Y * cliffordMapComplex φ X₂) := by abel
      _ = _ := by rw [h₁, h₂, ← add_smul]

theorem cliffordMapComplex_sq (hS : Module.finrank ℂ S = 2) (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ)
    (X : S ⊗[ℂ] ConjugateSpace S) :
    cliffordMapComplex φ X * cliffordMapComplex φ X = worldBilinComplex φ X X • 1 := by
  have h : (2 : ℂ) • (cliffordMapComplex φ X * cliffordMapComplex φ X) =
      (2 * worldBilinComplex φ X X) • 1 := by
    rw [two_smul]
    exact cliffordMapComplex_anticomm hS φ X X
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have h' := congrArg ((2 : ℂ)⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ h2] using h'

theorem cliffordMapComplex_worldSubspace_sq (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (v : worldSubspace S) :
    cliffordMapComplex φ (v : S ⊗[ℂ] ConjugateSpace S) *
      cliffordMapComplex φ (v : S ⊗[ℂ] ConjugateSpace S) =
      ((worldQuadraticForm φ v : ℝ) : ℂ) • 1 := by
  rw [cliffordMapComplex_sq hS φ v, worldQuadraticForm_apply, worldBilinReal_apply]

theorem cliffordMapComplex_worldSubspace_anticomm (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (u v : worldSubspace S) :
    cliffordMapComplex φ (u : S ⊗[ℂ] ConjugateSpace S) *
        cliffordMapComplex φ (v : S ⊗[ℂ] ConjugateSpace S) +
      cliffordMapComplex φ (v : S ⊗[ℂ] ConjugateSpace S) *
        cliffordMapComplex φ (u : S ⊗[ℂ] ConjugateSpace S) =
      ((2 * worldBilinReal φ u v : ℝ) : ℂ) • 1 := by
  rw [cliffordMapComplex_anticomm hS φ u v, Complex.ofReal_mul, Complex.ofReal_ofNat,
    worldBilinReal_apply]

/-- Refutation of the literal `Lemma \ref{quadratic}` (`main.tex` line 549) for any
$2$-dimensional complex spinor space $S$: $\phi(X)\phi(Y)+\phi(Y)\phi(X)$ differs from
$h(X,Y) I_\mathfrak{S}$ by the omitted factor of $2$. -/
theorem cliffordMapComplex_literal_quadratic_false (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) :
    ¬ ∀ X Y : S ⊗[ℂ] ConjugateSpace S,
      cliffordMapComplex φ X * cliffordMapComplex φ Y +
        cliffordMapComplex φ Y * cliffordMapComplex φ X =
        worldBilinComplex φ X Y • 1 := by
  intro hlit
  have : Module.Finite ℂ S := Module.finite_of_finrank_pos (by omega)
  let e : Module.Basis (Fin 2) ℂ S := (Module.finBasis ℂ S).reindex (finCongr hS)
  let c := φ (exteriorPower.ιMulti ℂ 2 ![e 0, e 1])
  have hc0 : c ≠ 0 := by
    intro h0
    have hnz := (symplecticForm_nondegenerate hS φ).1
    have hcontra : symplecticForm φ (e 0) = 0 := by
      ext y
      obtain ⟨y₀, y₁, rfl⟩ : ∃ y₀ y₁ : ℂ, y₀ • e 0 + y₁ • e 1 = y := by
        refine ⟨e.repr y 0, e.repr y 1, ?_⟩
        have hsum := e.sum_repr y
        rw [Fin.sum_univ_two] at hsum
        exact hsum
      simp only [map_add, map_smul, smul_eq_mul, LinearMap.zero_apply]
      rw [symplecticForm_self, symplecticForm_apply, show φ (exteriorPower.ιMulti ℂ 2 ![e 0, e 1]) =
        c from rfl, h0, mul_zero, mul_zero, add_zero]
    exact e.ne_zero 0 (hnz (e 0) fun y ↦ by rw [hcontra]; rfl)
  let X := worldTetradTensor e 0
  have hanti := cliffordMapComplex_anticomm hS φ X X
  have hX : worldBilinComplex φ X X ≠ 0 := by
    have hprod : worldBilinComplex φ X X =
        (c * starRingEnd ℂ c) * worldBilinComplex (basisSymplecticIso e) X X := by
      have hconst : ∀ y, φ y = c * basisSymplecticIso e y := by
        intro y
        have hy : y = basisSymplecticIso e y • exteriorPower.ιMulti ℂ 2 ![e 0, e 1] := by
          apply (basisSymplecticIso e).injective
          rw [map_smul, smul_eq_mul, basisSymplecticIso_self, mul_one]
        conv_lhs => rw [hy, map_smul, smul_eq_mul, mul_comm]
      have h00 : symplecticForm φ (e 0) (e 0) = 0 := symplecticForm_self _ _
      have h11 : symplecticForm φ (e 1) (e 1) = 0 := symplecticForm_self _ _
      have h01 : symplecticForm φ (e 0) (e 1) = c := by rw [symplecticForm_apply]
      have h10 : symplecticForm φ (e 1) (e 0) = -c := by rw [symplecticForm_skew, h01]
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
        norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hbase : worldBilinComplex (basisSymplecticIso e) X X = 1 := by
        rw [show X = (worldTetrad e 0 : S ⊗[ℂ] ConjugateSpace S) from (coe_worldTetrad e 0).symm,
          ← worldBilinReal_apply, worldBilinReal_worldTetrad]
        simp
      rw [hbase, mul_one]
      simp only [X, worldTetradTensor_zero, map_smul, LinearMap.smul_apply, map_add,
        LinearMap.add_apply, worldBilinComplex_tmul, conjSymplecticForm_toConj, h00, h11, h01,
        h10, map_neg, smul_eq_mul]
      ring_nf
      rw [hsq]
      ring
    rw [hprod]
    have hnorm : c * starRingEnd ℂ c ≠ 0 := mul_ne_zero hc0 ((map_ne_zero (starRingEnd ℂ)).mpr hc0)
    have h1 : worldBilinComplex (basisSymplecticIso e) X X = 1 := by
      rw [show X = (worldTetrad e 0 : S ⊗[ℂ] ConjugateSpace S) from (coe_worldTetrad e 0).symm,
        ← worldBilinReal_apply, worldBilinReal_worldTetrad]
      simp
    rw [h1, mul_one]
    exact hnorm
  have heq := hanti.symm.trans (hlit X X)
  have h1 : (2 * worldBilinComplex φ X X - worldBilinComplex φ X X) •
      (1 : Module.End ℂ (DiracSpinorSpace S)) = 0 := by
    rw [sub_smul, heq, sub_self]
  have h2 : worldBilinComplex φ X X • (e 0, (0 : ConjugateSpace S)) = 0 := by
    have hval := LinearMap.congr_fun h1 (e 0, (0 : ConjugateSpace S))
    simpa [sub_eq_add_neg, two_mul] using hval
  have h3 : worldBilinComplex φ X X = 0 :=
    (smul_eq_zero.mp (congrArg Prod.fst h2)).resolve_right (e.ne_zero 0)
  exact hX h3

/-- Explicit counterexample on the standard spinor space $\mathbb{C}^2$ to the literal
`Lemma \ref{quadratic}` (`main.tex` line 549). -/
theorem literal_quadratic_lemma_counterexample :
    ∃ X Y : (Fin 2 → ℂ) ⊗[ℂ] ConjugateSpace (Fin 2 → ℂ),
      cliffordMapComplex (basisSymplecticIso (Pi.basisFun ℂ (Fin 2))) X *
          cliffordMapComplex (basisSymplecticIso (Pi.basisFun ℂ (Fin 2))) Y +
        cliffordMapComplex (basisSymplecticIso (Pi.basisFun ℂ (Fin 2))) Y *
          cliffordMapComplex (basisSymplecticIso (Pi.basisFun ℂ (Fin 2))) X ≠
        worldBilinComplex (basisSymplecticIso (Pi.basisFun ℂ (Fin 2))) X Y • 1 := by
  let e := Pi.basisFun ℂ (Fin 2)
  let φ := basisSymplecticIso e
  let X := worldTetradTensor e 0
  refine ⟨X, X, ?_⟩
  intro hlit
  have hanti := cliffordMapComplex_anticomm (Module.finrank_fin_fun ℂ) φ X X
  have hX : worldBilinComplex φ X X = 1 := by
    rw [show X = (worldTetrad e 0 : (Fin 2 → ℂ) ⊗[ℂ] ConjugateSpace (Fin 2 → ℂ)) from
        (coe_worldTetrad e 0).symm,
      ← worldBilinReal_apply, worldBilinReal_worldTetrad]
    simp
  rw [hX, mul_one] at hanti
  change cliffordMapComplex φ X * cliffordMapComplex φ X +
      cliffordMapComplex φ X * cliffordMapComplex φ X = worldBilinComplex φ X X • 1 at hlit
  rw [hX, one_smul] at hlit
  have h21 : (2 : ℂ) • (1 : Module.End ℂ (DiracSpinorSpace (Fin 2 → ℂ))) = 1 :=
    hanti.symm.trans hlit
  have hval := congrArg (fun T : Module.End ℂ (DiracSpinorSpace (Fin 2 → ℂ)) ↦
    (T (e 0, 0)).1 0) h21
  simp [e] at hval

end CliffordMap

end Papers.arxiv_2204_12842

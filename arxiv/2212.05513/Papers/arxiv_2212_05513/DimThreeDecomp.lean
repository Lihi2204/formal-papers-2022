module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Dávid Matolcsi, Máté
   Matolcsi, Gábor Somlai, "Tiling and weak tiling in $(\mathbb{Z}_p)^d$", arXiv:2212.05513,
   https://arxiv.org/abs/2212.05513. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05513.Averaging
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 3 (Part 2a): Subspace Geometry and Greedy Decompositions in $(\mathbb{Z}/p\mathbb{Z})^3$

Subspace geometry (`planesThree`, `linesThree`), Pontryagin-dual symmetry of complementary
4-tuples (`IsComplementaryQuadruple.dual`), and the greedy plane-and-line decomposition
(`\eqref{decomp}` and `\eqref{decomp1}`) used in Section 3 (`main.tex`, lines 419–500) of
Kiss–Matolcsi–Matolcsi–Somlai, *Tiling and weak tiling in $(\mathbb{Z}_p)^d$* (`arXiv:2212.05513`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_05513.planesThree`, `Papers.arxiv_2212_05513.linesThree`: finite sets of
  2-dimensional planes and 1-dimensional lines through the origin in $(\mathbb{Z}/p\mathbb{Z})^3$,
  with `card_linesThree`, `card_planesThree`, `dotOrthogonal_mem_linesThree_iff`,
  `dotOrthogonal_mem_planesThree_iff`, and `exists_ne_zero_mem_inf_of_mem_planesThree`.
* `Papers.arxiv_2212_05513.isAddTiling_toFinset_submodule_of_sub_inter`,
  `Papers.arxiv_2212_05513.isAddTiling_filter_submodule_of_sub_inter`,
  `Papers.arxiv_2212_05513.isAddTile_of_sub_inter_submodule`: subspace tiling criteria in
  $(\mathbb{Z}/p\mathbb{Z})^d$.
* `Papers.arxiv_2212_05513.IsComplementaryQuadruple.dual`: Pontryagin duality for
  complementary 4-tuples.
* `Papers.arxiv_2212_05513.GreedyStepMax`,
  `Papers.arxiv_2212_05513.rayType_greedy_decomp_unique`,
  `Papers.arxiv_2212_05513.rayType_decomp`,
  `Papers.arxiv_2212_05513.realDftRe_rayType_decomp`,
  `Papers.arxiv_2212_05513.rayType_decomp_of_support_ne_univ`: unique greedy plane-and-line
  decomposition (`\eqref{decomp}`), its Fourier transform, and the reduced decomposition
  (`\eqref{decomp1}`).

## Source correspondence (`main.tex`, `arXiv:2212.05513`)

* Lines 428–433 (`\eqref{decomp}`): `Papers.arxiv_2212_05513.planesThree`,
  `Papers.arxiv_2212_05513.linesThree`, `Papers.arxiv_2212_05513.card_linesThree`,
  `Papers.arxiv_2212_05513.card_planesThree`, `Papers.arxiv_2212_05513.GreedyStepMax`,
  `Papers.arxiv_2212_05513.rayType_greedy_decomp_unique`,
  `Papers.arxiv_2212_05513.rayType_decomp`.
* Lines 461–466 (`\eqref{decomp1}`): `Papers.arxiv_2212_05513.realDftRe_rayType_decomp`,
  `Papers.arxiv_2212_05513.rayType_decomp_of_support_ne_univ`.
* Dual symmetry used in Proposition `\ref{de3}`:
  `Papers.arxiv_2212_05513.IsComplementaryQuadruple.dual`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05513

open scoped BigOperators Pointwise

/-! ### Subspace Geometry in $(\mathbb{Z}/p\mathbb{Z})^3$ and Subspace Tiling Criterion -/

section SubspaceGeometry

/-- The finite set of 2-dimensional $\mathbb{F}_p$-subspaces (planes through the origin) in
$(\mathbb{Z}/p\mathbb{Z})^3$. -/
noncomputable def planesThree (p : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin 3 → ZMod p)) :=
  Finset.univ.filter (fun S ↦ Module.finrank (ZMod p) S = 2)

theorem planesThree_def (p : ℕ) [Fact p.Prime] :
    planesThree p = Finset.univ.filter (fun S : Submodule (ZMod p) (Fin 3 → ZMod p) ↦
      Module.finrank (ZMod p) S = 2) := by rfl

@[simp, grind =]
theorem mem_planesThree_iff {p : ℕ} [Fact p.Prime] (S : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    S ∈ planesThree p ↔ Module.finrank (ZMod p) S = 2 := by simp [planesThree_def]

/-- The finite set of 1-dimensional $\mathbb{F}_p$-subspaces (lines through the origin) in
$(\mathbb{Z}/p\mathbb{Z})^3$. -/
noncomputable def linesThree (p : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin 3 → ZMod p)) :=
  Finset.univ.filter (fun L ↦ Module.finrank (ZMod p) L = 1)

theorem linesThree_def (p : ℕ) [Fact p.Prime] :
    linesThree p = Finset.univ.filter (fun L : Submodule (ZMod p) (Fin 3 → ZMod p) ↦
      Module.finrank (ZMod p) L = 1) := by rfl

@[simp, grind =]
theorem mem_linesThree_iff {p : ℕ} [Fact p.Prime] (L : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    L ∈ linesThree p ↔ Module.finrank (ZMod p) L = 1 := by simp [linesThree_def]

private lemma finrank_zmod_vec (p d : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (Fin d → ZMod p) = d := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma finrank_add_finrank_dotOrthogonal {p d : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin d → ZMod p)) :
    Module.finrank (ZMod p) W + Module.finrank (ZMod p) W.dotOrthogonal = d := by
  have h := Submodule.card_mul_card_dotOrthogonal W
  rw [Submodule.card_submodule_eq_pow_finrank, Submodule.card_submodule_eq_pow_finrank,
    ← pow_add] at h
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt h

/-- Orthogonal annihilator maps planes in $(\mathbb{Z}/p\mathbb{Z})^3$ to lines. -/
theorem dotOrthogonal_mem_linesThree_iff {p : ℕ} [Fact p.Prime]
    (S : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    S.dotOrthogonal ∈ linesThree p ↔ S ∈ planesThree p := by
  rw [mem_linesThree_iff, mem_planesThree_iff]
  have h := finrank_add_finrank_dotOrthogonal S; omega

/-- Orthogonal annihilator maps lines in $(\mathbb{Z}/p\mathbb{Z})^3$ to planes. -/
theorem dotOrthogonal_mem_planesThree_iff {p : ℕ} [Fact p.Prime]
    (L : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    L.dotOrthogonal ∈ planesThree p ↔ L ∈ linesThree p := by
  rw [mem_planesThree_iff, mem_linesThree_iff]
  have h := finrank_add_finrank_dotOrthogonal L; omega

private lemma exists_ne_zero_mem_of_finrank_pos {p d : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin d → ZMod p)} (hW : 1 ≤ Module.finrank (ZMod p) W) :
    ∃ x ∈ W, x ≠ 0 := by
  by_contra hall; push Not at hall
  rw [(Submodule.eq_bot_iff W).mpr hall, finrank_bot] at hW; omega

private lemma span_singleton_eq_of_mem_of_finrank_eq_one {p d : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin d → ZMod p)} (hL : Module.finrank (ZMod p) L = 1)
    {x : Fin d → ZMod p} (hxL : x ∈ L) (hx0 : x ≠ 0) :
    Submodule.span (ZMod p) {x} = L :=
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem x L).mpr hxL)
    ((Submodule.finrank_span_singleton hx0).trans hL.symm)

private lemma eq_of_mem_linesThree_of_mem {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hL₁ : L₁ ∈ linesThree p) (hL₂ : L₂ ∈ linesThree p)
    {x : Fin 3 → ZMod p} (hx₁ : x ∈ L₁) (hx₂ : x ∈ L₂) (hx0 : x ≠ 0) : L₁ = L₂ :=
  (span_singleton_eq_of_mem_of_finrank_eq_one (mem_linesThree_iff _ |>.mp hL₁) hx₁ hx0).symm.trans
    (span_singleton_eq_of_mem_of_finrank_eq_one (mem_linesThree_iff _ |>.mp hL₂) hx₂ hx0)

/-- Any two 2-dimensional subspaces in $(\mathbb{Z}/p\mathbb{Z})^3$ share a nonzero vector. -/
theorem exists_ne_zero_mem_inf_of_mem_planesThree {p : ℕ} [Fact p.Prime]
    {S₁ S₂ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) :
    ∃ x ∈ S₁ ⊓ S₂, x ≠ 0 := by
  have hsup : Module.finrank (ZMod p) ↥(S₁ ⊔ S₂) ≤ 3 := by
    simpa [finrank_zmod_vec] using Submodule.finrank_le (S₁ ⊔ S₂)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [(mem_planesThree_iff S₁).mp hS₁, (mem_planesThree_iff S₂).mp hS₂] at hadd
  exact exists_ne_zero_mem_of_finrank_pos (by omega)

private lemma card_toFinset_submodule {p d : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin d → ZMod p)) :
    (W : Set (Fin d → ZMod p)).toFinite.toFinset.card = Nat.card W := by
  classical
  rw [← Fintype.card_of_subtype (W : Set (Fin d → ZMod p)).toFinite.toFinset
    (p := (· ∈ W)) fun x ↦ by simp, Nat.card_eq_fintype_card]

/-- There are $p^2 + p + 1$ lines through the origin in $(\mathbb{Z}/p\mathbb{Z})^3$. -/
theorem card_linesThree (p : ℕ) [Fact p.Prime] :
    (linesThree p).card = p ^ 2 + p + 1 := by
  classical
  let U : Finset (Fin 3 → ZMod p) := Finset.univ.filter (fun x ↦ x ≠ 0)
  let punc : Submodule (ZMod p) (Fin 3 → ZMod p) → Finset (Fin 3 → ZMod p) :=
    fun L ↦ Finset.univ.filter (fun x ↦ x ∈ L ∧ x ≠ 0)
  have hU_eq : U = (linesThree p).biUnion punc := by
    ext x; simp only [U, punc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hx0 ↦ ⟨Submodule.span (ZMod p) {x},
      (mem_linesThree_iff _).mpr (Submodule.finrank_span_singleton hx0),
      Submodule.mem_span_singleton_self x, hx0⟩, fun ⟨_, _, _, hx0⟩ ↦ hx0⟩
  have hdisj :
      (linesThree p : Set (Submodule (ZMod p) (Fin 3 → ZMod p))).PairwiseDisjoint punc := by
    intro L₁ hL₁ L₂ hL₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [punc, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (eq_of_mem_linesThree_of_mem hL₁ hL₂ hx₁.1 hx₂.1 hx₁.2)
  have hpunc_card : ∀ L ∈ linesThree p, (punc L).card = p - 1 := fun L hL ↦ by
    have herase : punc L = (L : Set (Fin 3 → ZMod p)).toFinite.toFinset.erase 0 := by
      ext x; simp [punc, and_comm]
    rw [herase, Finset.card_erase_of_mem (by simp [L.zero_mem]), card_toFinset_submodule L,
      Submodule.card_submodule_eq_pow_finrank, (mem_linesThree_iff L).mp hL, pow_one]
  have hU_card : U.card = p ^ 3 - 1 := by
    dsimp only [U]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hmul : p ^ 3 - 1 = (linesThree p).card * (p - 1) := by
    rw [← hU_card, hU_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hpunc_card,
      Finset.sum_const, smul_eq_mul]
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hz : ((p ^ 3 - 1 : ℕ) : ℤ) = (((linesThree p).card * (p - 1) : ℕ) : ℤ) :=
    congrArg Nat.cast hmul
  rw [Nat.cast_sub (Nat.one_le_pow 3 p (by omega)), Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub hp1.le, Nat.cast_one,
    (by ring : (p : ℤ) ^ 3 - 1 = ((p : ℤ) ^ 2 + (p : ℤ) + 1) * ((p : ℤ) - 1))] at hz
  exact_mod_cast mul_right_cancel₀ (by omega : (p : ℤ) - 1 ≠ 0) hz.symm

/-- There are $p^2 + p + 1$ planes through the origin in $(\mathbb{Z}/p\mathbb{Z})^3$. -/
theorem card_planesThree (p : ℕ) [Fact p.Prime] :
    (planesThree p).card = p ^ 2 + p + 1 :=
  (card_linesThree p) ▸ Finset.card_nbij' Submodule.dotOrthogonal Submodule.dotOrthogonal
    (fun S hS ↦ (dotOrthogonal_mem_linesThree_iff S).mpr hS)
    (fun L hL ↦ (dotOrthogonal_mem_planesThree_iff L).mpr hL)
    (fun S _ ↦ Submodule.zmod_dotOrthogonal_dotOrthogonal S)
    (fun L _ ↦ Submodule.zmod_dotOrthogonal_dotOrthogonal L)

/-- Subspace tiling criterion: if $(A - A) \cap W \subseteq \{0\}$ and $|A| \cdot |W| = p^d$,
then $A$ tiles $(\mathbb{Z}/p\mathbb{Z})^d$ with $W$. -/
theorem isAddTiling_toFinset_submodule_of_sub_inter {p d : ℕ} [NeZero p]
    {A : Finset (Fin d → ZMod p)} {W : Submodule (ZMod p) (Fin d → ZMod p)}
    (hdisj : ((A : Set (Fin d → ZMod p)) - (A : Set (Fin d → ZMod p))) ∩
      (W : Set (Fin d → ZMod p)) ⊆ {0})
    (hcard : A.card * Nat.card W = p ^ d) :
    A.IsAddTiling (W : Set (Fin d → ZMod p)).toFinite.toFinset := by
  let B : Finset (Fin d → ZMod p) := (W : Set (Fin d → ZMod p)).toFinite.toFinset
  let φ : A × B → (Fin d → ZMod p) := fun q ↦ (q.1 : Fin d → ZMod p) + (q.2 : Fin d → ZMod p)
  have hinj : Function.Injective φ := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    dsimp only [φ] at heq
    have hsub : a₁ - a₂ = b₂ - b₁ := sub_eq_sub_iff_add_eq_add.mpr (add_comm a₂ b₂ ▸ heq)
    have ha_eq : a₁ = a₂ := sub_eq_zero.mp (Set.mem_singleton_iff.mp (hdisj
      ⟨Set.sub_mem_sub ha₁ ha₂, hsub ▸ W.sub_mem ((Set.Finite.mem_toFinset _).mp hb₂)
        ((Set.Finite.mem_toFinset _).mp hb₁)⟩))
    subst ha_eq
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (add_left_cancel heq))
  have hcard_eq : Fintype.card (A × B) = Fintype.card (Fin d → ZMod p) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_toFinset_submodule W,
      hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact (Finset.isAddTiling_iff A B).mpr fun g ↦
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩).existsUnique g

/-- Subspace tiling criterion with `Finset.filter`: if $(A - A) \cap W \subseteq \{0\}$ and
$|A| \cdot |W| = p^d$, then $A$ tiles $(\mathbb{Z}/p\mathbb{Z})^d$ with
`Finset.univ.filter (· ∈ W)`. -/
theorem isAddTiling_filter_submodule_of_sub_inter {p d : ℕ} [NeZero p]
    {A : Finset (Fin d → ZMod p)} (W : Submodule (ZMod p) (Fin d → ZMod p))
    [DecidablePred (· ∈ W)]
    (hdisj : ((A : Set (Fin d → ZMod p)) - (A : Set (Fin d → ZMod p))) ∩
      (W : Set (Fin d → ZMod p)) ⊆ {0})
    (hcard : A.card * Nat.card W = p ^ d) :
    A.IsAddTiling (Finset.univ.filter (· ∈ W)) := by
  convert isAddTiling_toFinset_submodule_of_sub_inter hdisj hcard using 1; ext x; simp

/-- Subspace tile corollary: if $(A - A) \cap W \subseteq \{0\}$ and $|A| \cdot |W| = p^d$,
then $A$ is an additive tile of $(\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem isAddTile_of_sub_inter_submodule {p d : ℕ} [NeZero p]
    {A : Finset (Fin d → ZMod p)} {W : Submodule (ZMod p) (Fin d → ZMod p)}
    (hdisj : ((A : Set (Fin d → ZMod p)) - (A : Set (Fin d → ZMod p))) ∩
      (W : Set (Fin d → ZMod p)) ⊆ {0})
    (hcard : A.card * Nat.card W = p ^ d) : A.IsAddTile :=
  (Finset.isAddTile_iff A).mpr ⟨_, isAddTiling_toFinset_submodule_of_sub_inter hdisj hcard⟩

end SubspaceGeometry

/-! ### Fourier Inversion and Dual Complementary 4-Tuple -/

section DualQuadruple

private lemma realDft_stdAddCharVec_realDftRe_of_even {p d : ℕ} [NeZero p]
    {f : (Fin d → ZMod p) → ℝ} (heven : ∀ x, f (-x) = f x) (x : Fin d → ZMod p) :
    AddChar.realDft (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t))
        (ZMod.stdAddCharVec x) = (((p : ℝ) ^ d * f x : ℝ) : ℂ) := by
  rw [AddChar.realDft_apply]
  have hsum : ∑ t : Fin d → ZMod p,
      (ZMod.stdAddCharVec x) t * ((AddChar.realDftRe f (ZMod.stdAddCharVec t) : ℝ) : ℂ) =
    ∑ γ : AddChar (Fin d → ZMod p) ℂ,
      (AddChar.doubleDualEquiv x) γ * ((AddChar.realDftRe f γ : ℝ) : ℂ) :=
    Fintype.sum_equiv (ZMod.stdAddCharVecEquiv p d).toEquiv _ _ fun t ↦ by
      dsimp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
      rw [ZMod.stdAddCharVecEquiv_apply, AddChar.coe_doubleDualEquiv, AddChar.doubleDualEmb_apply,
        ZMod.stdAddCharVec_apply, ZMod.stdAddCharVec_apply, dotProduct_comm]
  rw [hsum, ← AddChar.realDft_apply, AddChar.realDft_realDftRe_of_even heven x,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl

/-- Pontryagin-dual symmetry for complementary 4-tuples: normalizing $\widehat{f}$ and $\widehat{h}$
at $0$ produces a complementary 4-tuple
$(\widehat{f}(0)^{-1}\widehat{f},\,\widehat{h}(0)^{-1}\widehat{h},\,\widehat{h}(0)f,\,
\widehat{f}(0)h)$. -/
theorem IsComplementaryQuadruple.dual {p d : ℕ} [NeZero p]
    {f h fHat hHat : (Fin d → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat) :
    IsComplementaryQuadruple ((fHat 0)⁻¹ • fHat) ((hHat 0)⁻¹ • hHat)
      (hHat 0 • f) (fHat 0 • h) := by
  have hf0_pos : 0 < fHat 0 := hq.dft_zero_left_pos
  have hh0_pos : 0 < hHat 0 := hq.symm.dft_zero_left_pos
  have hf0_ne : fHat 0 ≠ 0 := ne_of_gt hf0_pos
  have hh0_ne : hHat 0 ≠ 0 := ne_of_gt hh0_pos
  have hmul : fHat 0 * hHat 0 = (p : ℝ) ^ d := hq.dft_zero_mul_eq
  have hdft_f (x : Fin d → ZMod p) :
      AddChar.realDft ((fHat 0)⁻¹ • fHat) (ZMod.stdAddCharVec x) =
        ((hHat 0 * f x : ℝ) : ℂ) := by
    rw [AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
    conv_lhs => arg 2; rw [hq.dft_left_eq]
    rw [realDft_stdAddCharVec_realDftRe_of_even hq.even_left x, ← hmul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 1; field_simp
  have hdft_h (x : Fin d → ZMod p) :
      AddChar.realDft ((hHat 0)⁻¹ • hHat) (ZMod.stdAddCharVec x) =
        ((fHat 0 * h x : ℝ) : ℂ) := by
    rw [AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
    conv_lhs => arg 2; rw [hq.dft_right_eq]
    rw [realDft_stdAddCharVec_realDftRe_of_even hq.even_right x, ← hmul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 1; field_simp
  have hsupp_smul {c : ℝ} (hc : c ≠ 0) (g : (Fin d → ZMod p) → ℝ) :
      Function.support (c • g) = Function.support g := by ext x; simp [Function.mem_support, hc]
  rw [isComplementaryQuadruple_iff]
  refine ⟨by ext x; rw [Pi.smul_apply, smul_eq_mul, AddChar.realDftRe_apply, hdft_f x,
      Complex.ofReal_re],
    by ext x; rw [Pi.smul_apply, smul_eq_mul, AddChar.realDftRe_apply, hdft_h x,
      Complex.ofReal_re],
    fun x ↦ by rw [hdft_f x, Complex.ofReal_im], fun x ↦ by rw [hdft_h x, Complex.ofReal_im],
    hq.isRayType_dft_left.smul _, hq.isRayType_dft_right.smul _,
    hq.isRayType_left.smul _, hq.isRayType_right.smul _,
    fun t ↦ mul_nonneg (inv_nonneg.mpr hf0_pos.le) (hq.nonneg_dft_left t),
    fun t ↦ mul_nonneg (inv_nonneg.mpr hh0_pos.le) (hq.nonneg_dft_right t),
    by simp [inv_mul_cancel₀ hf0_ne], by simp [inv_mul_cancel₀ hh0_ne], ?_,
    by rw [hsupp_smul (inv_ne_zero hf0_ne), hsupp_smul (inv_ne_zero hh0_ne)]; exact
      hq.support_dft_inter,
    fun x ↦ mul_nonneg hh0_pos.le (hq.nonneg_left x),
    fun x ↦ mul_nonneg hf0_pos.le (hq.nonneg_right x),
    by simpa [hq.apply_zero_left] using hh0_pos,
    by simp [hq.apply_zero_left, hq.apply_zero_right, mul_comm (hHat 0), hmul], ?_,
    by rw [hsupp_smul hh0_ne, hsupp_smul hf0_ne]; exact hq.support_inter⟩
  · rw [AddChar.realConv_smul_left, AddChar.realConv_smul_right, hq.realConv_dft_eq]
    ext t; simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply]; rw [← hmul]; field_simp
  · rw [AddChar.realConv_smul_left, AddChar.realConv_smul_right, hq.realConv_eq]
    ext t; simp [mul_comm (hHat 0), hmul]

end DualQuadruple

/-! ### Greedy Ray-Type Decomposition (`\eqref{decomp}` and `\eqref{decomp1}`) -/

section GreedyDecomposition

private noncomputable def puncSubmoduleFinset {p : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p)) : Finset (Fin 3 → ZMod p) :=
  (W : Set (Fin 3 → ZMod p)).toFinite.toFinset.erase 0

private lemma mem_puncSubmoduleFinset_iff {p : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p)) (x : Fin 3 → ZMod p) :
    x ∈ puncSubmoduleFinset W ↔ x ≠ 0 ∧ x ∈ W := by
  simp [puncSubmoduleFinset]

private lemma puncSubmoduleFinset_nonempty {p : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin 3 → ZMod p)} (hW : 1 ≤ Module.finrank (ZMod p) W) :
    (puncSubmoduleFinset W).Nonempty := by
  obtain ⟨x, hxW, hx0⟩ := exists_ne_zero_mem_of_finrank_pos hW
  exact ⟨x, (mem_puncSubmoduleFinset_iff W x).mpr ⟨hx0, hxW⟩⟩

private lemma greedy_step_le_iff {p : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin 3 → ZMod p)} (hW : 1 ≤ Module.finrank (ZMod p) W)
    {r : (Fin 3 → ZMod p) → ℝ} (hr : ∀ x ≠ 0, 0 ≤ r x) (a' : ℝ) :
    (∀ x ≠ 0, 0 ≤ r x - a' * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 x) ↔
      a' ≤ (puncSubmoduleFinset W).inf' (puncSubmoduleFinset_nonempty hW) r := by
  refine ⟨fun hall ↦ Finset.le_inf' (puncSubmoduleFinset_nonempty hW) _ fun x hx ↦ ?_,
    fun hle x hx0 ↦ ?_⟩
  · rcases (mem_puncSubmoduleFinset_iff W x).mp hx with ⟨hx0, hxW⟩
    have hxW' : x ∈ (W : Set (Fin 3 → ZMod p)) := hxW
    have h0 := hall x hx0
    rw [Set.indicator_of_mem hxW', Pi.one_apply, mul_one] at h0
    linarith
  · by_cases hxW : x ∈ W
    · have hinf : (puncSubmoduleFinset W).inf' (puncSubmoduleFinset_nonempty hW) r ≤ r x :=
        Finset.inf'_le r ((mem_puncSubmoduleFinset_iff W x).mpr ⟨hx0, hxW⟩)
      have hxW' : x ∈ (W : Set (Fin 3 → ZMod p)) := hxW
      rw [Set.indicator_of_mem hxW', Pi.one_apply, mul_one]; linarith
    · have hxW' : x ∉ (W : Set (Fin 3 → ZMod p)) := hxW
      rw [Set.indicator_of_notMem hxW', mul_zero, sub_zero]; exact hr x hx0

private noncomputable def greedyPlaneRun {p n : ℕ} [Fact p.Prime]
    (S : Fin n → Submodule (ZMod p) (Fin 3 → ZMod p))
    (hS : ∀ k : Fin n, S k ∈ planesThree p)
    (r₀ : (Fin 3 → ZMod p) → ℝ) : ℕ → ((Fin 3 → ZMod p) → ℝ) × ℝ
  | 0 => (r₀, 0)
  | k + 1 =>
    let prev := (greedyPlaneRun S hS r₀ k).1
    if hk : k < n then
      have hfin : 1 ≤ Module.finrank (ZMod p) (S ⟨k, hk⟩) := by
        rw [(mem_planesThree_iff _).mp (hS ⟨k, hk⟩)]; omega
      let ck := (puncSubmoduleFinset (S ⟨k, hk⟩)).inf' (puncSubmoduleFinset_nonempty hfin) prev
      (prev - ck • Set.indicator (S ⟨k, hk⟩ : Set (Fin 3 → ZMod p)) 1, ck)
    else
      (prev, 0)

private lemma greedyPlaneRun_props {p n : ℕ} [Fact p.Prime]
    (S : Fin n → Submodule (ZMod p) (Fin 3 → ZMod p))
    (hS : ∀ k : Fin n, S k ∈ planesThree p)
    {r₀ : (Fin 3 → ZMod p) → ℝ} (hr₀_ray : IsRayType r₀) (hr₀_nn : ∀ x ≠ 0, 0 ≤ r₀ x) :
    ∀ k ≤ n,
      let c : Fin n → ℝ := fun j ↦ (greedyPlaneRun S hS r₀ (j.1 + 1)).2
      (greedyPlaneRun S hS r₀ k).1 =
        r₀ - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k),
          c j • Set.indicator (S j : Set (Fin 3 → ZMod p)) 1 ∧
        IsRayType (greedyPlaneRun S hS r₀ k).1 ∧
        (∀ x ≠ 0, 0 ≤ (greedyPlaneRun S hS r₀ k).1 x) := by
  intro k hk
  induction k with
  | zero =>
    dsimp only [greedyPlaneRun]
    have hempty : Finset.univ.filter (fun j : Fin n ↦ j.1 < 0) = ∅ := by ext j; simp
    rw [hempty, Finset.sum_empty, sub_zero]
    exact ⟨rfl, hr₀_ray, hr₀_nn⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨heq, hray, hnn⟩
    have hlt : k < n := hk
    have hfin : 1 ≤ Module.finrank (ZMod p) (S ⟨k, hlt⟩) := by
      rw [(mem_planesThree_iff _).mp (hS ⟨k, hlt⟩)]; omega
    let prev := (greedyPlaneRun S hS r₀ k).1
    let ck := (puncSubmoduleFinset (S ⟨k, hlt⟩)).inf' (puncSubmoduleFinset_nonempty hfin) prev
    have hstep1 : (greedyPlaneRun S hS r₀ (k + 1)).1 =
        prev - ck • Set.indicator (S ⟨k, hlt⟩ : Set (Fin 3 → ZMod p)) 1 := by
      simp [greedyPlaneRun, hlt, prev, ck]
    have hstep2 : (greedyPlaneRun S hS r₀ (k + 1)).2 = ck := by
      simp [greedyPlaneRun, hlt, prev, ck]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < k + 1) =
        insert (⟨k, hlt⟩ : Fin n) (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    refine ⟨?_, hstep1 ▸ hray.sub ((isRayType_indicator_submodule (S ⟨k, hlt⟩)).smul ck),
      fun x hx0 ↦ ?_⟩
    · rw [hstep1, hfilt, Finset.sum_insert (by simp)]
      dsimp only [prev]; rw [heq, hstep2, sub_sub]; congr 1; rw [add_comm]
    · rw [hstep1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (greedy_step_le_iff hfin hnn ck).mpr le_rfl x hx0

private lemma apply_eq_inf_puncSubmoduleFinset_of_isRayType {p : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin 3 → ZMod p)} (hL : L ∈ linesThree p)
    {r : (Fin 3 → ZMod p) → ℝ} (hr : IsRayType r) {x : Fin 3 → ZMod p}
    (hxL : x ∈ L) (hx0 : x ≠ 0) :
    r x = (puncSubmoduleFinset L).inf'
      (puncSubmoduleFinset_nonempty (by rw [(mem_linesThree_iff L).mp hL])) r := by
  have hfin : 1 ≤ Module.finrank (ZMod p) L := by rw [(mem_linesThree_iff L).mp hL]
  obtain ⟨y, hy, hy_eq⟩ := Finset.exists_mem_eq_inf' (puncSubmoduleFinset_nonempty hfin) r
  rcases (mem_puncSubmoduleFinset_iff L y).mp hy with ⟨hy0, hyL⟩
  have hspan : L = Submodule.span (ZMod p) {y} :=
    (span_singleton_eq_of_mem_of_finrank_eq_one ((mem_linesThree_iff L).mp hL) hyL hy0).symm
  obtain ⟨k, hkx⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hxL)
  have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hkx; exact hx0 hkx.symm
  rw [hy_eq, ← hkx, (isRayType_iff r).mp hr k hk0 y]

/-- Maximality condition for a greedy step subtracting `a • 1_W` from `rem` away from `0`. -/
def GreedyStepMax {p : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p))
    (rem : (Fin 3 → ZMod p) → ℝ) (a : ℝ) : Prop :=
  (∀ x ≠ 0, 0 ≤ rem x - a * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 x) ∧
    ∀ a', (∀ x ≠ 0, 0 ≤ rem x - a' * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 x) → a' ≤ a

theorem greedyStepMax_def {p : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p))
    (rem : (Fin 3 → ZMod p) → ℝ) (a : ℝ) :
    GreedyStepMax W rem a =
      ((∀ x ≠ 0, 0 ≤ rem x - a * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 x) ∧
        ∀ a', (∀ x ≠ 0, 0 ≤ rem x - a' * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 x) →
          a' ≤ a) := by rfl

@[simp, grind =]
theorem greedyStepMax_iff {p : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p))
    (rem : (Fin 3 → ZMod p) → ℝ) (a : ℝ) :
    GreedyStepMax W rem a ↔
      (∀ x ≠ 0, 0 ≤ rem x - a * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 x) ∧
        ∀ a', (∀ x ≠ 0, 0 ≤ rem x - a' * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 x) →
          a' ≤ a := by exact Iff.rfl

private lemma greedyStepMax_iff_eq_inf {p : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin 3 → ZMod p)} (hW : 1 ≤ Module.finrank (ZMod p) W)
    {rem : (Fin 3 → ZMod p) → ℝ} (hr : ∀ x ≠ 0, 0 ≤ rem x) (a : ℝ) :
    GreedyStepMax W rem a ↔
      a = (puncSubmoduleFinset W).inf' (puncSubmoduleFinset_nonempty hW) rem :=
  ⟨fun ⟨h1, h2⟩ ↦ le_antisymm ((greedy_step_le_iff hW hr a).mp h1)
    (h2 _ ((greedy_step_le_iff hW hr _).mpr le_rfl)),
    fun ha ↦ ⟨(greedy_step_le_iff hW hr a).mpr ha.le,
      fun a' ha' ↦ ha ▸ (greedy_step_le_iff hW hr a').mp ha'⟩⟩

/-- Unique sequential greedy decomposition (`\eqref{decomp}`) of a ray-type function
$f \colon (\mathbb{Z}/p\mathbb{Z})^3 \to \mathbb{R}$ nonnegative away from $0$, given fixed
enumerations of the $p^2 + p + 1$ planes and $p^2 + p + 1$ lines through the origin. -/
theorem rayType_greedy_decomp_unique {p n mL : ℕ} [Fact p.Prime]
    (eP : Fin n ≃ {S : Submodule (ZMod p) (Fin 3 → ZMod p) // S ∈ planesThree p})
    (eL : Fin mL ≃ {L : Submodule (ZMod p) (Fin 3 → ZMod p) // L ∈ linesThree p})
    {f : (Fin 3 → ZMod p) → ℝ} (hf_ray : IsRayType f) (hf_nn : ∀ x ≠ 0, 0 ≤ f x) :
    ∃! q : ℝ × (Fin n → ℝ) × (Fin mL → ℝ) × ℝ,
      let w := q.1; let c := q.2.1; let d := q.2.2.1; let m := q.2.2.2
      GreedyStepMax ⊤ f w ∧
      (∀ k : Fin n, GreedyStepMax (eP k).1
        (fun x ↦ f x - w - ∑ j ∈ Finset.univ.filter (· < k),
          c j * Set.indicator ((eP j).1 : Set (Fin 3 → ZMod p)) 1 x) (c k)) ∧
      (∀ i : Fin mL, GreedyStepMax (eL i).1
        (fun x ↦ f x - w -
          (∑ j : Fin n, c j * Set.indicator ((eP j).1 : Set (Fin 3 → ZMod p)) 1 x) -
          ∑ r ∈ Finset.univ.filter (· < i),
            d r * Set.indicator ((eL r).1 : Set (Fin 3 → ZMod p)) 1 x) (d i)) ∧
      f = w • 1 +
        (∑ k : Fin n, c k • Set.indicator ((eP k).1 : Set (Fin 3 → ZMod p)) 1) +
        (∑ i : Fin mL, d i • Set.indicator ((eL i).1 : Set (Fin 3 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
  have htop_fin : 1 ≤ Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 3 → ZMod p)) := by
    rw [finrank_top, finrank_zmod_vec]; omega
  let w₀ : ℝ := (puncSubmoduleFinset ⊤).inf' (puncSubmoduleFinset_nonempty htop_fin) f
  have hw₀_max : GreedyStepMax ⊤ f w₀ := (greedyStepMax_iff_eq_inf htop_fin hf_nn w₀).mpr rfl
  let r₀ : (Fin 3 → ZMod p) → ℝ := f - w₀ • 1
  have hr₀_ray : IsRayType r₀ := hf_ray.sub ((isRayType_const 1).smul w₀)
  have hr₀_nn : ∀ x ≠ 0, 0 ≤ r₀ x := by simpa [r₀, Submodule.top_coe] using hw₀_max.1
  let S : Fin n → Submodule (ZMod p) (Fin 3 → ZMod p) := fun k ↦ (eP k).1
  have hS : ∀ k : Fin n, S k ∈ planesThree p := fun k ↦ (eP k).2
  let c₀ : Fin n → ℝ := fun k ↦ (greedyPlaneRun S hS r₀ (k.1 + 1)).2
  have hc₀_max (k : Fin n) : GreedyStepMax (S k)
      (fun x ↦ f x - w₀ - ∑ j ∈ Finset.univ.filter (· < k),
        c₀ j * Set.indicator (S j : Set (Fin 3 → ZMod p)) 1 x) (c₀ k) := by
    rcases greedyPlaneRun_props S hS hr₀_ray hr₀_nn k.1 k.2.le with ⟨heq, _, hnn_k⟩
    have hfin_k : 1 ≤ Module.finrank (ZMod p) (S k) := by
      rw [(mem_planesThree_iff _).mp (hS k)]; omega
    have hrem_eq : (fun x ↦ f x - w₀ - ∑ j ∈ Finset.univ.filter (· < k),
        c₀ j * Set.indicator (S j : Set (Fin 3 → ZMod p)) 1 x) =
        (greedyPlaneRun S hS r₀ k.1).1 := by
      ext x
      have hfilt_eq : Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1) =
          Finset.univ.filter (· < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [heq, hfilt_eq]; simp [r₀, c₀, Finset.sum_apply]
    rw [hrem_eq, greedyStepMax_iff_eq_inf hfin_k hnn_k]; dsimp only [c₀]; simp [greedyPlaneRun, k.2]
  rcases greedyPlaneRun_props S hS hr₀_ray hr₀_nn n le_rfl with ⟨hrn_eq, hrn_ray, hrn_nn⟩
  let rn := (greedyPlaneRun S hS r₀ n).1
  have hrn_pt (x : Fin 3 → ZMod p) :
      f x - w₀ - ∑ j : Fin n, c₀ j * Set.indicator (S j : Set (Fin 3 → ZMod p)) 1 x = rn x := by
    dsimp only [rn]; rw [hrn_eq, Finset.filter_true_of_mem fun j _ ↦ j.2]
    simp [r₀, c₀, Finset.sum_apply]
  let L : Fin mL → Submodule (ZMod p) (Fin 3 → ZMod p) := fun i ↦ (eL i).1
  have hL : ∀ i : Fin mL, L i ∈ linesThree p := fun i ↦ (eL i).2
  let d₀ : Fin mL → ℝ := fun i ↦ (puncSubmoduleFinset (L i)).inf'
    (puncSubmoduleFinset_nonempty (by rw [(mem_linesThree_iff _).mp (hL i)])) rn
  have hrn_apply_line (i : Fin mL) {x : Fin 3 → ZMod p} (hxL : x ∈ L i) (hx0 : x ≠ 0) :
      rn x = d₀ i := apply_eq_inf_puncSubmoduleFinset_of_isRayType (hL i) hrn_ray hxL hx0
  have hline_uniq {i₁ i₂ : Fin mL} {x : Fin 3 → ZMod p}
      (hx₁ : x ∈ L i₁) (hx₂ : x ∈ L i₂) (hx0 : x ≠ 0) : i₁ = i₂ :=
    eL.injective (Subtype.ext (eq_of_mem_linesThree_of_mem (hL i₁) (hL i₂) hx₁ hx₂ hx0))
  have hsum_lines_subset (s : Finset (Fin mL)) {i₀ : Fin mL} {x : Fin 3 → ZMod p}
      (hx_i₀ : x ∈ L i₀) (hx0 : x ≠ 0) :
      ∑ r ∈ s, d₀ r * Set.indicator (L r : Set (Fin 3 → ZMod p)) 1 x =
        if i₀ ∈ s then d₀ i₀ else 0 := by
    have hnot_eq {r : Fin mL} (hne : r ≠ i₀) :
        d₀ r * Set.indicator (L r : Set (Fin 3 → ZMod p)) 1 x = 0 := by
      have hnot : x ∉ (L r : Set (Fin 3 → ZMod p)) := fun hxr ↦ hne (hline_uniq hxr hx_i₀ hx0)
      rw [Set.indicator_of_notMem hnot, mul_zero]
    by_cases hi₀ : i₀ ∈ s
    · simp only [hi₀, ↓reduceIte]
      rw [Finset.sum_eq_single i₀ (fun r _ hne ↦ hnot_eq hne) (fun h ↦ absurd hi₀ h),
        Set.indicator_of_mem (show x ∈ (L i₀ : Set (Fin 3 → ZMod p)) from hx_i₀),
        Pi.one_apply, mul_one]
    · simp only [hi₀, ↓reduceIte]
      exact Finset.sum_eq_zero fun r hr ↦ hnot_eq fun h ↦ hi₀ (h ▸ hr)
  have hx_line_idx {x : Fin 3 → ZMod p} (hx0 : x ≠ 0) : ∃ i₀ : Fin mL, x ∈ L i₀ := by
    refine ⟨eL.symm ⟨Submodule.span (ZMod p) {x},
      (mem_linesThree_iff _).mpr (Submodule.finrank_span_singleton hx0)⟩, ?_⟩
    dsimp only [L]; rw [Equiv.apply_symm_apply]; exact Submodule.mem_span_singleton_self x
  have hsum_lines_apply {x : Fin 3 → ZMod p} (hx0 : x ≠ 0) :
      ∑ i : Fin mL, d₀ i * Set.indicator (L i : Set (Fin 3 → ZMod p)) 1 x = rn x := by
    obtain ⟨i₀, hx_i₀⟩ := hx_line_idx hx0
    rw [hsum_lines_subset Finset.univ hx_i₀ hx0]; simp [(hrn_apply_line i₀ hx_i₀ hx0).symm]
  have hd₀_max (i : Fin mL) : GreedyStepMax (L i)
      (fun x ↦ f x - w₀ -
        (∑ j : Fin n, c₀ j * Set.indicator (S j : Set (Fin 3 → ZMod p)) 1 x) -
        ∑ r ∈ Finset.univ.filter (· < i),
          d₀ r * Set.indicator (L r : Set (Fin 3 → ZMod p)) 1 x) (d₀ i) := by
    obtain ⟨v₀, hv₀_mem⟩ := puncSubmoduleFinset_nonempty
      (W := L i) (by rw [(mem_linesThree_iff _).mp (hL i)])
    rcases (mem_puncSubmoduleFinset_iff (L i) v₀).mp hv₀_mem with ⟨hv₀_ne, hv₀_L⟩
    have hnot_lt : i ∉ Finset.univ.filter (· < i) := by simp
    refine ⟨fun x hx0 ↦ ?_, fun d' hall ↦ ?_⟩
    · dsimp only; rw [hrn_pt x]
      by_cases hxi : x ∈ L i
      · rw [hsum_lines_subset _ hxi hx0, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt),
          sub_zero, Set.indicator_of_mem (show x ∈ (L i : Set _) from hxi), Pi.one_apply,
          mul_one, hrn_apply_line i hxi hx0, sub_self]
      · rw [Set.indicator_of_notMem (show x ∉ (L i : Set _) from hxi), mul_zero, sub_zero]
        obtain ⟨i₀, hx_i₀⟩ := hx_line_idx hx0
        rw [hsum_lines_subset _ hx_i₀ hx0]
        split_ifs
        · rw [hrn_apply_line i₀ hx_i₀ hx0, sub_self]
        · rw [sub_zero]; exact hrn_nn x hx0
    · have h0 := hall v₀ hv₀_ne; dsimp only at h0
      rw [hrn_pt v₀, hrn_apply_line i hv₀_L hv₀_ne, hsum_lines_subset _ hv₀_L hv₀_ne,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_lt), sub_zero,
        Set.indicator_of_mem (show v₀ ∈ (L i : Set _) from hv₀_L), Pi.one_apply, mul_one] at h0
      linarith
  let m₀ : ℝ := f 0 - w₀ - (∑ k : Fin n, c₀ k) - (∑ i : Fin mL, d₀ i)
  have hf_eq : f = w₀ • 1 +
      (∑ k : Fin n, c₀ k • Set.indicator (S k : Set (Fin 3 → ZMod p)) 1) +
      (∑ i : Fin mL, d₀ i • Set.indicator (L i : Set (Fin 3 → ZMod p)) 1) +
      m₀ • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
    ext x; by_cases hx0 : x = 0
    · subst hx0
      have h0_mem {W : Submodule (ZMod p) (Fin 3 → ZMod p)} (a : ℝ) :
          a * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 0 = a := by
        rw [Set.indicator_of_mem (show (0 : Fin 3 → ZMod p) ∈ (W : Set _) from W.zero_mem),
          Pi.one_apply, mul_one]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
        Finset.sum_apply, Set.mem_singleton_iff, Set.indicator_of_mem]
      rw [Finset.sum_congr rfl fun k _ ↦ h0_mem (c₀ k),
        Finset.sum_congr rfl fun i _ ↦ h0_mem (d₀ i)]
      dsimp only [m₀]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Finset.sum_apply]
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0), mul_zero, add_zero,
        hsum_lines_apply hx0, ← hrn_pt x]; ring
  refine ⟨(w₀, c₀, d₀, m₀), ⟨hw₀_max, hc₀_max, hd₀_max, hf_eq⟩, ?_⟩
  rintro ⟨w₁, c₁, d₁, m₁⟩ ⟨hw₁, hc₁, hd₁, hf₁⟩
  have hw_eq : w₁ = w₀ := le_antisymm (hw₀_max.2 w₁ hw₁.1) (hw₁.2 w₀ hw₀_max.1)
  subst hw_eq
  have hc_eq : c₁ = c₀ := by
    ext k; induction k using Fin.strong_induction_on with
    | h k ih =>
      have hc₁' : GreedyStepMax (S k)
          (fun x ↦ f x - w₀ - ∑ j ∈ Finset.univ.filter (· < k),
            c₁ j * Set.indicator ((eP j).1 : Set (Fin 3 → ZMod p)) 1 x) (c₁ k) := hc₁ k
      have hfun : (fun x ↦ f x - w₀ - ∑ j ∈ Finset.univ.filter (· < k),
            c₁ j * Set.indicator ((eP j).1 : Set (Fin 3 → ZMod p)) 1 x) =
          (fun x ↦ f x - w₀ - ∑ j ∈ Finset.univ.filter (· < k),
            c₀ j * Set.indicator (S j : Set (Fin 3 → ZMod p)) 1 x) :=
        funext fun x ↦ by
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [ih j (Finset.mem_filter.mp hj).2]
      rw [hfun] at hc₁'
      exact le_antisymm ((hc₀_max k).2 (c₁ k) hc₁'.1) (hc₁'.2 (c₀ k) (hc₀_max k).1)
  subst hc_eq
  have hd_eq : d₁ = d₀ := by
    ext i; induction i using Fin.strong_induction_on with
    | h i ih =>
      have hd₁' : GreedyStepMax (L i)
          (fun x ↦ f x - w₀ -
            (∑ j : Fin n, c₀ j * Set.indicator ((eP j).1 : Set (Fin 3 → ZMod p)) 1 x) -
            ∑ r ∈ Finset.univ.filter (· < i),
              d₁ r * Set.indicator ((eL r).1 : Set (Fin 3 → ZMod p)) 1 x) (d₁ i) := hd₁ i
      have hfun : (fun x ↦ f x - w₀ -
            (∑ j : Fin n, c₀ j * Set.indicator ((eP j).1 : Set (Fin 3 → ZMod p)) 1 x) -
            ∑ r ∈ Finset.univ.filter (· < i),
              d₁ r * Set.indicator ((eL r).1 : Set (Fin 3 → ZMod p)) 1 x) =
          (fun x ↦ f x - w₀ -
            (∑ j : Fin n, c₀ j * Set.indicator (S j : Set (Fin 3 → ZMod p)) 1 x) -
            ∑ r ∈ Finset.univ.filter (· < i),
              d₀ r * Set.indicator (L r : Set (Fin 3 → ZMod p)) 1 x) :=
        funext fun x ↦ by
          congr 1
          exact Finset.sum_congr rfl fun r hr ↦ by
            rw [ih r (Finset.mem_filter.mp hr).2]
      rw [hfun] at hd₁'
      exact le_antisymm ((hd₀_max i).2 (d₁ i) hd₁'.1) (hd₁'.2 (d₀ i) (hd₀_max i).1)
  subst hd_eq
  have h0 := congrFun (hf₁.symm.trans hf_eq) 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_singleton_iff,
    Set.indicator_of_mem, Pi.one_apply, mul_one] at h0
  rw [(by linarith : m₁ = m₀)]

private lemma fin_prefix_nonneg {m : ℕ} (base : ℝ) (term : Fin m → ℝ) (hbase : 0 ≤ base)
    (hstep : ∀ k : Fin m, (0 ≤ base - ∑ j ∈ Finset.univ.filter (· < k), term j) →
      0 ≤ base - ∑ j ∈ Finset.univ.filter (· < k), term j - term k) :
    (∀ k : Fin m, 0 ≤ base - ∑ j ∈ Finset.univ.filter (· < k), term j) ∧
      0 ≤ base - ∑ j : Fin m, term j := by
  have hall : ∀ k : Fin m, 0 ≤ base - ∑ j ∈ Finset.univ.filter (· < k), term j := by
    intro k; induction k using Fin.strong_induction_on with
    | h k ih =>
      rcases eq_or_ne k.1 0 with hk0 | hk0
      · have hemp : Finset.univ.filter (· < k) = ∅ := by
          ext j; simp [Fin.lt_def, hk0]
        rw [hemp, Finset.sum_empty, sub_zero]; exact hbase
      · let prev : Fin m := ⟨k.1 - 1, by omega⟩
        have hfilt : Finset.univ.filter (· < k) = insert prev (Finset.univ.filter (· < prev)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.lt_def, Fin.ext_iff, prev]; omega
        rw [hfilt, Finset.sum_insert (by simp [prev]), ← sub_sub, sub_right_comm]
        exact hstep prev (ih prev (Fin.lt_def.mpr (by dsimp [prev]; omega)))
  refine ⟨hall, ?_⟩
  rcases m with _ | m
  · simp [hbase]
  · let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hfilt : Finset.univ = insert last (Finset.univ.filter (· < last)) := by
      ext ⟨jv, hj⟩; simp [Fin.lt_def, Fin.ext_iff, last]; omega
    rw [hfilt, Finset.sum_insert (by simp [last]), ← sub_sub, sub_right_comm]
    exact hstep last (hall last)

/-- Normalized plane-and-line decomposition (`\eqref{decomp}`) over `planesThree p` and
`linesThree p` for any nonnegative ray-type function $f \colon (\mathbb{Z}/p\mathbb{Z})^3 \to
\mathbb{R}$. -/
theorem rayType_decomp {p : ℕ} [Fact p.Prime] {f : (Fin 3 → ZMod p) → ℝ}
    (hf_ray : IsRayType f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∃ (w : ℝ) (c d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ) (m : ℝ),
      0 ≤ w ∧ (∀ S ∈ planesThree p, 0 ≤ c S) ∧ (∀ L ∈ linesThree p, 0 ≤ d L) ∧
      (w = 0 ↔ ∃ x ≠ 0, f x = 0) ∧
      f = w • 1 +
        (∑ S ∈ planesThree p, c S • Set.indicator (S : Set (Fin 3 → ZMod p)) 1) +
        (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
  classical
  let eP := (Fintype.equivFin {S : Submodule (ZMod p) (Fin 3 → ZMod p) // S ∈ planesThree p}).symm
  let eL := (Fintype.equivFin {L : Submodule (ZMod p) (Fin 3 → ZMod p) // L ∈ linesThree p}).symm
  obtain ⟨⟨w, c₀, d₀, m⟩, ⟨hw_max, hc_max, hd_max, hf_eq⟩, _⟩ :=
    rayType_greedy_decomp_unique eP eL hf_ray (fun x _ ↦ hf_nn x)
  have htop_fin : 1 ≤ Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 3 → ZMod p)) := by
    rw [finrank_top, finrank_zmod_vec]; omega
  have hw_eq : w = (puncSubmoduleFinset ⊤).inf' (puncSubmoduleFinset_nonempty htop_fin) f :=
    (greedyStepMax_iff_eq_inf htop_fin (fun x _ ↦ hf_nn x) w).mp hw_max
  have hw_nn : 0 ≤ w :=
    hw_eq ▸ Finset.le_inf' (puncSubmoduleFinset_nonempty htop_fin) _ fun x _ ↦ hf_nn x
  have hw_zero_iff : w = 0 ↔ ∃ x ≠ 0, f x = 0 := by
    refine ⟨fun hw0 ↦ ?_, fun ⟨x, hx0, hfx⟩ ↦ ?_⟩
    · obtain ⟨x, hx, hx_eq⟩ := Finset.exists_mem_eq_inf' (puncSubmoduleFinset_nonempty htop_fin) f
      exact ⟨x, ((mem_puncSubmoduleFinset_iff ⊤ x).mp hx).1, by linarith⟩
    · linarith [hw_eq ▸ Finset.inf'_le f ((mem_puncSubmoduleFinset_iff ⊤ x).mpr ⟨hx0, trivial⟩)]
  have hP_nn (x : Fin 3 → ZMod p) (hx0 : x ≠ 0) :=
    fin_prefix_nonneg (f x - w)
      (fun j ↦ c₀ j * Set.indicator ((eP j).1 : Set (Fin 3 → ZMod p)) 1 x)
      (by simpa [Submodule.top_coe] using hw_max.1 x hx0) (fun k _ ↦ (hc_max k).1 x hx0)
  have hc₀_nn : ∀ k, 0 ≤ c₀ k := fun k ↦
    (hc_max k).2 0 fun x hx0 ↦ by rw [zero_mul, sub_zero]; exact (hP_nn x hx0).1 k
  have hL_nn (x : Fin 3 → ZMod p) (hx0 : x ≠ 0) :=
    fin_prefix_nonneg (f x - w - ∑ j, c₀ j * Set.indicator ((eP j).1 : Set (Fin 3 → ZMod p)) 1 x)
      (fun r ↦ d₀ r * Set.indicator ((eL r).1 : Set (Fin 3 → ZMod p)) 1 x)
      (hP_nn x hx0).2 (fun i _ ↦ (hd_max i).1 x hx0)
  have hd₀_nn : ∀ i, 0 ≤ d₀ i := fun i ↦
    (hd_max i).2 0 fun x hx0 ↦ by rw [zero_mul, sub_zero]; exact (hL_nn x hx0).1 i
  let c : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ := fun S ↦
    if hS : S ∈ planesThree p then c₀ (eP.symm ⟨S, hS⟩) else 0
  let d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ := fun L ↦
    if hL : L ∈ linesThree p then d₀ (eL.symm ⟨L, hL⟩) else 0
  have hsumP : ∑ S ∈ planesThree p,
      c S • Set.indicator (S : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) =
      ∑ k, c₀ k • Set.indicator ((eP k).1 : Set (Fin 3 → ZMod p)) 1 := by
    rw [← Finset.sum_coe_sort (planesThree p)]
    refine (Fintype.sum_equiv eP _ _ fun k ↦ ?_).symm
    simp only [c, (eP k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hsumL : ∑ L ∈ linesThree p,
      d L • Set.indicator (L : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) =
      ∑ i, d₀ i • Set.indicator ((eL i).1 : Set (Fin 3 → ZMod p)) 1 := by
    rw [← Finset.sum_coe_sort (linesThree p)]
    refine (Fintype.sum_equiv eL _ _ fun i ↦ ?_).symm
    simp only [d, (eL i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  exact ⟨w, c, d, m, hw_nn, fun S hS ↦ by dsimp only [c]; simp [hS, hc₀_nn],
    fun L hL ↦ by dsimp only [d]; simp [hL, hd₀_nn], hw_zero_iff, by rw [hsumP, hsumL]; exact hf_eq⟩

private lemma realDftRe_sum {G ι : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset ι) (F : ι → G → ℝ) (γ : AddChar G ℂ) :
    AddChar.realDftRe (∑ i ∈ s, F i) γ = ∑ i ∈ s, AddChar.realDftRe (F i) γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddChar.realDftRe_add, Pi.add_apply, ih]

private lemma realDftRe_indicator_submodule_stdAddCharVec {p d : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin d → ZMod p)) (t : Fin d → ZMod p) :
    AddChar.realDftRe (Set.indicator (W : Set (Fin d → ZMod p)) 1) (ZMod.stdAddCharVec t) =
      @ite ℝ (t ∈ W.dotOrthogonal) (Classical.propDecidable _) (Nat.card W : ℝ) 0 := by
  rw [AddChar.realDftRe_apply, AddChar.realDft_indicator_submodule_stdAddCharVec]
  by_cases ht : t ∈ W.dotOrthogonal <;> simp [ht]

/-- Real DFT formula for a plane-and-line decomposition (`\eqref{decomp}`). -/
theorem realDftRe_rayType_decomp {p : ℕ} [Fact p.Prime]
    {f : (Fin 3 → ZMod p) → ℝ} {w m : ℝ} {c d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ}
    (hf : f = w • 1 +
      (∑ S ∈ planesThree p, c S • Set.indicator (S : Set (Fin 3 → ZMod p)) 1) +
      (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1)
    (t : Fin 3 → ZMod p) :
    AddChar.realDftRe f (ZMod.stdAddCharVec t) =
      (if t = 0 then (p : ℝ) ^ 3 * w else 0) +
      (∑ S ∈ planesThree p,
        @ite ℝ (t ∈ S.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) ^ 2 * c S) 0) +
      (∑ L ∈ linesThree p,
        @ite ℝ (t ∈ L.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) * d L) 0) + m := by
  rw [hf]
  simp only [AddChar.realDftRe_add, AddChar.realDftRe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, realDftRe_sum]
  have hw_dft : w * AddChar.realDftRe (1 : (Fin 3 → ZMod p) → ℝ) (ZMod.stdAddCharVec t) =
      if t = 0 then (p : ℝ) ^ 3 * w else 0 := by
    rw [AddChar.realDftRe_apply, AddChar.realDft_const_one]
    by_cases ht : t = 0
    · subst ht; rw [ZMod.stdAddCharVec_zero]; simp only [↓reduceIte, Complex.natCast_re]
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, mul_comm]
    · have hχ : ZMod.stdAddCharVec t ≠ 0 := fun h0 ↦ ht (ZMod.stdAddCharVec_injective
        (h0.trans ZMod.stdAddCharVec_zero.symm))
      simp [ht, hχ]
  have hS_dft : ∀ S ∈ planesThree p,
      c S * AddChar.realDftRe (Set.indicator (S : Set (Fin 3 → ZMod p)) 1) (ZMod.stdAddCharVec t) =
        @ite ℝ (t ∈ S.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) ^ 2 * c S) 0 :=
    fun S hS ↦ by
      rw [realDftRe_indicator_submodule_stdAddCharVec, Submodule.card_submodule_eq_pow_finrank,
        (mem_planesThree_iff S).mp hS]
      by_cases ht : t ∈ S.dotOrthogonal <;> simp [ht, mul_comm]
  have hL_dft : ∀ L ∈ linesThree p,
      d L * AddChar.realDftRe (Set.indicator (L : Set (Fin 3 → ZMod p)) 1) (ZMod.stdAddCharVec t) =
        @ite ℝ (t ∈ L.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) * d L) 0 :=
    fun L hL ↦ by
      rw [realDftRe_indicator_submodule_stdAddCharVec, Submodule.card_submodule_eq_pow_finrank,
        (mem_linesThree_iff L).mp hL, pow_one]
      by_cases ht : t ∈ L.dotOrthogonal <;> simp [ht, mul_comm]
  have hm_dft : m * AddChar.realDftRe (Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1)
      (ZMod.stdAddCharVec t) = m := by
    rw [AddChar.realDftRe_apply, AddChar.realDft_delta_zero]; simp
  rw [hw_dft, Finset.sum_congr rfl hS_dft, Finset.sum_congr rfl hL_dft, hm_dft]

private lemma exists_ne_zero_eq_zero_of_support_ne_univ {G : Type*} [Zero G] {g : G → ℝ}
    (hg0 : g 0 ≠ 0) (huniv : Function.support g ≠ Set.univ) : ∃ x ≠ 0, g x = 0 := by
  classical
  by_contra hall; push Not at hall
  exact huniv (Set.eq_univ_iff_forall.mpr fun x ↦ if hx : x = 0 then hx ▸ hg0 else hall x hx)

/-- Reduced plane-and-line decomposition (`\eqref{decomp1}`) when neither $f$ nor $\widehat{f}$ is
supported on the whole space: $w = 0$ and $m \le 0$. -/
theorem rayType_decomp_of_support_ne_univ {p : ℕ} [Fact p.Prime]
    {f : (Fin 3 → ZMod p) → ℝ} (hf_ray : IsRayType f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf0 : 0 < f 0) (hf_univ : Function.support f ≠ Set.univ)
    (hfHat_univ :
      Function.support (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)) ≠ Set.univ) :
    ∃ (c d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ) (m : ℝ),
      (∀ S ∈ planesThree p, 0 ≤ c S) ∧ (∀ L ∈ linesThree p, 0 ≤ d L) ∧ m ≤ 0 ∧
      f = (∑ S ∈ planesThree p, c S • Set.indicator (S : Set (Fin 3 → ZMod p)) 1) +
        (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
  obtain ⟨w, c, d, m, _, hc_nn, hd_nn, hw_iff, hf_eq⟩ := rayType_decomp hf_ray hf_nn
  have hw0 : w = 0 := hw_iff.mpr (exists_ne_zero_eq_zero_of_support_ne_univ (ne_of_gt hf0) hf_univ)
  have hdft0_pos : 0 < AddChar.realDftRe f (ZMod.stdAddCharVec 0) := by
    rw [ZMod.stdAddCharVec_zero, AddChar.realDftRe_apply_zero_char]
    linarith [Finset.single_le_sum (fun x _ ↦ hf_nn x) (Finset.mem_univ 0)]
  obtain ⟨t₀, ht₀_ne, ht₀_eq⟩ :=
    exists_ne_zero_eq_zero_of_support_ne_univ (ne_of_gt hdft0_pos) hfHat_univ
  have hdft_t₀ := realDftRe_rayType_decomp hf_eq t₀
  simp only [ht₀_eq, ht₀_ne, ↓reduceIte, zero_add] at hdft_t₀
  have hS_sum_nn : 0 ≤ ∑ S ∈ planesThree p,
      @ite ℝ (t₀ ∈ S.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) ^ 2 * c S) 0 :=
    Finset.sum_nonneg fun S hS ↦ by
      by_cases ht : t₀ ∈ S.dotOrthogonal <;> simp [ht, mul_nonneg (sq_nonneg _) (hc_nn S hS)]
  have hL_sum_nn : 0 ≤ ∑ L ∈ linesThree p,
      @ite ℝ (t₀ ∈ L.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) * d L) 0 :=
    Finset.sum_nonneg fun L hL ↦ by
      by_cases ht : t₀ ∈ L.dotOrthogonal <;>
        simp [ht, mul_nonneg (Nat.cast_nonneg p) (hd_nn L hL)]
  exact ⟨c, d, m, hc_nn, hd_nn, by linarith, by simpa [hw0] using hf_eq⟩

end GreedyDecomposition

end Papers.arxiv_2212_05513

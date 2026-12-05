module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Data.Fintype.CardEmbedding
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.TensorNorms

import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Postselected Inflation Definitions and Finite Linear-Program Equivalence

Formalizes the $m$-fold independent product `powPMF` via `PMF.pi`, the distinctness postselection
distribution `uniformDistinctPMF` via `PMF.filter`, deterministic inflation strategies
`DetInflationStrategy`, the general postselected inflation set `postselectedInflationSet`
($\mathcal{I}((\mathcal{N}_c), n, m)$), the finite linear-program characterization
`postselectedInflationLPSet`, and the canonical unit-interval discretization map used to embed
finite-alphabet deterministic strategies into continuous-source strategies.

## Main declarations

- `Papers.arxiv_2202_04103.powPMF`: $m$-fold i.i.d. tensor powers of `PMF`s via `PMF.pi`.
- `Papers.arxiv_2202_04103.uniformDistinctPMF`: uniform distribution on $n$ symbols postselected
  to pairwise distinctness (`Equiv` with `ι ↪ Fin n`) via `PMF.filter`.
- `Papers.arxiv_2202_04103.DetInflationStrategy`,
  `Papers.arxiv_2202_04103.card_detInflationStrategy`: deterministic strategy profiles and their
  exact cardinality $\prod_k |\mathrm{Out}_k|^{n^{\mathrm{in}_k}}$.
- `Papers.arxiv_2202_04103.postselectedInflationSet`: general measurable-`Λ` postselected
  inflation set $\mathcal{I}((\mathcal{N}_c)_{c=1}^C, n, m)$.
- `Papers.arxiv_2202_04103.postselectedInflationLPSet`,
  `Papers.arxiv_2202_04103.postselectedInflationSet_eq_LP`: equivalence with the finite linear
  program over `PMF (DetInflationStrategy M Out n)`.
- `Papers.arxiv_2202_04103.discretizeUnitInterval`,
  `Papers.arxiv_2202_04103.multiNetworkPMF_liftDetStrategy`: exact simulation of discrete
  $U_n$ sources from `[0, 1]` Lebesgue sources.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- Section 3.3 & Section 5.2:
  `uniformDistinctPMF`.
- : `postselectedInflationSet`.
- Section 5.2: `DetInflationStrategy`,
  `card_detInflationStrategy`, `postselectedInflationLPSet`, `postselectedInflationSet_eq_LP`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

universe u

section ProductPMF

private noncomputable def piRestrictEquiv {κ ι : Type*} {α : ι → Type*} (e : κ ↪ ι) :
    (∀ i : ι, α i) ≃ (∀ j : κ, α (e j)) × (∀ r : {i : ι // i ∉ Set.range e}, α r.1) :=
  { toFun := fun x ↦ (fun j ↦ x (e j), fun r ↦ x r.1)
    invFun := fun yz i ↦
      let _ := Classical.propDecidable
      if hi : i ∈ Set.range e then
        cast (congrArg α (Classical.choose_spec hi)) (yz.1 (Classical.choose hi))
      else
        yz.2 ⟨i, hi⟩
    left_inv := fun x ↦ by
      classical
      funext i
      dsimp only
      split_ifs with hi
      · exact cast_eq_iff_heq.mpr (by rw [Classical.choose_spec hi])
      · rfl
    right_inv := fun yz ↦ by
      classical
      rcases yz with ⟨y, z⟩
      ext j
      · dsimp only
        split_ifs with hj
        · have hch : Classical.choose hj = j := e.injective (Classical.choose_spec hj)
          rw [cast_eq_iff_heq, hch]
        · exact (hj ⟨j, rfl⟩).elim
      · dsimp only
        split_ifs with hj
        · exact (j.2 hj).elim
        · rfl }

private lemma pi_map_embedding {κ ι : Type*} [Fintype κ] [Fintype ι] {α : ι → Type*}
    (q : ∀ i, PMF (α i)) (e : κ ↪ ι) :
    (PMF.pi q).map (fun x j ↦ x (e j)) = PMF.pi (fun j ↦ q (e j)) := by
  classical
  ext y
  rw [PMF.map_apply]
  let equiv := piRestrictEquiv (α := α) e
  rw [← equiv.symm.tsum_eq, _root_.tsum_prod']
  trans ∑' p₁ : (∀ j : κ, α (e j)),
      if y = p₁ then
        ∑' p₂ : (∀ r : {i : ι // i ∉ Set.range e}, α r.1), PMF.pi q (equiv.symm (p₁, p₂))
      else 0
  · refine tsum_congr fun p₁ ↦ ?_
    have hfst : ∀ p₂, (fun j ↦ equiv.symm (p₁, p₂) (e j)) = p₁ := fun p₂ ↦
      congrArg Prod.fst (equiv.apply_symm_apply (p₁, p₂))
    simp_rw [hfst]
    by_cases hp : y = p₁
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte, tsum_zero]
  rw [tsum_eq_single y (fun p₁ hp ↦ ite_eq_right (Ne.symm hp)), ite_eq_left rfl]
  have hprod : ∀ p₂ : (∀ r : {i : ι // i ∉ Set.range e}, α r.1),
      PMF.pi q (equiv.symm (y, p₂)) =
        (∏ j : κ, q (e j) (y j)) * ∏ r : {i : ι // i ∉ Set.range e}, q r.1 (p₂ r) := by
    intro p₂
    rw [PMF.pi_apply]
    have hpart :
        (∏ s : {x : ι // x ∈ Set.range e} ⊕ {x : ι // x ∉ Set.range e},
          match s with
          | Sum.inl r => q r.1 (equiv.symm (y, p₂) r.1)
          | Sum.inr r => q r.1 (equiv.symm (y, p₂) r.1)) =
        ∏ i : ι, q i (equiv.symm (y, p₂) i) := by
      refine Fintype.prod_equiv (Equiv.Set.sumCompl (Set.range e)) _ _ fun s ↦ ?_
      cases s <;> rfl
    rw [← hpart, Fintype.prod_sum_type]
    have hfst : ∀ j : κ, equiv.symm (y, p₂) (e j) = y j := fun j ↦
      congrFun (congrArg Prod.fst (equiv.apply_symm_apply (y, p₂))) j
    have hsnd : ∀ r : {i : ι // i ∉ Set.range e}, equiv.symm (y, p₂) r.1 = p₂ r := fun r ↦
      congrFun (congrArg Prod.snd (equiv.apply_symm_apply (y, p₂))) r
    congr 1
    · refine (Fintype.prod_equiv (Equiv.ofInjective e e.injective)
        (fun j : κ ↦ q (e j) (y j))
        (fun r : Set.range e ↦ q r.1 (equiv.symm (y, p₂) r.1)) fun j ↦ ?_).symm
      change q (e j) (y j) = q (e j) (equiv.symm (y, p₂) (e j))
      rw [hfst j]
    · refine Fintype.prod_congr _ _ fun r ↦ ?_
      dsimp only
      rw [hsnd r]
  simp_rw [hprod, ENNReal.tsum_mul_left]
  have hcomp : ∑' p₂ : (∀ r : {i : ι // i ∉ Set.range e}, α r.1),
      ∏ r : {i : ι // i ∉ Set.range e}, q r.1 (p₂ r) = 1 := by
    simpa only [PMF.pi_apply] using
      (PMF.pi (fun r : {i : ι // i ∉ Set.range e} ↦ q r.1)).tsum_coe
  rw [hcomp, mul_one, PMF.pi_apply]

/-- The $m$-fold independent tensor power $p^{\otimes m}$ of a `PMF α`. -/
def powPMF (m : ℕ) {α : Type*} (p : PMF α) : PMF (Fin m → α) :=
  PMF.pi (fun _ : Fin m ↦ p)

/-- Pointwise evaluation of `powPMF`. -/
@[simp, grind =] theorem powPMF_apply (m : ℕ) {α : Type*} (p : PMF α) (x : Fin m → α) :
    powPMF m p x = ∏ i : Fin m, p (x i) := by rfl

/-- Definitional unfolding of `powPMF`. -/
theorem powPMF_def (m : ℕ) {α : Type*} (p : PMF α) :
    powPMF m p = PMF.pi (fun _ : Fin m ↦ p) := by rfl

/-- Real-valued pointwise evaluation of `powPMF`. -/
theorem toReal_powPMF_apply (m : ℕ) {α : Type*} (p : PMF α) (x : Fin m → α) :
    (powPMF m p x).toReal = ∏ i : Fin m, (p (x i)).toReal := by
  rw [powPMF_apply, ENNReal.toReal_prod]

/-- Marginalizing `powPMF m p` onto the first `m' ≤ m` coordinates gives `powPMF m' p`. -/
theorem powPMF_map_castLE {m m' : ℕ} (hm : m' ≤ m) {α : Type*} (p : PMF α) :
    (powPMF m p).map (fun x (i : Fin m') ↦ x (Fin.castLE hm i)) = powPMF m' p :=
  pi_map_embedding (fun _ : Fin m ↦ p) (Fin.castLEEmb hm)

/-- Twofold tensor power `powPMF 2 p` corresponds to `p.prod p` under `(x 0, x 1)`. -/
theorem powPMF_two_map_prod {α : Type*} (p : PMF α) :
    (powPMF 2 p).map (fun x ↦ (x 0, x 1)) = p.prod p := by
  classical
  ext ab
  rw [PMF.map_apply, PMF.prod_apply]
  let f₀ : Fin 2 → α := ![ab.1, ab.2]
  rw [tsum_eq_single f₀]
  · simp [f₀, powPMF_apply, Fin.prod_univ_two]
  · intro x hx
    have hne : ab ≠ (x 0, x 1) := fun h ↦ hx (by
      funext i
      fin_cases i
      · exact (Prod.mk.inj h).1.symm
      · exact (Prod.mk.inj h).2.symm)
    simp [hne]

end ProductPMF

section Postselection

private lemma nonempty_pi_fin_of_pos {ι : Type*} {n : ℕ} (hn : 0 < n) :
    Nonempty (ι → Fin n) :=
  ⟨fun _ ↦ ⟨0, hn⟩⟩

private lemma sum_uniform_injective_eq (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)
    [Nonempty (ι → Fin n)] :
    ∑ u : ι → Fin n,
        ({u : ι → Fin n | Function.Injective u}.indicator (PMF.uniformFintype (ι → Fin n))) u =
      (Nat.descFactorial n (Fintype.card ι) : ℝ≥0∞) *
        (n ^ Fintype.card ι : ℝ≥0∞)⁻¹ := by
  classical
  have hcard : Fintype.card (ι → Fin n) = n ^ Fintype.card ι := by simp
  have hval : ∀ u : ι → Fin n,
      ({u : ι → Fin n | Function.Injective u}.indicator (PMF.uniformFintype (ι → Fin n))) u =
        if Function.Injective u then (n ^ Fintype.card ι : ℝ≥0∞)⁻¹ else 0 := fun u ↦ by
    rw [Set.indicator_apply, PMF.uniformFintype_apply, hcard, Nat.cast_pow]; rfl
  simp_rw [hval]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have heq : Finset.card (Finset.univ.filter (fun u : ι → Fin n ↦ Function.Injective u)) =
      Fintype.card (ι ↪ Fin n) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
        invFun := fun e ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ DFunLike.ext' rfl }
  rw [heq, Fintype.card_embedding_eq, Fintype.card_fin]

private lemma exists_uniform_injective_support (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)
    (hcard : Fintype.card ι ≤ n) [Nonempty (ι → Fin n)] :
    ∃ u ∈ {u : ι → Fin n | Function.Injective u},
      u ∈ (PMF.uniformFintype (ι → Fin n)).support := by
  let e : ι ↪ Fin n := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨(e : ι → Fin n), e.injective, (PMF.mem_support_iff _ (e : ι → Fin n)).mpr ?_⟩
  rw [PMF.uniformFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Uniform distribution over tuples `ι → Fin n` postselected onto pairwise distinct values
(`Function.Injective u`), corresponding to `\gpstensor{|ι|}` applied to i.i.d. `U_n` sources. -/
def uniformDistinctPMF (ι : Type*) [Fintype ι] (n : ℕ) (hcard : Fintype.card ι ≤ n)
    (hn : 0 < n) : PMF (ι → Fin n) :=
  let _ := Classical.decEq ι
  let _ : Nonempty (ι → Fin n) := nonempty_pi_fin_of_pos hn
  (PMF.uniformFintype (ι → Fin n)).filter {u | Function.Injective u}
    (exists_uniform_injective_support ι n hcard)

/-- Pointwise evaluation of `uniformDistinctPMF` (`1 / n^{\underline{|ι|}}` on injective
tuples, `0` otherwise). -/
@[simp, grind =] theorem uniformDistinctPMF_apply (ι : Type*) [Fintype ι] (n : ℕ)
    (hcard : Fintype.card ι ≤ n) (hn : 0 < n) (u : ι → Fin n) :
    uniformDistinctPMF ι n hcard hn u =
      ({u : ι → Fin n | Function.Injective u}).indicator
        (fun _ ↦ (Nat.descFactorial n (Fintype.card ι) : ℝ≥0∞)⁻¹) u := by
  let _ := Classical.decEq ι
  have _ : Nonempty (ι → Fin n) := nonempty_pi_fin_of_pos hn
  unfold uniformDistinctPMF
  rw [PMF.filter_apply, tsum_fintype, sum_uniform_injective_eq ι n]
  by_cases hu : Function.Injective u
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    have hpow_ne : (n ^ Fintype.card ι : ℝ≥0∞) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')
    have hpow_top : (n ^ Fintype.card ι : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
    have hdf : 0 < Nat.descFactorial n (Fintype.card ι) := Nat.descFactorial_pos.mpr hcard
    have hdf_ne : (Nat.descFactorial n (Fintype.card ι) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr hdf.ne'
    have hdf_top : (Nat.descFactorial n (Fintype.card ι) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [PMF.uniformFintype_apply]
    have hcard_fn : Fintype.card (ι → Fin n) = n ^ Fintype.card ι := by simp
    rw [hcard_fn, Nat.cast_pow, ENNReal.mul_inv (Or.inl hdf_ne) (Or.inl hdf_top), inv_inv,
      mul_comm ((Nat.descFactorial n (Fintype.card ι) : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.inv_mul_cancel hpow_ne hpow_top, one_mul]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, zero_mul]

/-- Real-valued pointwise evaluation of `uniformDistinctPMF`. -/
theorem toReal_uniformDistinctPMF_apply (ι : Type*) [Fintype ι] (n : ℕ)
    (hcard : Fintype.card ι ≤ n) (hn : 0 < n) (u : ι → Fin n) :
    (uniformDistinctPMF ι n hcard hn u).toReal =
      ({u : ι → Fin n | Function.Injective u}).indicator
        (fun _ ↦ (Nat.descFactorial n (Fintype.card ι) : ℝ)⁻¹) u := by
  classical
  rw [uniformDistinctPMF_apply]
  by_cases hu : Function.Injective u
  · simp [hu]
  · simp [hu]

/-- `uniformDistinctPMF` equals the pushforward of `PMF.uniformFintype (ι ↪ Fin n)` under
`DFunLike.coe`. -/
theorem uniformDistinctPMF_eq_map_embedding (ι : Type*) [Fintype ι] (n : ℕ)
    (hcard : Fintype.card ι ≤ n) (hn : 0 < n) :
    have : Nonempty (ι ↪ Fin n) :=
      Fintype.card_pos_iff.mp (by
        rw [Fintype.card_embedding_eq, Fintype.card_fin]
        exact Nat.descFactorial_pos.mpr hcard)
    uniformDistinctPMF ι n hcard hn =
      (PMF.uniformFintype (ι ↪ Fin n)).map (fun e : ι ↪ Fin n ↦ (e : ι → Fin n)) := by
  classical
  have : Nonempty (ι ↪ Fin n) :=
    Fintype.card_pos_iff.mp (by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hcard)
  ext u
  rw [uniformDistinctPMF_apply, PMF.map_apply, tsum_fintype]
  have hcard_emb : Fintype.card (ι ↪ Fin n) = Nat.descFactorial n (Fintype.card ι) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  by_cases hu : Function.Injective u
  · rw [Set.indicator_of_mem hu]
    let e₀ : ι ↪ Fin n := ⟨u, hu⟩
    have huniq : ∀ e : ι ↪ Fin n, (u = (e : ι → Fin n)) ↔ e = e₀ := by
      intro e
      constructor
      · intro h; exact DFunLike.ext' h.symm
      · intro h; subst h; rfl
    trans ∑ e : ι ↪ Fin n, (if e = e₀ then (Nat.descFactorial n (Fintype.card ι) : ℝ≥0∞)⁻¹ else 0)
    · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ e₀)).elim]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [PMF.uniformFintype_apply, hcard_emb]
      by_cases h : u = (e : ι → Fin n)
      · have h' : e = e₀ := (huniq e).mp h
        simp [h, h']
      · have h' : e ≠ e₀ := fun hc ↦ h ((huniq e).mpr hc)
        simp [h, h']
  · rw [Set.indicator_of_notMem hu]
    symm
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hne : u ≠ (e : ι → Fin n) := fun h ↦ hu (by rw [h]; exact e.injective)
    split_ifs with hc
    · exact (hne hc).elim
    · rfl

private noncomputable def embeddingFiberEquiv {κ ι : Type*} {n : ℕ} (e' : κ ↪ ι)
    (f₀ : κ ↪ Fin n) :
    {e : ι ↪ Fin n // e'.trans e = f₀} ≃
      ({i : ι // i ∉ Set.range e'} ↪ {y : Fin n // y ∉ Set.range f₀}) :=
  { toFun := fun e ↦
      { toFun := fun i ↦
          ⟨e.1 i.1, fun ⟨k, hk⟩ ↦
            i.2 ⟨k, e.1.injective (by
              have h1 : e.1 (e' k) = f₀ k := DFunLike.congr_fun e.2 k
              exact h1.trans hk)⟩⟩
        inj' := fun i₁ i₂ h ↦ Subtype.ext (e.1.injective (congrArg Subtype.val h)) }
    invFun := fun g ↦
      let _ := Classical.propDecidable
      let toF : ι → Fin n := fun i ↦
        if hi : i ∈ Set.range e' then f₀ (Classical.choose hi) else (g ⟨i, hi⟩).1
      have hinj : Function.Injective toF := by
        intro i₁ i₂ h
        dsimp only [toF] at h
        split_ifs at h with h1 h2 h2
        · have hch := f₀.injective h
          calc i₁ = e' (Classical.choose h1) := (Classical.choose_spec h1).symm
            _ = e' (Classical.choose h2) := congrArg e' hch
            _ = i₂ := Classical.choose_spec h2
        · exact False.elim ((g ⟨i₂, h2⟩).2 ⟨Classical.choose h1, h⟩)
        · exact False.elim ((g ⟨i₁, h1⟩).2 ⟨Classical.choose h2, h.symm⟩)
        · exact congrArg Subtype.val (g.injective (Subtype.ext h))
      let res : ι ↪ Fin n := ⟨toF, hinj⟩
      have hres : e'.trans res = f₀ := Function.Embedding.ext fun k ↦ by
        change toF (e' k) = f₀ k
        dsimp only [toF]
        split_ifs with h
        · exact congrArg f₀ (e'.injective (Classical.choose_spec h))
        · exact (h ⟨k, rfl⟩).elim
      ⟨res, hres⟩
    left_inv := fun e ↦ by
      classical
      refine Subtype.ext (Function.Embedding.ext fun i ↦ ?_)
      change (if hi : i ∈ Set.range e' then f₀ (Classical.choose hi) else e.1 i) = e.1 i
      split_ifs with hi
      · have h1 : e.1 (e' (Classical.choose hi)) = f₀ (Classical.choose hi) :=
          DFunLike.congr_fun e.2 (Classical.choose hi)
        rw [Classical.choose_spec hi] at h1
        exact h1.symm
      · rfl
    right_inv := fun g ↦ by
      classical
      refine Function.Embedding.ext fun ⟨i, hi⟩ ↦ Subtype.ext ?_
      change (if h : i ∈ Set.range e' then f₀ (Classical.choose h) else (g ⟨i, h⟩).1) =
        (g ⟨i, hi⟩).1
      split_ifs
      rfl }

/-- Marginalizing `uniformDistinctPMF` along any embedding `e' : κ ↪ ι` gives
`uniformDistinctPMF κ n` (corresponding to `\psdiffname{k+1}` marginalizing to `\psdiffname{k}`). -/
theorem uniformDistinctPMF_map_embedding {κ ι : Type*} [Fintype κ] [Fintype ι] {n : ℕ}
    (hcard : Fintype.card ι ≤ n) (hn : 0 < n) (e' : κ ↪ ι) :
    (uniformDistinctPMF ι n hcard hn).map (fun u j ↦ u (e' j)) =
      uniformDistinctPMF κ n (le_trans (Fintype.card_le_of_embedding e') hcard) hn := by
  classical
  have hcard_k : Fintype.card κ ≤ n := le_trans (Fintype.card_le_of_embedding e') hcard
  have hne_i : Nonempty (ι ↪ Fin n) :=
    Fintype.card_pos_iff.mp (by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hcard)
  have hne_k : Nonempty (κ ↪ Fin n) :=
    Fintype.card_pos_iff.mp (by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hcard_k)
  rw [uniformDistinctPMF_eq_map_embedding ι n hcard hn,
    uniformDistinctPMF_eq_map_embedding κ n hcard_k hn, PMF.map_comp]
  have hfact : ∀ f₀ : κ ↪ Fin n,
      ((PMF.uniformFintype (ι ↪ Fin n)).map (fun (e : ι ↪ Fin n) ↦ e'.trans e)) f₀ =
        PMF.uniformFintype (κ ↪ Fin n) f₀ := by
    have hfiber_card : ∀ f₀ : κ ↪ Fin n,
        Finset.card (Finset.univ.filter (fun e : ι ↪ Fin n ↦ e'.trans e = f₀)) =
          Nat.descFactorial (n - Fintype.card κ) (Fintype.card ι - Fintype.card κ) := by
      intro f₀
      have h1 :
          Finset.card (Finset.univ.filter (fun e : ι ↪ Fin n ↦ e'.trans e = f₀)) =
            Fintype.card ({i : ι // i ∉ Set.range e'} ↪ {y : Fin n // y ∉ Set.range f₀}) := by
        calc
          Finset.card (Finset.univ.filter (fun e : ι ↪ Fin n ↦ e'.trans e = f₀))
              = Fintype.card {e : ι ↪ Fin n // e'.trans e = f₀} := (Fintype.card_subtype _).symm
          _ = Fintype.card ({i : ι // i ∉ Set.range e'} ↪ {y : Fin n // y ∉ Set.range f₀}) :=
            Fintype.card_congr (embeddingFiberEquiv e' f₀)
      rw [h1, Fintype.card_embedding_eq]
      have hc1 : Fintype.card {i : ι // i ∉ Set.range e'} = Fintype.card ι - Fintype.card κ := by
        rw [Fintype.card_subtype_compl, Fintype.card_range e']
      have hc2 : Fintype.card {y : Fin n // y ∉ Set.range f₀} = n - Fintype.card κ := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_range f₀]
      rw [hc1, hc2]
    let K : ℝ≥0∞ :=
      (Nat.descFactorial (n - Fintype.card κ) (Fintype.card ι - Fintype.card κ) : ℝ≥0∞) *
        (Fintype.card (ι ↪ Fin n) : ℝ≥0∞)⁻¹
    have hconst : ∀ f₀ : κ ↪ Fin n,
        ((PMF.uniformFintype (ι ↪ Fin n)).map (fun (e : ι ↪ Fin n) ↦ e'.trans e)) f₀ = K := by
      intro f₀
      rw [PMF.map_apply, tsum_fintype]
      trans ∑ e : ι ↪ Fin n,
          (if e'.trans e = f₀ then (Fintype.card (ι ↪ Fin n) : ℝ≥0∞)⁻¹ else 0)
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [PMF.uniformFintype_apply]
        by_cases h : f₀ = e'.trans e
        · have h' : e'.trans e = f₀ := h.symm
          split_ifs; simp_all
        · have h' : e'.trans e ≠ f₀ := fun hc ↦ h hc.symm
          split_ifs; simp_all
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          hfiber_card f₀]
    have hsum1 : ∑ f₀ : κ ↪ Fin n,
        ((PMF.uniformFintype (ι ↪ Fin n)).map (fun (e : ι ↪ Fin n) ↦ e'.trans e)) f₀ = 1 := by
      let μ := (PMF.uniformFintype (ι ↪ Fin n)).map (fun (e : ι ↪ Fin n) ↦ e'.trans e)
      exact (tsum_fintype μ).symm.trans μ.tsum_coe
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum1
    have hc_ne : (Fintype.card (κ ↪ Fin n) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    have hc_top : (Fintype.card (κ ↪ Fin n) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hK : K = (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ := by
      calc
        K = (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ *
              ((Fintype.card (κ ↪ Fin n) : ℝ≥0∞) * K) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne hc_top, one_mul]
        _ = (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ * 1 := by rw [hsum1]
        _ = (Fintype.card (κ ↪ Fin n) : ℝ≥0∞)⁻¹ := mul_one _
    intro f₀
    rw [hconst f₀, hK, PMF.uniformFintype_apply]
  have hcomp_eq :
      ((fun u j ↦ u (e' j)) ∘ fun e : ι ↪ Fin n ↦ (e : ι → Fin n)) =
      (fun f : κ ↪ Fin n ↦ (f : κ → Fin n)) ∘ (fun e : ι ↪ Fin n ↦ e'.trans e) := rfl
  rw [hcomp_eq, ← PMF.map_comp, PMF.ext hfact]

end Postselection

section InflationDefs

/-- Deterministic strategy profiles for a postselected inflation of `(M, Out)` with discrete
sources over `Fin n`. -/
abbrev DetInflationStrategy (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type*)
    (n : ℕ) : Type _ :=
  ∀ k : Fin M.numStrategies, (Fin (M.inputArity k) → Fin n) → Out k

/-- Cardinality of `DetInflationStrategy M Out n`:
$\prod_{k=1}^K |\mathrm{Out}_k|^{n^{\mathrm{in}_k}}$ (Section 5.2, equation (5.4)). -/
theorem card_detInflationStrategy (M : MultiNetworkScenario) (Out : Fin M.numStrategies → Type*)
    [∀ k, Fintype (Out k)] (n : ℕ) :
    Fintype.card (DetInflationStrategy M Out n) =
      ∏ k : Fin M.numStrategies, Fintype.card (Out k) ^ (n ^ M.inputArity k) := by
  classical
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Joint evaluation of deterministic inflation strategy `f` on `m` copies of configuration `c`
of `M` under discrete source realizations `u : Fin m × Fin (M.numSources c) → Fin n`. -/
def postselectedEval (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n m : ℕ) (c : Fin M.numConfigs) (f : DetInflationStrategy M Out n)
    (u : Fin m × Fin (M.numSources c) → Fin n) : Fin m → ConfigOutcome M Out c :=
  fun g p ↦ f (M.strategyMap c p) (fun i ↦ u (g, M.connMap c p i))

/-- Definitional unfolding of `postselectedEval`. -/
theorem postselectedEval_def (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n m : ℕ) (c : Fin M.numConfigs) (f : DetInflationStrategy M Out n) :
    postselectedEval M n m c f =
      fun u g p ↦ f (M.strategyMap c p) (fun i ↦ u (g, M.connMap c p i)) := by rfl

/-- Pointwise evaluation of `postselectedEval`. -/
@[simp, grind =] theorem postselectedEval_apply (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} (n m : ℕ) (c : Fin M.numConfigs)
    (f : DetInflationStrategy M Out n) (u : Fin m × Fin (M.numSources c) → Fin n)
    (g : Fin m) (p : Fin (M.numAgents c)) :
    postselectedEval M n m c f u g p =
      f (M.strategyMap c p) (fun i ↦ u (g, M.connMap c p i)) := by rfl

/-- Outcome distribution on `Fin m → ConfigOutcome M Out c` induced by deterministic inflation
strategy `f` and postselected distinct uniform sources `uniformDistinctPMF`. -/
def detPostselectedPMF (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n m : ℕ) (hn : 0 < n) (c : Fin M.numConfigs)
    (hnm : M.numSources c * m ≤ n) (f : DetInflationStrategy M Out n) :
    PMF (Fin m → ConfigOutcome M Out c) :=
  (uniformDistinctPMF (Fin m × Fin (M.numSources c)) n
    (by simpa [Fintype.card_prod, Nat.mul_comm] using hnm) hn).map
    (postselectedEval M n m c f)

/-- Definitional unfolding of `detPostselectedPMF`. -/
theorem detPostselectedPMF_def (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n m : ℕ) (hn : 0 < n) (c : Fin M.numConfigs)
    (hnm : M.numSources c * m ≤ n) (f : DetInflationStrategy M Out n) :
    detPostselectedPMF M n m hn c hnm f =
      (uniformDistinctPMF (Fin m × Fin (M.numSources c)) n
        (by simpa [Fintype.card_prod, Nat.mul_comm] using hnm) hn).map
        (postselectedEval M n m c f) := by rfl

/-- Pointwise `ENNReal` evaluation of `detPostselectedPMF`. -/
theorem detPostselectedPMF_apply (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n m : ℕ) (hn : 0 < n) (c : Fin M.numConfigs)
    (hnm : M.numSources c * m ≤ n) (f : DetInflationStrategy M Out n)
    (a : Fin m → ConfigOutcome M Out c) :
    detPostselectedPMF M n m hn c hnm f a =
      ∑' u : Fin m × Fin (M.numSources c) → Fin n,
        ({u | a = postselectedEval M n m c f u}).indicator
          (uniformDistinctPMF (Fin m × Fin (M.numSources c)) n
            (by simpa [Fintype.card_prod, Nat.mul_comm] using hnm) hn) u := by
  classical
  rw [detPostselectedPMF_def, PMF.map_apply]
  refine tsum_congr fun u ↦ ?_
  by_cases h : a = postselectedEval M n m c f u
  · rw [Set.indicator_of_mem h]; simp only [h, ↓reduceIte]
  · rw [Set.indicator_of_notMem h]; simp only [h, ↓reduceIte]

/-- Unpostselected discrete-source outcome distribution on `ConfigOutcome M Out c` for
deterministic inflation strategy `f` fed with `M.numSources c` i.i.d. `U_n` sources. -/
def unpostselectedDetPMF (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n : ℕ) (hn : 0 < n) (c : Fin M.numConfigs)
    (f : DetInflationStrategy M Out n) : PMF (ConfigOutcome M Out c) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (powPMF (M.numSources c) (PMF.uniformFintype (Fin n))).map
    (fun u p ↦ f (M.strategyMap c p) (fun i ↦ u (M.connMap c p i)))

/-- Definitional unfolding of `unpostselectedDetPMF`. -/
theorem unpostselectedDetPMF_def (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n : ℕ) (hn : 0 < n) (c : Fin M.numConfigs)
    (f : DetInflationStrategy M Out n) :
    unpostselectedDetPMF M n hn c f =
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      (powPMF (M.numSources c) (PMF.uniformFintype (Fin n))).map
        (fun u p ↦ f (M.strategyMap c p) (fun i ↦ u (M.connMap c p i))) := by rfl

/-- Pointwise evaluation of `unpostselectedDetPMF`. -/
theorem unpostselectedDetPMF_apply (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n : ℕ) (hn : 0 < n) (c : Fin M.numConfigs)
    (f : DetInflationStrategy M Out n) (a : ConfigOutcome M Out c) :
    unpostselectedDetPMF M n hn c f a =
      ∑ u : Fin (M.numSources c) → Fin n,
        ({u : Fin (M.numSources c) → Fin n |
          a = fun p ↦ f (M.strategyMap c p) (fun i ↦ u (M.connMap c p i))}).indicator
          (fun _ ↦ (n ^ M.numSources c : ℝ≥0∞)⁻¹) u := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [unpostselectedDetPMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : a = fun p ↦ f (M.strategyMap c p) (fun i ↦ u (M.connMap c p i))
  · rw [Set.indicator_of_mem h]
    simp only [h, ↓reduceIte, powPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow]
  · rw [Set.indicator_of_notMem h]; simp only [h, ↓reduceIte]

/-- Postselected inflation set $\mathcal{I}((\mathcal{N}_c)_{c=1}^C, n, m)$
(, equations (5.2)–(5.3)). -/
def postselectedInflationSet (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) (n m : ℕ) :
    Set (∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :=
  {p | ∃ (hn : 0 < n) (hnm : ∀ c, M.numSources c * m ≤ n)
      (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
      (A : ∀ k, (Fin (M.inputArity k) → Fin n) → Ω → Out k)
      (_ : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
      ∀ c (a : Fin m → ConfigOutcome M Out c),
        (∫⁻ ω, detPostselectedPMF M n m hn c (hnm c) (fun k u ↦ A k u ω) a ∂Λ) =
          powPMF m (p c) a}

/-- Definitional unfolding of `postselectedInflationSet`. -/
theorem postselectedInflationSet_def (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) (n m : ℕ) :
    postselectedInflationSet M Out n m =
      {p | ∃ (hn : 0 < n) (hnm : ∀ c, M.numSources c * m ≤ n)
          (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
          (A : ∀ k, (Fin (M.inputArity k) → Fin n) → Ω → Out k)
          (_ : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
          ∀ c (a : Fin m → ConfigOutcome M Out c),
            (∫⁻ ω, detPostselectedPMF M n m hn c (hnm c) (fun k u ↦ A k u ω) a ∂Λ) =
              powPMF m (p c) a} := by rfl

/-- Finite linear-program characterization of `postselectedInflationSet` over
`PMF (DetInflationStrategy M Out n)` (Section 5.2). -/
def postselectedInflationLPSet (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) (n m : ℕ) :
    Set (∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :=
  {p | ∃ (hn : 0 < n) (hnm : ∀ c, M.numSources c * m ≤ n)
      (Λ : PMF (DetInflationStrategy M Out n)),
      ∀ c, Λ.bind (detPostselectedPMF M n m hn c (hnm c)) = powPMF m (p c)}

/-- Definitional unfolding of `postselectedInflationLPSet`. -/
theorem postselectedInflationLPSet_def (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) (n m : ℕ) :
    postselectedInflationLPSet M Out n m =
      {p | ∃ (hn : 0 < n) (hnm : ∀ c, M.numSources c * m ≤ n)
          (Λ : PMF (DetInflationStrategy M Out n)),
          ∀ c, Λ.bind (detPostselectedPMF M n m hn c (hnm c)) = powPMF m (p c)} := by rfl

private lemma measurable_strategyFiber {M : MultiNetworkScenario}
    {Out : Fin M.numStrategies → Type u} {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    (A : ∀ k, (Fin (M.inputArity k) → Fin n) → Ω → Out k)
    (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}) (f : DetInflationStrategy M Out n) :
    MeasurableSet {ω : Ω | (fun k u ↦ A k u ω) = f} := by
  have heq : {ω : Ω | (fun k u ↦ A k u ω) = f} =
      ⋂ k : Fin M.numStrategies, ⋂ u : Fin (M.inputArity k) → Fin n,
        {ω : Ω | A k u ω = f k u} := by
    ext ω
    simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun u ↦ hA k u (f k u)

/-- Measurability of `ω ↦ detPostselectedPMF ... (fun k u ↦ A k u ω) a` when `A` has measurable
fibers. -/
theorem measurable_detPostselectedPMF {M : MultiNetworkScenario}
    {Out : Fin M.numStrategies → Type u} [∀ k, Finite (Out k)] {n m : ℕ} (hn : 0 < n)
    (c : Fin M.numConfigs) (hnm : M.numSources c * m ≤ n)
    {Ω : Type u} [MeasurableSpace Ω]
    (A : ∀ k, (Fin (M.inputArity k) → Fin n) → Ω → Out k)
    (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a})
    (a : Fin m → ConfigOutcome M Out c) :
    Measurable (fun ω ↦ detPostselectedPMF M n m hn c hnm (fun k u ↦ A k u ω) a) := by
  classical
  let _ : ∀ k, Fintype (Out k) := fun k ↦ Fintype.ofFinite (Out k)
  have hrew : (fun ω ↦ detPostselectedPMF M n m hn c hnm (fun k u ↦ A k u ω) a) =
      fun ω ↦ ∑ f : DetInflationStrategy M Out n,
        ({ω' : Ω | (fun k u ↦ A k u ω') = f}).indicator
          (fun _ ↦ detPostselectedPMF M n m hn c hnm f a) ω := by
    ext ω
    symm
    rw [Finset.sum_eq_single (fun k u ↦ A k u ω)]
    · rw [Set.indicator_of_mem rfl]
    · intro f _ hne
      rw [Set.indicator_of_notMem (fun (h : (fun k u ↦ A k u ω) = f) ↦ hne h.symm)]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hrew]
  refine Finset.measurable_sum Finset.univ fun f _ ↦ ?_
  exact Measurable.indicator measurable_const (measurable_strategyFiber A hA f)

/-- Equivalence between the general measurable-`Λ` definition `postselectedInflationSet` and the
finite linear program `postselectedInflationLPSet` over deterministic strategies
(Section 5.2). -/
theorem postselectedInflationSet_eq_LP (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Finite (Out k)] (n m : ℕ) :
    postselectedInflationSet M Out n m = postselectedInflationLPSet M Out n m := by
  classical
  let _ : ∀ k, Fintype (Out k) := fun k ↦ Fintype.ofFinite (Out k)
  ext p
  constructor
  · rintro ⟨hn, hnm, Ω, hΩ, Λ, hΛ, A, hA, heq⟩
    let Φ : Ω → DetInflationStrategy M Out n := fun ω k u ↦ A k u ω
    have hmeas : ∀ f : DetInflationStrategy M Out n, MeasurableSet {ω : Ω | Φ ω = f} :=
      fun f ↦ measurable_strategyFiber A hA f
    have hsum1 : ∑ f : DetInflationStrategy M Out n, Λ {ω : Ω | Φ ω = f} = 1 := by
      have hdisj :
          (↑(Finset.univ : Finset (DetInflationStrategy M Out n)) :
            Set (DetInflationStrategy M Out n)).PairwiseDisjoint
            (fun f ↦ {ω : Ω | Φ ω = f}) := by
        intro f₁ _ f₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.symm.trans h2)
      have hunion :
          (⋃ f ∈ (Finset.univ : Finset (DetInflationStrategy M Out n)),
            {ω : Ω | Φ ω = f}) = Set.univ := by
        ext ω; simp
      rw [← measure_biUnion_finset hdisj (fun f _ ↦ hmeas f), hunion, measure_univ]
    let Λ_fin : PMF (DetInflationStrategy M Out n) := PMF.ofFintype (fun f ↦ Λ {ω | Φ ω = f}) hsum1
    refine ⟨hn, hnm, Λ_fin, fun c ↦ ?_⟩
    ext a
    rw [PMF.bind_apply, tsum_fintype, ← heq c a]
    have hlin : (fun ω ↦ detPostselectedPMF M n m hn c (hnm c) (Φ ω) a) =
        fun ω ↦ ∑ f : DetInflationStrategy M Out n,
          ({ω' : Ω | Φ ω' = f}).indicator
            (fun _ ↦ detPostselectedPMF M n m hn c (hnm c) f a) ω := by
      ext ω
      symm
      rw [Finset.sum_eq_single (Φ ω)]
      · rw [Set.indicator_of_mem rfl]
      · intro f _ hne
        rw [Set.indicator_of_notMem (fun (h : Φ ω = f) ↦ hne h.symm)]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hlin]
    have hadd : (∫⁻ ω, ∑ f : DetInflationStrategy M Out n,
        ({ω' : Ω | Φ ω' = f}).indicator
          (fun _ ↦ detPostselectedPMF M n m hn c (hnm c) f a) ω ∂Λ) =
        ∑ f : DetInflationStrategy M Out n, ∫⁻ ω,
          ({ω' : Ω | Φ ω' = f}).indicator
            (fun _ ↦ detPostselectedPMF M n m hn c (hnm c) f a) ω ∂Λ := by
      let g : DetInflationStrategy M Out n → Ω → ℝ≥0∞ := fun f ω ↦
        ({ω' : Ω | Φ ω' = f}).indicator
          (fun _ ↦ detPostselectedPMF M n m hn c (hnm c) f a) ω
      have hg : ∀ f, Measurable (g f) := fun f ↦ Measurable.indicator measurable_const (hmeas f)
      clear hlin heq
      induction (Finset.univ : Finset (DetInflationStrategy M Out n)) using Finset.induction_on with
      | empty => simp
      | @insert f₀ s hf₀ ih =>
        simp_rw [Finset.sum_insert hf₀]
        rw [lintegral_add_left (hg f₀), ih]
    rw [hadd]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [lintegral_indicator (hmeas f), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
    rw [mul_comm]; rfl
  · rintro ⟨hn, hnm, Λ, heq⟩
    let _ : MeasurableSpace (DetInflationStrategy M Out n) := ⊤
    have _ : MeasurableSingletonClass (DetInflationStrategy M Out n) := ⟨fun _ ↦ trivial⟩
    have hprob : IsProbabilityMeasure Λ.toMeasure := inferInstance
    refine ⟨hn, hnm, DetInflationStrategy M Out n, ⊤, Λ.toMeasure, hprob,
      (fun k u f ↦ f k u), (fun k u a ↦ MeasurableSpace.measurableSet_top), fun c a ↦ ?_⟩
    rw [← heq c, PMF.bind_apply, tsum_fintype, MeasureTheory.lintegral_fintype]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton Λ f (MeasurableSpace.measurableSet_top), mul_comm]

/-- Characterization of membership in `postselectedInflationSet` via the finite linear program
over deterministic strategies. -/
theorem mem_postselectedInflationSet_iff_LP (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Finite (Out k)] (n m : ℕ)
    (p : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    p ∈ postselectedInflationSet M Out n m ↔
      ∃ (hn : 0 < n) (hnm : ∀ c, M.numSources c * m ≤ n)
        (Λ : PMF (DetInflationStrategy M Out n)),
        ∀ c, Λ.bind (detPostselectedPMF M n m hn c (hnm c)) = powPMF m (p c) := by
  rw [postselectedInflationSet_eq_LP, postselectedInflationLPSet_def]
  rfl

/-- Characterization of membership in `postselectedInflationSet` via `mixPMF`. -/
theorem mem_postselectedInflationSet_iff_mixPMF (M : MultiNetworkScenario)
    (Out : Fin M.numStrategies → Type u) [∀ k, Fintype (Out k)] (n m : ℕ)
    (p : ∀ c : Fin M.numConfigs, PMF (ConfigOutcome M Out c)) :
    p ∈ postselectedInflationSet M Out n m ↔
      ∃ (hn : 0 < n) (hnm : ∀ c, M.numSources c * m ≤ n)
        (Ω : Type u) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
        (A : ∀ k, (Fin (M.inputArity k) → Fin n) → Ω → Out k)
        (hA : ∀ k u a, MeasurableSet {ω : Ω | A k u ω = a}),
        ∀ c, mixPMF Λ (fun a ↦ measurable_detPostselectedPMF hn c (hnm c) A hA a) =
          powPMF m (p c) := by
  constructor
  · rintro ⟨hn, hnm, Ω, hΩ, Λ, hΛ, A, hA, heq⟩
    refine ⟨hn, hnm, Ω, hΩ, Λ, hΛ, A, hA, fun c ↦ ?_⟩
    ext a
    rw [mixPMF_apply, heq c a]
  · rintro ⟨hn, hnm, Ω, hΩ, Λ, hΛ, A, hA, heq⟩
    refine ⟨hn, hnm, Ω, hΩ, Λ, hΛ, A, hA, fun c a ↦ ?_⟩
    have h := congrArg (fun μ ↦ μ a) (heq c)
    simpa [mixPMF_apply] using h

end InflationDefs

section Discretization

/-- Canonical equipartition map `[0, 1] → Fin n` (`n > 0`) partitioning the continuous uniform
source `[0, 1]` into `n` intervals of length `1 / n`. -/
def discretizeUnitInterval (n : ℕ) (hn : 0 < n) (x : unitInterval) : Fin n :=
  if h1 : (x : ℝ) = 1 then
    ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  else
    ⟨Nat.floor ((n : ℝ) * x),
      Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) x.2.1) |>.mpr (by
        have hlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 h1
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        calc (n : ℝ) * x < n * 1 := mul_lt_mul_of_pos_left hlt hn0
          _ = n := mul_one _)⟩

private lemma discretizeUnitInterval_preimage (n : ℕ) (hn : 0 < n) (k : Fin n) :
    {x : unitInterval | discretizeUnitInterval n hn x = k} =
      if k.1 + 1 = n then
        Set.Icc ⟨(k.1 : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            div_le_one_of_le₀ (Nat.cast_le.mpr k.2.le) (Nat.cast_nonneg _)⟩ 1
      else
        Set.Ico ⟨(k.1 : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            div_le_one_of_le₀ (Nat.cast_le.mpr k.2.le) (Nat.cast_nonneg _)⟩
          ⟨((k.1 + 1 : ℕ) : ℝ) / n, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            div_le_one_of_le₀ (Nat.cast_le.mpr k.2) (Nat.cast_nonneg _)⟩ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext x
  simp only [Set.mem_ofPred_eq]
  unfold discretizeUnitInterval
  by_cases hlast : k.1 + 1 = n <;> by_cases hx1 : (x : ℝ) = 1 <;>
    simp only [hlast, hx1, ↓reduceIte, ↓reduceDIte]
  · constructor
    · intro _
      refine ⟨?_, x.2.2⟩
      change (k.1 : ℝ) / n ≤ (x : ℝ)
      rw [hx1, div_le_one hn0]
      exact Nat.cast_le.mpr k.2.le
    · intro _
      ext; dsimp only; omega
  · have hx_lt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
    have hnn : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) x.2.1
    constructor
    · intro h
      have hfl : Nat.floor ((n : ℝ) * x) = k.1 := congrArg Fin.val h
      have hge : (k.1 : ℝ) ≤ (n : ℝ) * x := hfl ▸ Nat.floor_le hnn
      refine ⟨?_, x.2.2⟩
      change (k.1 : ℝ) / n ≤ (x : ℝ)
      exact (div_le_iff₀' hn0).mpr hge
    · intro hmem
      have hge : (k.1 : ℝ) ≤ (n : ℝ) * x := (div_le_iff₀' hn0).mp hmem.1
      have hlt : (n : ℝ) * x < (k.1 : ℝ) + 1 := by
        have h1 : (k.1 : ℝ) + 1 = n := by exact_mod_cast hlast
        rw [h1]
        calc (n : ℝ) * x < n * 1 := mul_lt_mul_of_pos_left hx_lt hn0
          _ = n := mul_one _
      ext
      exact (Nat.floor_eq_iff hnn).mpr ⟨hge, hlt⟩
  · constructor
    · intro h
      have hval : n - 1 = k.1 := congrArg Fin.val h
      exact False.elim (hlast (by omega))
    · intro hmem
      have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast k.2
      have hlt_real : (x : ℝ) < ((k.1 + 1 : ℕ) : ℝ) / n := hmem.2
      have h1_lt : (x : ℝ) < 1 := by
        refine lt_of_lt_of_le hlt_real ?_
        rw [div_le_one hn0]
        exact hk_le
      exact False.elim (h1_lt.ne hx1)
  · have hnn : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) x.2.1
    constructor
    · intro h
      have hfl : Nat.floor ((n : ℝ) * x) = k.1 := congrArg Fin.val h
      have hge : (k.1 : ℝ) ≤ (n : ℝ) * x := hfl ▸ Nat.floor_le hnn
      have hlt : (n : ℝ) * x < (k.1 : ℝ) + 1 := by
        have hfl_lt := Nat.lt_floor_add_one ((n : ℝ) * x)
        simpa [hfl] using hfl_lt
      refine ⟨?_, ?_⟩
      · change (k.1 : ℝ) / n ≤ (x : ℝ)
        exact (div_le_iff₀' hn0).mpr hge
      · change (x : ℝ) < ((k.1 + 1 : ℕ) : ℝ) / n
        have hlt' : (n : ℝ) * x < ((k.1 + 1 : ℕ) : ℝ) := by push_cast; exact hlt
        exact (lt_div_iff₀' hn0).mpr hlt'
    · intro hmem
      have hge : (k.1 : ℝ) ≤ (n : ℝ) * x := (div_le_iff₀' hn0).mp hmem.1
      have hlt' : (n : ℝ) * x < ((k.1 + 1 : ℕ) : ℝ) := (lt_div_iff₀' hn0).mp hmem.2
      have hlt : (n : ℝ) * x < (k.1 : ℝ) + 1 := by exact_mod_cast hlt'
      ext
      exact (Nat.floor_eq_iff hnn).mpr ⟨hge, hlt⟩

private lemma measurableSet_discretizeUnitInterval_eq (n : ℕ) (hn : 0 < n) (k : Fin n) :
    MeasurableSet {x : unitInterval | discretizeUnitInterval n hn x = k} := by
  rw [discretizeUnitInterval_preimage n hn k]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

private lemma volume_discretizeUnitInterval_eq (n : ℕ) (hn : 0 < n) (k : Fin n) :
    (volume : Measure unitInterval) {x : unitInterval | discretizeUnitInterval n hn x = k} =
      (n : ℝ≥0∞)⁻¹ := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [discretizeUnitInterval_preimage n hn k]
  split_ifs with hlast
  · rw [unitInterval.volume_Icc]
    have hdiff : ((1 : unitInterval) : ℝ) - ((k.1 : ℝ) / n) = 1 / n := by
      have hk1 : (k.1 : ℝ) + 1 = n := by exact_mod_cast hlast
      change (1 : ℝ) - (k.1 : ℝ) / n = 1 / n
      field_simp [hn0.ne']
      linarith
    rw [hdiff, one_div, ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast]
  · rw [unitInterval.volume_Ico]
    have hdiff : ((k.1 + 1 : ℕ) : ℝ) / n - (k.1 : ℝ) / n = 1 / n := by
      push_cast
      field_simp [hn0.ne']
      ring
    rw [hdiff, one_div, ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast]

/-- Lifts a discrete-source deterministic strategy `f : DetInflationStrategy M Out n` to a
continuous-source strategy `(Fin (M.inputArity k) → unitInterval) → Out k` via
`discretizeUnitInterval`. -/
def liftDetStrategy (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n : ℕ) (hn : 0 < n) (f : DetInflationStrategy M Out n) :
    ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k :=
  fun k x ↦ f k (fun i ↦ discretizeUnitInterval n hn (x i))

/-- Definitional unfolding of `liftDetStrategy`. -/
theorem liftDetStrategy_def (M : MultiNetworkScenario) {Out : Fin M.numStrategies → Type*}
    (n : ℕ) (hn : 0 < n) (f : DetInflationStrategy M Out n) :
    liftDetStrategy M n hn f = fun k x ↦ f k (fun i ↦ discretizeUnitInterval n hn (x i)) := by
  rfl

/-- Every lifted discrete strategy is fiber-measurable on `Fin (M.inputArity k) → unitInterval`. -/
theorem isMeasurableFiber_liftDetStrategy (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} (n : ℕ) (hn : 0 < n)
    (f : DetInflationStrategy M Out n) (k : Fin M.numStrategies) :
    IsMeasurableFiber (liftDetStrategy M n hn f k) := by
  classical
  rw [isMeasurableFiber_iff]
  intro a
  have heq : {x : Fin (M.inputArity k) → unitInterval | liftDetStrategy M n hn f k x = a} =
      ⋃ v ∈ (Finset.univ.filter (fun v : Fin (M.inputArity k) → Fin n ↦ f k v = a)),
        Set.univ.pi (fun i ↦ {y : unitInterval | discretizeUnitInterval n hn y = v i}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_pi, exists_prop]
    constructor
    · intro h
      exact ⟨fun i ↦ discretizeUnitInterval n hn (x i), h, fun _ _ ↦ rfl⟩
    · rintro ⟨v, hv, hxv⟩
      have hfun : (fun i ↦ discretizeUnitInterval n hn (x i)) = v :=
        funext fun i ↦ hxv i (Set.mem_univ i)
      simpa [liftDetStrategy_def, hfun] using hv
  rw [heq]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ ↦ ?_
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_discretizeUnitInterval_eq n hn (v i)

/-- The continuous-source `multiNetworkPMF` of `liftDetStrategy M n hn f` agrees identically with
the unpostselected discrete-source distribution `unpostselectedDetPMF M n hn c f`. -/
theorem multiNetworkPMF_liftDetStrategy (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} [∀ k, Fintype (Out k)]
    (n : ℕ) (hn : 0 < n) (c : Fin M.numConfigs) (f : DetInflationStrategy M Out n) :
    multiNetworkPMF M c (liftDetStrategy M n hn f)
        (isMeasurableFiber_liftDetStrategy M n hn f) =
      unpostselectedDetPMF M n hn c f := by
  classical
  ext a
  rw [multiNetworkPMF_apply, unpostselectedDetPMF_apply]
  let S : Set (SourceSpace (M.numSources c)) :=
    {x | multiNetworkEval M c (liftDetStrategy M n hn f) x = a}
  let fiber : (Fin (M.numSources c) → Fin n) → Set (SourceSpace (M.numSources c)) :=
    fun u ↦ Set.univ.pi (fun s ↦ {y : unitInterval | discretizeUnitInterval n hn y = u s})
  let T : Finset (Fin (M.numSources c) → Fin n) :=
    Finset.univ.filter (fun u ↦ a = fun p ↦ f (M.strategyMap c p) (fun i ↦ u (M.connMap c p i)))
  have hS : S = ⋃ u ∈ T, fiber u := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, T, Finset.mem_filter, Finset.mem_univ,
      true_and, fiber, Set.mem_pi, exists_prop]
    constructor
    · intro h
      refine ⟨fun s ↦ discretizeUnitInterval n hn (x s), ?_, fun _ _ ↦ rfl⟩
      rw [← h]
      funext p
      rw [multiNetworkEval_apply, liftDetStrategy_def]
    · rintro ⟨u, hu, hxu⟩
      rw [hu]
      funext p
      rw [multiNetworkEval_apply, liftDetStrategy_def]
      exact congrArg (f (M.strategyMap c p)) (funext fun i ↦ hxu _ (Set.mem_univ _))
  have hdisj : (↑T : Set (Fin (M.numSources c) → Fin n)).PairwiseDisjoint fiber := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    funext s
    exact (hx1 s (Set.mem_univ s)).symm.trans (hx2 s (Set.mem_univ s))
  have hmeas : ∀ u ∈ T, MeasurableSet (fiber u) := fun u _ ↦
    MeasurableSet.univ_pi fun s ↦ measurableSet_discretizeUnitInterval_eq n hn (u s)
  rw [show {x | multiNetworkEval M c (liftDetStrategy M n hn f) x = a} = S from rfl, hS,
    measure_biUnion_finset hdisj hmeas]
  have hfib_vol : ∀ u : Fin (M.numSources c) → Fin n,
      sourceMeasure (M.numSources c) (fiber u) = (n ^ M.numSources c : ℝ≥0∞)⁻¹ := by
    intro u
    rw [sourceMeasure_def, Measure.pi_pi]
    simp_rw [volume_discretizeUnitInterval_eq n hn]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  trans ∑ u ∈ T, (n ^ M.numSources c : ℝ≥0∞)⁻¹
  · exact Finset.sum_congr rfl fun u _ ↦ hfib_vol u
  · symm
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Any unpostselected discrete-source profile `fun c ↦ unpostselectedDetPMF M n hn c f` is
causally compatible with `M`. -/
theorem unpostselectedDetPMF_mem_causalCompatibleSet (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} [∀ k, Fintype (Out k)]
    (n : ℕ) (hn : 0 < n) (f : DetInflationStrategy M Out n) :
    (fun c ↦ unpostselectedDetPMF M n hn c f) ∈ causalCompatibleSet M Out := by
  rw [mem_causalCompatibleSet_iff]
  refine ⟨liftDetStrategy M n hn f, isMeasurableFiber_liftDetStrategy M n hn f, fun c ↦ ?_⟩
  exact multiNetworkPMF_liftDetStrategy M n hn c f

end Discretization

end Papers.arxiv_2202_04103

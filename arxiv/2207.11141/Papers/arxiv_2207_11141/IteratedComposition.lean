module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.CompositionOperators
public import PaperLib.Combinatorics.Enumerative.SchroderFourth

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Within-Set Faà di Bruno Formula and Higher-Order Iterated Composition Estimates

Higher-order Fréchet derivative formulas and $C^k$ seminorm bounds for compositions of smooth
perturbations of the identity $\mathrm{id}_\Omega + f_j$ on compact domains $\Omega \subseteq E$:

* Explicit within-set Faà di Bruno formulas (`iteratedFDerivWithin_comp_eq_sum_orderedFinpartition`,
  `iteratedFDerivWithin_comp_apply_eq_sum_orderedFinpartition`,
  `iteratedFDerivWithin_comp_apply_eq_sum_Icc`, and the convex dense-interior specialization) for
  $C^k$ maps between subsets of real normed spaces with `UniqueDiffOn`.
* Order-$k \ge 2$ Faà di Bruno decomposition for binary perturbation compositions
  $f * g = (\mathrm{id}_\Omega + f) \circ (\mathrm{id}_\Omega + g) - \mathrm{id}_\Omega$ into the
  $j = 1$ chain-rule term and the $2 \le j \le k$ partition sum
  (`iteratedFDerivWithin_compPerturb_apply_eq`, `norm_iteratedFDerivWithin_compPerturb_le`).
* Unconditional binary ($L = 2$) $C^k$ composition estimate (`derivNorm_compPerturb_le`,
  `ckNorm_compPerturb_le`, `ckNorm_compPerturbFin_two_le`) with the Schröder fourth-problem
  constants `Combinatorics.schroderFourth k` ($M_k$).
* Full $L$-factor inductive $C^k$ estimate (`ckNorm_compPerturbFin_le`,
  `ckNorm_compPerturbFin_le_exp`, `ckNorm_kappa_prod_le`, and convex-body specializations) under
  the unit norm-sum condition $\sum_j \|f_j\|_{C^k} \le 1$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_11141.uniqueDiffOn_of_convex_closure_interior`,
  `Papers.arxiv_2207_11141.iteratedFDerivWithin_comp_eq_sum_orderedFinpartition`,
  `Papers.arxiv_2207_11141.iteratedFDerivWithin_comp_apply_eq_sum_orderedFinpartition`,
  `Papers.arxiv_2207_11141.iteratedFDerivWithin_comp_apply_eq_sum_Icc`,
  `Papers.arxiv_2207_11141.iteratedFDerivWithin_comp_apply_eq_sum_Icc_of_convex_dense_interior`.
* `Papers.arxiv_2207_11141.iteratedFDerivWithin_id_add_eq`,
  `Papers.arxiv_2207_11141.iteratedFDerivWithin_compPerturb_apply_eq`,
  `Papers.arxiv_2207_11141.norm_iteratedFDerivWithin_compPerturb_le`.
* `Papers.arxiv_2207_11141.derivNorm_compPerturb_le`,
  `Papers.arxiv_2207_11141.ckNorm_compPerturb_le`,
  `Papers.arxiv_2207_11141.ckNorm_compPerturbFin_two_le`.
* `Papers.arxiv_2207_11141.ckNorm_compPerturbFin_le`,
  `Papers.arxiv_2207_11141.ckNorm_compPerturbFin_le_exp`,
  `Papers.arxiv_2207_11141.ckNorm_kappa_prod_le`,
  `Papers.arxiv_2207_11141.ckNorm_compPerturbFin_le_of_convex`,
  `Papers.arxiv_2207_11141.ckNorm_compPerturbFin_le_exp_of_convex`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`):
  * Section 4, Faà di Bruno's Formula (lines 796–809):
    `uniqueDiffOn_of_convex_closure_interior`,
    `iteratedFDerivWithin_comp_eq_sum_orderedFinpartition`,
    `iteratedFDerivWithin_comp_apply_eq_sum_orderedFinpartition`,
    `iteratedFDerivWithin_comp_apply_eq_sum_Icc`,
    `iteratedFDerivWithin_comp_apply_eq_sum_Icc_of_convex_dense_interior`.
  * Section 4, Proposition 4.1 (, , eq. (4.1), lines 642–661)
    and Remark 4.3 (, lines 702–706), together with Appendix A
    (, –, ,
    lines 1202–1336):
    `iteratedFDerivWithin_id_add_eq`, `iteratedFDerivWithin_compPerturb_apply_eq`,
    `norm_iteratedFDerivWithin_compPerturb_le`, `derivNorm_compPerturb_le`,
    `ckNorm_compPerturb_le`, `ckNorm_compPerturbFin_two_le`, `ckNorm_compPerturbFin_le`,
    `ckNorm_compPerturbFin_le_exp`, `ckNorm_kappa_prod_le`,
    `ckNorm_compPerturbFin_le_of_convex`, `ckNorm_compPerturbFin_le_exp_of_convex`.

## Formalization notes

None.
-/

public noncomputable section

open Set Function LocallyConvex LocallyConvex.CompactContDiffMap LocallyConvex.CompactDiffeomorph
open scoped ContDiff

namespace Papers.arxiv_2207_11141

/-! ### 1. Within-Set Faà di Bruno Formula -/

section FaaDiBrunoWithin

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every convex subset `U` of a real normed space with dense interior (`closure (interior U) = U`)
satisfies `UniqueDiffOn ℝ U`. -/
theorem uniqueDiffOn_of_convex_closure_interior {U : Set X} (hUv : Convex ℝ U)
    (hUd : closure (interior U) = U) : UniqueDiffOn ℝ U := by
  by_cases hne : U.Nonempty
  · refine uniqueDiffOn_convex hUv ?_
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, closure_empty] at hUd; exact hne.ne_empty hUd.symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact uniqueDiffOn_empty

/-- Within-set Faà di Bruno formula at operator level: for $C^n$ maps `g : X → Y` on `U` and
`f : Y → Z` on `V` with `MapsTo g U V`, `UniqueDiffOn ℝ U`, `UniqueDiffOn ℝ V`, and `k ≤ n`,
the order-`k` iterated within-set Fréchet derivative of `f ∘ g` at `x ∈ U` is the sum over
`c : OrderedFinpartition k` of `c.compAlongOrderedFinpartition` applied to the iterated within-set
derivatives of `f` at `g x` and of `g` at `x`. -/
theorem iteratedFDerivWithin_comp_eq_sum_orderedFinpartition
    {U : Set X} {V : Set Y} (hUu : UniqueDiffOn ℝ U) (hVu : UniqueDiffOn ℝ V)
    {n : ℕ∞ω} {g : X → Y} {f : Y → Z} (hg : ContDiffOn ℝ n g U) (hf : ContDiffOn ℝ n f V)
    (hmaps : MapsTo g U V) {k : ℕ} (hk : (k : ℕ∞ω) ≤ n) {x : X} (hx : x ∈ U) :
    iteratedFDerivWithin ℝ k (f ∘ g) U x =
      ∑ c : OrderedFinpartition k,
        c.compAlongOrderedFinpartition (iteratedFDerivWithin ℝ c.length f V (g x))
          (fun a ↦ iteratedFDerivWithin ℝ (c.partSize a) g U x) := by
  rw [iteratedFDerivWithin_comp (hf.contDiffWithinAt (hmaps hx)) (hg.contDiffWithinAt hx)
    hVu hUu hx hmaps hk]; rfl

/-- Pointwise multilinear evaluation of the within-set Faà di Bruno formula along `y : Fin k → X`.
-/
theorem iteratedFDerivWithin_comp_apply_eq_sum_orderedFinpartition
    {U : Set X} {V : Set Y} (hUu : UniqueDiffOn ℝ U) (hVu : UniqueDiffOn ℝ V)
    {n : ℕ∞ω} {g : X → Y} {f : Y → Z} (hg : ContDiffOn ℝ n g U) (hf : ContDiffOn ℝ n f V)
    (hmaps : MapsTo g U V) {k : ℕ} (hk : (k : ℕ∞ω) ≤ n) {x : X} (hx : x ∈ U) (y : Fin k → X) :
    iteratedFDerivWithin ℝ k (f ∘ g) U x y =
      ∑ c : OrderedFinpartition k,
        iteratedFDerivWithin ℝ c.length f V (g x)
          (fun a ↦ iteratedFDerivWithin ℝ (c.partSize a) g U x (y ∘ c.emb a)) := by
  rw [iteratedFDerivWithin_comp_eq_sum_orderedFinpartition hUu hVu hg hf hmaps hk hx, sum_apply]
  rfl

/-- Block-count stratified within-set Faà di Bruno formula for `1 ≤ k`:
`d^k(f ∘ g)(x, y) = ∑_{j = 1}^k ∑_{|P| = j} d^j f(g(x))(d^{|I_1|} g(x, y_{I_1}), ...,
d^{|I_j|} g(x, y_{I_j}))`. -/
theorem iteratedFDerivWithin_comp_apply_eq_sum_Icc
    {U : Set X} {V : Set Y} (hUu : UniqueDiffOn ℝ U) (hVu : UniqueDiffOn ℝ V)
    {n : ℕ∞ω} {g : X → Y} {f : Y → Z} (hg : ContDiffOn ℝ n g U) (hf : ContDiffOn ℝ n f V)
    (hmaps : MapsTo g U V) {k : ℕ} (hk1 : 1 ≤ k) (hk : (k : ℕ∞ω) ≤ n) {x : X} (hx : x ∈ U)
    (y : Fin k → X) :
    iteratedFDerivWithin ℝ k (f ∘ g) U x y =
      ∑ j ∈ Finset.Icc 1 k,
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ c.length = j),
          iteratedFDerivWithin ℝ c.length f V (g x)
            (fun a ↦ iteratedFDerivWithin ℝ (c.partSize a) g U x (y ∘ c.emb a)) := by
  rw [iteratedFDerivWithin_comp_apply_eq_sum_orderedFinpartition hUu hVu hg hf hmaps hk hx y]
  exact (Finset.sum_fiberwise_of_maps_to
    (fun c _ ↦ Finset.mem_Icc.mpr ⟨c.length_pos hk1, c.length_le⟩) _).symm

/-- Block-count stratified within-set Faà di Bruno formula on convex subsets `U ⊆ X` and `V ⊆ Y`
with dense interior (`closure (interior U) = U` and `closure (interior V) = V`). -/
theorem iteratedFDerivWithin_comp_apply_eq_sum_Icc_of_convex_dense_interior
    {U : Set X} {V : Set Y} (hUv : Convex ℝ U) (hUd : closure (interior U) = U)
    (hVv : Convex ℝ V) (hVd : closure (interior V) = V)
    {n : ℕ∞ω} {g : X → Y} {f : Y → Z} (hg : ContDiffOn ℝ n g U) (hf : ContDiffOn ℝ n f V)
    (hmaps : MapsTo g U V) {k : ℕ} (hk1 : 1 ≤ k) (hk : (k : ℕ∞ω) ≤ n) {x : X} (hx : x ∈ U)
    (y : Fin k → X) :
    iteratedFDerivWithin ℝ k (f ∘ g) U x y =
      ∑ j ∈ Finset.Icc 1 k,
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ c.length = j),
          iteratedFDerivWithin ℝ c.length f V (g x)
            (fun a ↦ iteratedFDerivWithin ℝ (c.partSize a) g U x (y ∘ c.emb a)) :=
  iteratedFDerivWithin_comp_apply_eq_sum_Icc
    (uniqueDiffOn_of_convex_closure_interior hUv hUd)
    (uniqueDiffOn_of_convex_closure_interior hVv hVd) hg hf hmaps hk1 hk hx y

end FaaDiBrunoWithin

/-! ### 2. Higher-Order Faà di Bruno Decomposition for `compPerturb` -/

section CompPerturbFaaDiBruno

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞} {Ω : Set E}

private lemma iteratedFDerivWithin_id_eq_zero (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hk : 2 ≤ k) {x : E} (hx : x ∈ Ω) :
    iteratedFDerivWithin ℝ k (id : E → E) Ω x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← norm_eq_zero, ← norm_iteratedFDerivWithin_fderivWithin hΩu hx]
  have hcongr : iteratedFDerivWithin ℝ (j + 1) (fderivWithin ℝ (id : E → E) Ω) Ω x =
      iteratedFDerivWithin ℝ (j + 1) (fun _ : E ↦ ContinuousLinearMap.id ℝ E) Ω x :=
    iteratedFDerivWithin_congr (fun y hy ↦ fderivWithin_id (hΩu y hy)) hx (j + 1)
  rw [hcongr, iteratedFDerivWithin_succ_const]; simp

/-- For `k ≥ 2` and `(k : ℕ∞) ≤ m`, adding the identity does not change the order-`k` within-set
iterated Fréchet derivative: `D^k_Ω(id + f)(x) = D^k_Ω f(x)` for `x ∈ Ω`. -/
theorem iteratedFDerivWithin_id_add_eq (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hk : 2 ≤ k) (hkm : (k : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω E)
    {x : E} (hx : x ∈ Ω) :
    iteratedFDerivWithin ℝ k (fun y ↦ y + f.extend y) Ω x =
      iteratedFDerivWithin ℝ k f.extend Ω x := by
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have hf_at := (f.contDiffOn_extend.of_le hkm').contDiffWithinAt hx
  rw [show (fun y ↦ y + f.extend y) = (id : E → E) + f.extend by rfl,
    iteratedFDerivWithin_add_apply contDiffWithinAt_id hf_at hΩu hx,
    iteratedFDerivWithin_id_eq_zero hΩu hk hx, zero_add]

private lemma sum_partSize_eq {k : ℕ} (c : OrderedFinpartition k) :
    ∑ i : Fin c.length, c.partSize i = k := by
  simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma

private lemma partSize_lt_of_two_le_length {k : ℕ} {c : OrderedFinpartition k}
    (hc : 2 ≤ c.length) (i : Fin c.length) : c.partSize i < k := by
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨j, hj⟩ := hne
  have hsub := Finset.single_le_sum (f := c.partSize) (fun _ _ ↦ Nat.zero_le _) hj
  have hsum : c.partSize i + ∑ l ∈ Finset.univ.erase i, c.partSize l = k := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), sum_partSize_eq]
  have hj_pos := c.partSize_pos j; omega

private lemma orderedFinpartition_length_one_unique {k : ℕ} (hk : 1 ≤ k) :
    ∃ c₀ : OrderedFinpartition k,
      Finset.univ.filter (fun c : OrderedFinpartition k ↦ ¬ 2 ≤ c.length) = {c₀} ∧
      c₀.length = 1 := by
  have huniv_ne : (Finset.univ : Finset (Fin k)) ≠ ⊥ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let Ptop : Finpartition (Finset.univ : Finset (Fin k)) := Finpartition.indiscrete huniv_ne
  let c₀ : OrderedFinpartition k := (Combinatorics.orderedFinpartitionEquivFinpartition k).symm Ptop
  have hc₀_len : c₀.length = 1 := by
    have h := Combinatorics.card_parts_orderedFinpartitionEquivFinpartition c₀
    rw [(Combinatorics.orderedFinpartitionEquivFinpartition k).apply_symm_apply] at h
    simpa [Ptop] using h.symm
  refine ⟨c₀, ?_, hc₀_len⟩
  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hnot ↦ ?_, by rintro rfl; omega⟩
  have hlen1 : c.length = 1 := by have := c.length_pos hk; omega
  let P := Combinatorics.orderedFinpartitionEquivFinpartition k c
  obtain ⟨I, hI⟩ := Finset.card_eq_one.1 (show P.parts.card = 1 by simpa [P] using hlen1)
  have hI_eq : I = Finset.univ := by simpa [hI] using P.sup_parts
  exact (Equiv.eq_symm_apply (Combinatorics.orderedFinpartitionEquivFinpartition k)).mpr
    (by ext J; simp [P, Ptop, hI, hI_eq])

private lemma strictMono_fin_eq_id {k : ℕ} (hk : 1 ≤ k) {u : Fin k → Fin k} (hsm : StrictMono u)
    (s : Fin k) : u s = s := by
  have hge : ∀ n (hn : n < k), n ≤ (u ⟨n, hn⟩).1 := fun n ↦ by
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hn; have := ih (by omega)
      have : (u ⟨n, by omega⟩).1 < (u ⟨n + 1, hn⟩).1 := hsm (Fin.mk_lt_mk.mpr (by omega)); omega
  have hle : ∀ d (hd : d < k), (u ⟨k - 1 - d, by omega⟩).1 ≤ k - 1 - d := fun d ↦ by
    induction d with
    | zero => intro _; have := (u ⟨k - 1, by omega⟩).2; omega
    | succ d ih =>
      intro hd; have := ih (by omega)
      have : (u ⟨k - 1 - (d + 1), by omega⟩).1 < (u ⟨k - 1 - d, by omega⟩).1 :=
        hsm (Fin.mk_lt_mk.mpr (by omega)); omega
  have hs_ge := hge s.1 s.2; rw [Fin.eta] at hs_ge
  have hs_le := hle (k - 1 - s.1) (by omega)
  have hs_idx : (⟨k - 1 - (k - 1 - s.1), by omega⟩ : Fin k) = s := by ext; dsimp only; omega
  rw [hs_idx] at hs_le; exact Fin.ext (by omega)

private lemma iteratedFDerivWithin_compPerturb_eq_comp (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hk : 2 ≤ k) (hkm : (k : ℕ∞) ≤ m) (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) {x : E} (hx : x ∈ Ω) :
    iteratedFDerivWithin ℝ k (compPerturb f g hg).extend Ω x =
      iteratedFDerivWithin ℝ k ((fun y ↦ y + f.extend y) ∘ (fun y ↦ y + g.extend y)) Ω x := by
  let φf : E → E := fun y ↦ y + f.extend y
  let φg : E → E := fun y ↦ y + g.extend y
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have hcomp_at : ContDiffWithinAt ℝ (k : ℕ∞ω) (φf ∘ φg) Ω x :=
    ((contDiffOn_id.add (f.contDiffOn_extend.of_le hkm')).comp
      (contDiffOn_id.add (g.contDiffOn_extend.of_le hkm')) hg).contDiffWithinAt hx
  have hcongr : iteratedFDerivWithin ℝ k (compPerturb f g hg).extend Ω x =
      iteratedFDerivWithin ℝ k ((φf ∘ φg) - (id : E → E)) Ω x :=
    iteratedFDerivWithin_congr (fun y hy ↦ eq_sub_of_add_eq'
      (id_add_extend_compPerturb_eqOn f g hg hy)) hx k
  rw [hcongr, iteratedFDerivWithin_sub_apply hcomp_at contDiffWithinAt_id hΩu hx,
    iteratedFDerivWithin_id_eq_zero hΩu hk hx, sub_zero]

private lemma compAlongOrderedFinpartition_length_one_apply (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hk : 2 ≤ k) (hkm : (k : ℕ∞) ≤ m) (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) {x : E} (hx : x ∈ Ω)
    {c₀ : OrderedFinpartition k} (hc₀_len : c₀.length = 1) (y : Fin k → E) :
    (ftaylorSeriesWithin ℝ (fun z ↦ z + f.extend z) Ω (x + g.extend x)).compAlongOrderedFinpartition
        (ftaylorSeriesWithin ℝ (fun z ↦ z + g.extend z) Ω x) c₀ y =
      (ContinuousLinearMap.id ℝ E + fderivWithin ℝ f.extend Ω (x + g.extend x))
        (iteratedFDerivWithin ℝ k g.extend Ω x y) := by
  let φf : E → E := fun z ↦ z + f.extend z
  let φg : E → E := fun z ↦ z + g.extend z
  have h1m : (1 : ℕ∞) ≤ m := le_trans (by exact_mod_cast (by omega : 1 ≤ k)) hkm
  let i₀ : Fin c₀.length := ⟨0, by rw [hc₀_len]; exact Nat.zero_lt_one⟩
  have huniv : (Finset.univ : Finset (Fin c₀.length)) = {i₀} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, i₀, true_iff]; omega
  have hi0 : c₀.partSize i₀ = k := by
    have hsum := sum_partSize_eq c₀; rwa [huniv, Finset.sum_singleton] at hsum
  have hemb : ∀ r : Fin (c₀.partSize i₀), c₀.emb i₀ r = r.cast hi0 := fun r ↦ by
    have hsm : StrictMono (fun s : Fin k ↦ c₀.emb i₀ (s.cast hi0.symm)) :=
      (c₀.emb_strictMono i₀).comp fun _ _ h ↦ h
    simpa using strictMono_fin_eq_id (by omega : 1 ≤ k) hsm (r.cast hi0)
  have hinner : ∀ a : Fin c₀.length,
      iteratedFDerivWithin ℝ (c₀.partSize a) φg Ω x (y ∘ c₀.emb a) =
        iteratedFDerivWithin ℝ k g.extend Ω x y := fun a ↦ by
    obtain rfl : a = i₀ := by ext; omega
    have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (u : Fin n₂ → E),
        iteratedFDerivWithin ℝ n₁ φg Ω x (fun r : Fin n₁ ↦ u (r.cast h)) =
          iteratedFDerivWithin ℝ n₂ φg Ω x u := by rintro n _ rfl _; rfl
    rw [show (y ∘ c₀.emb i₀) = fun r : Fin (c₀.partSize i₀) ↦ y (r.cast hi0) from
        funext fun r ↦ congrArg y (hemb r),
      hcast (c₀.partSize i₀) k hi0 y, iteratedFDerivWithin_id_add_eq hΩu hk hkm g hx]
  have hcast1 : ∀ (n : ℕ) (_ : n = 1) (v : E),
      iteratedFDerivWithin ℝ n φf Ω (φg x) (fun _ : Fin n ↦ v) =
        fderivWithin ℝ φf Ω (φg x) v := by
    rintro _ rfl v; rw [iteratedFDerivWithin_one_apply (hΩu (φg x) (hg hx))]
  change iteratedFDerivWithin ℝ c₀.length φf Ω (φg x)
    (fun a ↦ iteratedFDerivWithin ℝ (c₀.partSize a) φg Ω x (y ∘ c₀.emb a)) = _
  rw [funext hinner, hcast1 c₀.length hc₀_len (iteratedFDerivWithin ℝ k g.extend Ω x y),
    fderivWithin_id_add_eq hΩu h1m f (hg hx)]

/-- Exact order-`k` (`2 ≤ k`) Faà di Bruno decomposition of `compPerturb f g hg` into the
`2 ≤ j ≤ k` partition sum and the `j = 1` first-order chain-rule term
`(id_E + D_Ω f(x + g(x)))(D^k_Ω g(x)(y))`. -/
theorem iteratedFDerivWithin_compPerturb_apply_eq (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hk : 2 ≤ k) (hkm : (k : ℕ∞) ≤ m) (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) {x : E} (hx : x ∈ Ω) (y : Fin k → E) :
    iteratedFDerivWithin ℝ k (compPerturb f g hg).extend Ω x y =
      (∑ j ∈ Finset.Icc 2 k,
        ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ c.length = j),
          iteratedFDerivWithin ℝ c.length f.extend Ω (x + g.extend x)
            (fun a ↦ iteratedFDerivWithin ℝ (c.partSize a) (fun z ↦ z + g.extend z) Ω x
              (y ∘ c.emb a))) +
        (ContinuousLinearMap.id ℝ E + fderivWithin ℝ f.extend Ω (x + g.extend x))
          (iteratedFDerivWithin ℝ k g.extend Ω x y) := by
  let φf : E → E := fun z ↦ z + f.extend z
  let φg : E → E := fun z ↦ z + g.extend z
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have hφf_on : ContDiffOn ℝ (k : ℕ∞ω) φf Ω := contDiffOn_id.add (f.contDiffOn_extend.of_le hkm')
  have hφg_on : ContDiffOn ℝ (k : ℕ∞ω) φg Ω := contDiffOn_id.add (g.contDiffOn_extend.of_le hkm')
  rw [iteratedFDerivWithin_compPerturb_eq_comp hΩu hk hkm f g hg hx,
    iteratedFDerivWithin_comp_apply_eq_sum_orderedFinpartition hΩu hΩu hφg_on hφf_on hg le_rfl
      hx y,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : OrderedFinpartition k ↦ 2 ≤ c.length)]
  congr 1
  · rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 2 k)
      (fun c hc ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hc).2, c.length_le⟩)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfilt : Finset.filter (fun c : OrderedFinpartition k ↦ c.length = j)
        (Finset.univ.filter (fun c : OrderedFinpartition k ↦ 2 ≤ c.length)) =
        Finset.univ.filter (fun c : OrderedFinpartition k ↦ c.length = j) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
    rw [hfilt]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc2 : 2 ≤ c.length := (Finset.mem_filter.mp hc).2 ▸ hj2
    rw [iteratedFDerivWithin_id_add_eq hΩu hc2 (le_trans (by exact_mod_cast c.length_le) hkm) f
      (hg hx)]
  · obtain ⟨c₀, hc₀_filt, hc₀_len⟩ := orderedFinpartition_length_one_unique (by omega : 1 ≤ k)
    rw [hc₀_filt, Finset.sum_singleton]
    exact compAlongOrderedFinpartition_length_one_apply hΩu hk hkm f g hg hx hc₀_len y

/-- Faà di Bruno operator-norm bound at every `x ∈ Ω` for the order-`k` (`2 ≤ k`) iterated Fréchet
derivative of `(compPerturb f g hg).extend` within `Ω`. -/
theorem norm_iteratedFDerivWithin_compPerturb_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hk : 2 ≤ k) (hkm : (k : ℕ∞) ≤ m) (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) {x : E} (hx : x ∈ Ω) :
    ‖iteratedFDerivWithin ℝ k (compPerturb f g hg).extend Ω x‖ ≤
      (1 + derivNorm 1 f) * derivNorm k g +
        ckNorm k f *
          ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ 2 ≤ c.length),
            ∏ i : Fin c.length,
              ‖iteratedFDerivWithin ℝ (c.partSize i) (fun y ↦ y + g.extend y) Ω x‖ := by
  let φf : E → E := fun y ↦ y + f.extend y
  let φg : E → E := fun y ↦ y + g.extend y
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have h1m : (1 : ℕ∞) ≤ m := le_trans (by exact_mod_cast (by omega : 1 ≤ k)) hkm
  have hφf_on : ContDiffOn ℝ (k : ℕ∞ω) φf Ω := contDiffOn_id.add (f.contDiffOn_extend.of_le hkm')
  have hφg_on : ContDiffOn ℝ (k : ℕ∞ω) φg Ω := contDiffOn_id.add (g.contDiffOn_extend.of_le hkm')
  rw [iteratedFDerivWithin_compPerturb_eq_comp hΩu hk hkm f g hg hx,
    iteratedFDerivWithin_comp (g := φf) (f := φg)
      (hφf_on.contDiffWithinAt (hg hx)) (hφg_on.contDiffWithinAt hx) hΩu hΩu hx hg le_rfl]
  let q := ftaylorSeriesWithin ℝ φf Ω (φg x)
  let p := ftaylorSeriesWithin ℝ φg Ω x
  change ‖∑ c : OrderedFinpartition k, q.compAlongOrderedFinpartition p c‖ ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : OrderedFinpartition k ↦ 2 ≤ c.length), add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨c₀, hc₀_filt, hc₀_len⟩ := orderedFinpartition_length_one_unique (by omega : 1 ≤ k)
    rw [hc₀_filt, Finset.sum_singleton]
    have hEq : q.compAlongOrderedFinpartition p c₀ =
        (ContinuousLinearMap.id ℝ E +
          fderivWithin ℝ f.extend Ω (x + g.extend x)).compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ k g.extend Ω x) := by
      ext y; exact compAlongOrderedFinpartition_length_one_apply hΩu hk hkm f g hg hx hc₀_len y
    rw [hEq]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    exact mul_le_mul ((norm_add_le _ _).trans
      (add_le_add ContinuousLinearMap.norm_id_le
        (norm_fderivWithin_le_derivNorm_one hΩ hΩu h1m f (hg hx))))
      (norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hkm g hx)
      (norm_nonneg _) (add_nonneg zero_le_one (derivNorm_nonneg 1 f))
  · refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc ↦ (c.norm_compAlongOrderedFinpartition_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    have hc2 : 2 ≤ c.length := (Finset.mem_filter.mp hc).2
    have hcm : (c.length : ℕ∞) ≤ m := le_trans (by exact_mod_cast c.length_le) hkm
    change ‖iteratedFDerivWithin ℝ c.length φf Ω (φg x)‖ ≤ ckNorm k f
    rw [iteratedFDerivWithin_id_add_eq hΩu hc2 hcm f (hg hx)]
    exact (norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hcm f (hg hx)).trans
      (derivNorm_le_ckNorm c.length_le f)

end CompPerturbFaaDiBruno

/-! ### 3. Unconditional Binary ($L = 2$) $C^k$ Composition Estimate -/

section BinaryCompositionEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞} {Ω : Set E}

private lemma prod_schroder_exp_eq {k : ℕ} (c : OrderedFinpartition k) (S : ℝ) :
    ∏ i : Fin c.length,
        ((Combinatorics.schroderFourth (c.partSize i) : ℝ) * Real.exp ((c.partSize i : ℝ) * S)) =
      (∏ i : Fin c.length, (Combinatorics.schroderFourth (c.partSize i) : ℝ)) *
        Real.exp ((k : ℝ) * S) := by
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul]
  congr 2; push_cast [← Nat.cast_sum]; rw [sum_partSize_eq c]

private lemma one_add_derivNorm_one_le_exp_mul {k : ℕ} (hk : 1 ≤ k)
    (f : CompactContDiffMap m Ω E) {S : ℝ} (hS : ckNorm k f ≤ S) :
    1 + derivNorm 1 f ≤ Real.exp ((k : ℝ) * S) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hS0 : 0 ≤ S := (ckNorm_nonneg k f).trans hS
  exact ((add_le_add le_rfl (derivNorm_le_ckNorm hk f)).trans
    ((add_comm 1 _).le.trans (Real.add_one_le_exp _))).trans
    (Real.exp_le_exp.mpr (hS.trans (le_mul_of_one_le_left hS0 hk1)))

private lemma sum_filter_orderedFinpartition_le {k : ℕ} (hk : 2 ≤ k) (S : ℝ)
    (g : CompactContDiffMap m Ω E) (x : E)
    (hfactor : ∀ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ 2 ≤ c.length),
      ∀ i : Fin c.length,
        ‖iteratedFDerivWithin ℝ (c.partSize i) (fun y ↦ y + g.extend y) Ω x‖ ≤
          (Combinatorics.schroderFourth (c.partSize i) : ℝ) *
            Real.exp ((c.partSize i : ℝ) * S)) :
    ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition k ↦ 2 ≤ c.length),
        ∏ i : Fin c.length,
          ‖iteratedFDerivWithin ℝ (c.partSize i) (fun y ↦ y + g.extend y) Ω x‖ ≤
      (Combinatorics.schroderFourth k : ℝ) * Real.exp ((k : ℝ) * S) := by
  refine (Finset.sum_le_sum fun c hc ↦ Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun i _ ↦ hfactor c hc i).trans_eq ?_
  rw [Finset.sum_congr rfl fun c _ ↦ prod_schroder_exp_eq c S, ← Finset.sum_mul,
    ← Combinatorics.schroderFourth_cast_eq_sum_orderedFinpartition hk]

private lemma combine_compPerturb_terms {k : ℕ} (hk : 2 ≤ k) (hkm : (k : ℕ∞) ≤ m)
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) {S S' : ℝ}
    (hS : S = S' + ckNorm k f) (hS0 : 0 ≤ S)
    (hg_le : derivNorm k g ≤
      (Combinatorics.schroderFourth k : ℝ) * Real.exp ((k : ℝ) * S') * S')
    (hfactor : ∀ x ∈ Ω, ∀ c ∈ Finset.univ.filter
        (fun c : OrderedFinpartition k ↦ 2 ≤ c.length), ∀ i : Fin c.length,
        ‖iteratedFDerivWithin ℝ (c.partSize i) (fun y ↦ y + g.extend y) Ω x‖ ≤
          (Combinatorics.schroderFourth (c.partSize i) : ℝ) *
            Real.exp ((c.partSize i : ℝ) * S)) :
    derivNorm k (compPerturb f g hg) ≤
      (Combinatorics.schroderFourth k : ℝ) * Real.exp ((k : ℝ) * S) * S := by
  have hf0 : 0 ≤ ckNorm k f := ckNorm_nonneg k f
  refine derivNorm_le_of_forall_le _
    (mul_nonneg (mul_nonneg (Combinatorics.schroderFourth_cast_pos k).le (Real.exp_nonneg _)) hS0)
    fun x hx ↦ (norm_iteratedFDerivWithin_compPerturb_le hΩ hΩu hk hkm f g hg hx).trans ?_
  have hterm1 : (1 + derivNorm 1 f) * derivNorm k g ≤
      (Combinatorics.schroderFourth k : ℝ) * Real.exp ((k : ℝ) * S) * S' :=
    (mul_le_mul (one_add_derivNorm_one_le_exp_mul (by omega : 1 ≤ k) f le_rfl) hg_le
      (derivNorm_nonneg _ _) (Real.exp_nonneg _)).trans_eq
      (by rw [hS, mul_add, Real.exp_add]; ring)
  have hterm2 : ckNorm k f * ∑ c ∈ Finset.univ.filter
      (fun c : OrderedFinpartition k ↦ 2 ≤ c.length), ∏ i : Fin c.length,
        ‖iteratedFDerivWithin ℝ (c.partSize i) (fun y ↦ y + g.extend y) Ω x‖ ≤
      (Combinatorics.schroderFourth k : ℝ) * Real.exp ((k : ℝ) * S) * ckNorm k f := by
    rw [mul_comm ((Combinatorics.schroderFourth k : ℝ) * Real.exp ((k : ℝ) * S)) (ckNorm k f)]
    exact mul_le_mul_of_nonneg_left (sum_filter_orderedFinpartition_le hk S g x (hfactor x hx)) hf0
  exact (add_le_add hterm1 hterm2).trans_eq (by rw [← mul_add, ← hS])

private lemma differentiableWithinAt_id_add_local (h1m : (1 : ℕ∞) ≤ m)
    (f : CompactContDiffMap m Ω E) {x : E} (hx : x ∈ Ω) :
    DifferentiableWithinAt ℝ (fun y ↦ y + f.extend y) Ω x := by
  have h1m' : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast h1m
  exact ((contDiffOn_id.add (f.contDiffOn_extend.of_le h1m')).differentiableOn one_ne_zero) x hx

/-- Unconditional order-`k` derivative seminorm estimate for a binary perturbation composition:
`derivNorm k (compPerturb f g hg) ≤ M_k * exp(k * (ckNorm k f + ckNorm k g)) *
(ckNorm k f + ckNorm k g)` for all `(k : ℕ∞) ≤ m`. -/
theorem derivNorm_compPerturb_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) :
    derivNorm k (compPerturb f g hg) ≤
      (Combinatorics.schroderFourth k : ℝ) *
        Real.exp ((k : ℝ) * (ckNorm k f + ckNorm k g)) * (ckNorm k f + ckNorm k g) := by
  match k with
  | 0 =>
    simpa [Combinatorics.schroderFourth_zero] using (derivNorm_zero_compPerturb_le hΩ f g hg).trans
      (add_le_add (derivNorm_le_ckNorm le_rfl f) (derivNorm_le_ckNorm le_rfl g))
  | 1 =>
    have h1m : (1 : ℕ∞) ≤ m := hkm
    let S : ℝ := ckNorm 1 f + ckNorm 1 g
    rw [Combinatorics.schroderFourth_one, Nat.cast_one, one_mul, one_mul]
    refine derivNorm_le_of_forall_le _
      (mul_nonneg (Real.exp_nonneg S) (add_nonneg (ckNorm_nonneg 1 f) (ckNorm_nonneg 1 g)))
      fun x hx ↦ ?_
    rw [norm_iteratedFDerivWithin_one _ (hΩu x hx)]
    let α₁ : E →L[ℝ] E := fderivWithin ℝ f.extend Ω (x + g.extend x)
    let α₂ : E →L[ℝ] E := fderivWithin ℝ g.extend Ω x
    have hsub : (compPerturb f g hg).extend =
        (fun y ↦ y + (compPerturb f g hg).extend y) - (id : E → E) := by ext y; simp
    have hfd : fderivWithin ℝ (compPerturb f g hg).extend Ω x =
        compPerturbCLMFin ![α₂, α₁] - ContinuousLinearMap.id ℝ E := by
      rw [hsub, fderivWithin_sub (hΩu x hx)
          (differentiableWithinAt_id_add_local h1m (compPerturb f g hg) hx)
          differentiableWithinAt_id, fderivWithin_id (hΩu x hx),
        fderivWithin_congr (id_add_extend_compPerturb_eqOn f g hg)
          (id_add_extend_compPerturb_eqOn f g hg hx),
        fderivWithin_comp x (differentiableWithinAt_id_add_local h1m f (hg hx))
          (differentiableWithinAt_id_add_local h1m g hx) hg (hΩu x hx),
        fderivWithin_id_add_eq hΩu h1m f (hg hx), fderivWithin_id_add_eq hΩu h1m g hx,
        compPerturbCLMFin_succ, compPerturbCLMFin_succ, compPerturbCLMFin_zero,
        ContinuousLinearMap.comp_id]; rfl
    have hclm := norm_prod_id_add_sub_id_le_mul_exp ![α₂, α₁]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hclm
    have hsum : ‖α₂‖ + ‖α₁‖ ≤ S := (add_comm ‖α₂‖ ‖α₁‖).trans_le (add_le_add
      ((norm_fderivWithin_le_derivNorm_one hΩ hΩu h1m f (hg hx)).trans
        (derivNorm_le_ckNorm le_rfl f))
      ((norm_fderivWithin_le_derivNorm_one hΩ hΩu h1m g hx).trans (derivNorm_le_ckNorm le_rfl g)))
    rw [hfd]
    exact hclm.trans (mul_le_mul (Real.exp_le_exp.mpr hsum) hsum
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg S))
  | n + 2 =>
    let S : ℝ := ckNorm (n + 2) f + ckNorm (n + 2) g
    have hf0 : 0 ≤ ckNorm (n + 2) f := ckNorm_nonneg (n + 2) f
    have hg0 : 0 ≤ ckNorm (n + 2) g := ckNorm_nonneg (n + 2) g
    have hdg_le : derivNorm (n + 2) g ≤
        (Combinatorics.schroderFourth (n + 2) : ℝ) *
          Real.exp (((n + 2 : ℕ) : ℝ) * ckNorm (n + 2) g) * ckNorm (n + 2) g := by
      have hM := Combinatorics.one_le_schroderFourth_cast (n + 2)
      have hexp := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg (n + 2)) hg0)
      exact (derivNorm_le_ckNorm le_rfl g).trans ((by ring : ckNorm (n + 2) g =
        1 * 1 * ckNorm (n + 2) g).le.trans (by gcongr))
    refine combine_compPerturb_terms (by omega : 2 ≤ n + 2) hkm hΩ hΩu f g hg (add_comm _ _)
      (add_nonneg hf0 hg0) hdg_le fun x hx c _ i ↦ ?_
    have hpos : 1 ≤ c.partSize i := c.partSize_pos i
    have hle := c.partSize_le i
    have h1m : (1 : ℕ∞) ≤ m := le_trans (by exact_mod_cast (by omega : 1 ≤ n + 2)) hkm
    rcases eq_or_lt_of_le hpos with h1 | h2
    · rw [← h1, norm_iteratedFDerivWithin_one _ (hΩu x hx)]
      simpa [Combinatorics.schroderFourth_one] using
        (norm_fderivWithin_id_add_le hΩ hΩu h1m g hx).trans
          (one_add_derivNorm_one_le_exp_mul (k := 1) le_rfl g
            ((ckNorm_mono (by omega : 1 ≤ n + 2) g).trans (le_add_of_nonneg_left hf0)))
    · have hrm : (c.partSize i : ℕ∞) ≤ m := le_trans (by exact_mod_cast hle) hkm
      rw [iteratedFDerivWithin_id_add_eq hΩu h2 hrm g hx]
      have hdg := (norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hrm g hx).trans
        (derivNorm_le_ckNorm hle g)
      have hge1 : (1 : ℝ) ≤ (c.partSize i : ℝ) := by exact_mod_cast hpos
      have hexp : ckNorm (n + 2) g ≤ Real.exp ((c.partSize i : ℝ) * S) :=
        ((le_mul_of_one_le_left hg0 hge1).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hf0) (by positivity))).trans
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      have hM := Combinatorics.one_le_schroderFourth_cast (c.partSize i)
      exact (hdg.trans hexp).trans ((one_mul _).symm.le.trans (by gcongr))

/-- Unconditional two-factor $C^k$ composition estimate: for every `k : ℕ` with `(k : ℕ∞) ≤ m`
and `f g : CompactContDiffMap m Ω E` with `MapsTo (fun x ↦ x + g.extend x) Ω Ω`,
`ckNorm k (compPerturb f g hg) ≤ M_k * exp(k * (ckNorm k f + ckNorm k g)) *
(ckNorm k f + ckNorm k g)`. -/
theorem ckNorm_compPerturb_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) :
    ckNorm k (compPerturb f g hg) ≤
      (Combinatorics.schroderFourth k : ℝ) *
        Real.exp ((k : ℝ) * (ckNorm k f + ckNorm k g)) * (ckNorm k f + ckNorm k g) := by
  rw [ckNorm_le_iff]; intro j hj
  have hjm : (j : ℕ∞) ≤ m := le_trans (by exact_mod_cast hj) hkm
  have hsum_le : ckNorm j f + ckNorm j g ≤ ckNorm k f + ckNorm k g :=
    add_le_add (ckNorm_mono hj f) (ckNorm_mono hj g)
  have hsum_0 : 0 ≤ ckNorm j f + ckNorm j g := add_nonneg (ckNorm_nonneg j f) (ckNorm_nonneg j g)
  have hM := Combinatorics.monotone_schroderFourth_cast hj
  have hexp := Real.exp_le_exp.mpr
    (mul_le_mul (Nat.cast_le.mpr hj) hsum_le hsum_0 (Nat.cast_nonneg k))
  exact (derivNorm_compPerturb_le hΩ hΩu hjm f g hg).trans (mul_le_mul
    (mul_le_mul hM hexp (Real.exp_nonneg _) (Combinatorics.schroderFourth_cast_pos k).le)
    hsum_le hsum_0 (mul_nonneg (Combinatorics.schroderFourth_cast_pos k).le (Real.exp_nonneg _)))

/-- Unconditional $L = 2$ specialization of `compPerturbFin` without the unit-sum restriction. -/
theorem ckNorm_compPerturbFin_two_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f : Fin 2 → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin 2, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    ckNorm k (compPerturbFin f hf) ≤
      (Combinatorics.schroderFourth k : ℝ) *
        Real.exp ((k : ℝ) * ∑ j : Fin 2, ckNorm k (f j)) * ∑ j : Fin 2, ckNorm k (f j) := by
  rw [compPerturbFin_two, Fin.sum_univ_two, add_comm (ckNorm k (f 0))]
  exact ckNorm_compPerturb_le hΩ hΩu hkm (f 1) (f 0) (hf 0)

end BinaryCompositionEstimate

/-! ### 4. Full $L$-Factor Multiple-Composition $C^k$ Estimate -/

section IteratedCompositionEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞} {Ω : Set E}

/-- General multiple-composition $C^k$ estimate: for every `k : ℕ` with `(k : ℕ∞) ≤ m`, every
`L : ℕ`, and every tuple `f : Fin L → CompactContDiffMap m Ω E` satisfying
`∀ j, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω` and `∑ j, ckNorm k (f j) ≤ 1`,
`ckNorm k (compPerturbFin f hf) ≤ M_k * exp(k * ∑ j, ckNorm k (f j)) * ∑ j, ckNorm k (f j)`. -/
theorem ckNorm_compPerturbFin_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f hf) ≤
      (Combinatorics.schroderFourth k : ℝ) *
        Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j)) * ∑ j : Fin L, ckNorm k (f j) := by
  suffices hmain : ∀ k : ℕ, (k : ℕ∞) ≤ m → ∀ {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
      (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω),
      ∑ j : Fin L, ckNorm k (f j) ≤ 1 →
      ckNorm k (compPerturbFin f hf) ≤
        (Combinatorics.schroderFourth k : ℝ) *
          Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j)) * ∑ j : Fin L, ckNorm k (f j) from
    hmain k hkm f hf hsum
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    match k with
    | 0 =>
      intro _ L f hf _
      simpa [Combinatorics.schroderFourth_zero] using ckNorm_zero_compPerturbFin_le hΩ f hf
    | 1 =>
      intro h1m L f hf _
      simpa [Combinatorics.schroderFourth_one] using
        ckNorm_one_compPerturbFin_le_mul_exp hΩ hΩu h1m f hf
    | n + 2 =>
      intro hkm L
      induction L with
      | zero => intro f hf _; simp
      | succ L ihL =>
        intro f hf hsum
        let f' : Fin L → CompactContDiffMap m Ω E := fun j ↦ f j.castSucc
        let hf' : ∀ j : Fin L, MapsTo (fun y ↦ y + (f' j).extend y) Ω Ω := fun j ↦ hf j.castSucc
        let g := compPerturbFin f' hf'
        let hg := mapsTo_id_add_compPerturbFin f' hf'
        let fL := f (Fin.last L)
        let S' : ℝ := ∑ j : Fin L, ckNorm (n + 2) (f' j)
        let S : ℝ := ∑ j : Fin (L + 1), ckNorm (n + 2) (f j)
        have hS_eq : S = S' + ckNorm (n + 2) fL := Fin.sum_univ_castSucc _
        have hS'_0 : 0 ≤ S' := Finset.sum_nonneg fun j _ ↦ ckNorm_nonneg _ (f' j)
        have hfL_0 : 0 ≤ ckNorm (n + 2) fL := ckNorm_nonneg _ fL
        have hS0 : 0 ≤ S := (add_nonneg hS'_0 hfL_0).trans_eq hS_eq.symm
        have hS'_le_S : S' ≤ S := hS_eq ▸ le_add_of_nonneg_right hfL_0
        have hS'_le_1 : S' ≤ 1 := hS'_le_S.trans hsum
        have hihL := ihL f' hf' hS'_le_1
        rw [ckNorm_le_iff]; intro j hj
        rcases lt_or_eq_of_le hj with hj_lt | rfl
        · let Sj : ℝ := ∑ i : Fin (L + 1), ckNorm j (f i)
          have hSj_0 : 0 ≤ Sj := Finset.sum_nonneg fun i _ ↦ ckNorm_nonneg j (f i)
          have hSj_le_S : Sj ≤ S := Finset.sum_le_sum fun i _ ↦ ckNorm_mono hj (f i)
          have h_ih := ihk j hj_lt (le_trans (by exact_mod_cast hj) hkm) f hf (hSj_le_S.trans hsum)
          have hM := Combinatorics.monotone_schroderFourth_cast hj
          have hexp := Real.exp_le_exp.mpr
            (mul_le_mul (Nat.cast_le.mpr hj) hSj_le_S hSj_0 (Nat.cast_nonneg _))
          exact (derivNorm_le_ckNorm le_rfl _).trans (h_ih.trans (mul_le_mul
            (mul_le_mul hM hexp (Real.exp_nonneg _) (Combinatorics.schroderFourth_cast_pos _).le)
            hSj_le_S hSj_0 (mul_nonneg (Combinatorics.schroderFourth_cast_pos _).le
              (Real.exp_nonneg _))))
        · rw [compPerturbFin_succ]
          refine combine_compPerturb_terms (by omega : 2 ≤ n + 2) hkm hΩ hΩu fL g hg hS_eq hS0
            ((derivNorm_le_ckNorm le_rfl g).trans hihL) fun x hx c hc i ↦ ?_
          have hc2 : 2 ≤ c.length := (Finset.mem_filter.mp hc).2
          have hpos : 1 ≤ c.partSize i := c.partSize_pos i
          have hr_lt := partSize_lt_of_two_le_length hc2 i
          have h1m : (1 : ℕ∞) ≤ m := le_trans (by exact_mod_cast (by omega : 1 ≤ n + 2)) hkm
          rcases eq_or_lt_of_le hpos with h1 | h2
          · rw [← h1, norm_iteratedFDerivWithin_one _ (hΩu x hx)]
            have hprod : ‖fderivWithin ℝ (fun y ↦ y + g.extend y) Ω x‖ ≤
                ∏ l : Fin L, (1 + ckNorm (n + 2) (f' l)) :=
              (norm_fderivWithin_id_add_compPerturbFin_le hΩ hΩu h1m f' hf' hx).trans
                (Finset.prod_le_prod₀
                  (fun l _ ↦ add_nonneg zero_le_one (derivNorm_nonneg 1 (f' l)))
                  fun l _ ↦ add_le_add le_rfl (derivNorm_le_ckNorm (by omega : 1 ≤ n + 2) (f' l)))
            have hexp : ∏ l : Fin L, (1 + ckNorm (n + 2) (f' l)) ≤ Real.exp ((1 : ℝ) * S) := by
              rw [one_mul]
              exact (prod_one_add_le_exp_sum Finset.univ (fun l ↦ ckNorm (n + 2) (f' l))
                fun l _ ↦ ckNorm_nonneg _ (f' l)).trans (Real.exp_le_exp.mpr hS'_le_S)
            simpa [Combinatorics.schroderFourth_one] using hprod.trans hexp
          · have hrm : (c.partSize i : ℕ∞) ≤ m := le_trans (by exact_mod_cast hr_lt.le) hkm
            rw [iteratedFDerivWithin_id_add_eq hΩu h2 hrm g hx]
            let r := c.partSize i
            let Sr' : ℝ := ∑ l : Fin L, ckNorm r (f' l)
            have hSr'_0 : 0 ≤ Sr' := Finset.sum_nonneg fun l _ ↦ ckNorm_nonneg r (f' l)
            have hSr'_le_S' : Sr' ≤ S' := Finset.sum_le_sum fun l _ ↦ ckNorm_mono hr_lt.le (f' l)
            have h_ih := ihk r hr_lt hrm f' hf' (hSr'_le_S'.trans hS'_le_1)
            have hdg := (norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hrm g hx).trans
              (derivNorm_le_ckNorm le_rfl g)
            have hexp := Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hSr'_le_S'.trans hS'_le_S) (Nat.cast_nonneg r))
            exact (hdg.trans h_ih).trans ((mul_le_mul
              (mul_le_mul_of_nonneg_left hexp (Combinatorics.schroderFourth_cast_pos r).le)
              (hSr'_le_S'.trans hS'_le_1) hSr'_0
              (mul_nonneg (Combinatorics.schroderFourth_cast_pos r).le
                (Real.exp_nonneg _))).trans_eq (mul_one _))

/-- Uniform exponential multiple-composition $C^k$ estimate: under the hypotheses of
`ckNorm_compPerturbFin_le`,
`ckNorm k (compPerturbFin f hf) ≤ M_k * exp k * ∑ j, ckNorm k (f j)`. -/
theorem ckNorm_compPerturbFin_le_exp (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f hf) ≤
      (Combinatorics.schroderFourth k : ℝ) * Real.exp (k : ℝ) * ∑ j : Fin L, ckNorm k (f j) := by
  refine (ckNorm_compPerturbFin_le hΩ hΩu hkm f hf hsum).trans ?_
  have hk_mul : (k : ℝ) * ∑ j : Fin L, ckNorm k (f j) ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)).trans_eq (mul_one _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_mul)
      (Combinatorics.schroderFourth_cast_pos k).le)
    (Finset.sum_nonneg fun j _ ↦ ckNorm_nonneg k (f j))

/-- Multiple-composition $C^k$ displacement bound for an ordered product of $C^m$
self-diffeomorphisms `φ : Fin L → CompactDiffeomorph m Ω` satisfying
`∑ j, ckNorm k (kappa (φ j)) ≤ 1`. -/
theorem ckNorm_kappa_prod_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ} (φ : Fin L → CompactDiffeomorph m Ω)
    (hsum : ∑ j : Fin L, ckNorm k (kappa (φ j)) ≤ 1) :
    ckNorm k (kappa (List.ofFn φ).reverse.prod) ≤
      (Combinatorics.schroderFourth k : ℝ) *
        Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (kappa (φ j))) *
        ∑ j : Fin L, ckNorm k (kappa (φ j)) := by
  rw [kappa_prod_eq_compPerturbFin]
  exact ckNorm_compPerturbFin_le hΩ hΩu hkm (fun j ↦ kappa (φ j))
    (fun j ↦ mapsTo_id_add_kappa (φ j)) hsum

/-- General multiple-composition $C^k$ estimate on a compact convex body `Ω` with nonempty
interior. -/
theorem ckNorm_compPerturbFin_le_of_convex (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ}
    (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f hf) ≤
      (Combinatorics.schroderFourth k : ℝ) *
        Real.exp ((k : ℝ) * ∑ j : Fin L, ckNorm k (f j)) * ∑ j : Fin L, ckNorm k (f j) :=
  ckNorm_compPerturbFin_le hΩc (uniqueDiffOn_convex hΩv hΩi) hkm f hf hsum

/-- Uniform exponential multiple-composition $C^k$ estimate on a compact convex body `Ω` with
nonempty interior. -/
theorem ckNorm_compPerturbFin_le_exp_of_convex (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {L : ℕ}
    (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω)
    (hsum : ∑ j : Fin L, ckNorm k (f j) ≤ 1) :
    ckNorm k (compPerturbFin f hf) ≤
      (Combinatorics.schroderFourth k : ℝ) * Real.exp (k : ℝ) * ∑ j : Fin L, ckNorm k (f j) :=
  ckNorm_compPerturbFin_le_exp hΩc (uniqueDiffOn_convex hΩv hΩi) hkm f hf hsum

end IteratedCompositionEstimate

end Papers.arxiv_2207_11141

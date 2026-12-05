module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring
public import Papers.arxiv_2206_00986.Subalgebras
import Papers.arxiv_2206_00986.BanachAlgebra
import Papers.arxiv_2206_00986.VariationFactor

/-!
# Subsets of the Real Line and Functions Constant on Lines

Comparison between planar bounded variation and classical one-dimensional bounded variation on
subsets of the real axis, contractive extension of functions constant on lines orthogonal to a
planar line, an explicit three-point example showing strict variation drop under extension from a
line projection, and stability of `𝒫₂` and `AC` under constant-on-lines extensions
(`arXiv:2206.00986v1`).

## Main declarations

* `ePlanarVar_ofReal_image_eq_eVariationOn`, `ePlanarVar_ofReal_image_re_eq_eVariationOn`,
  `ofReal_mem_of_im_eq_zero`, `ePlanarVar_eq_eVariationOn_of_im_eq_zero`,
  `memPlanarBV_ofReal_image_iff`, `memPlanarBV_iff_boundedVariationOn_of_im_eq_zero`,
  `PlanarBV.realSetAlgEquiv`, `PlanarBV.realSetLIE`,
  `PlanarBV.ofImEqZeroAlgEquiv`, `PlanarBV.ofImEqZeroLIE`:
  agreement of `ePlanarVar` with `eVariationOn` on real subsets and isometric `ℝ`-algebra
  isomorphisms with `BoundedVariationFun s ℂ`.
* `extAlongLine`, `eSupNorm_extAlongLine`, `ePlanarVar_extAlongLine_le`, `eBVNorm_extAlongLine_le`,
  `PlanarBV.extAlongLine`, `PlanarBV.extAlongLineCLM`, `realProjSet`,
  `realAxis_proj_image_eq_realProjSet`, `extRealAxis`, `PlanarBV.extRealAxis`,
  `PlanarBV.extRealAxisCLM`:
  constant-on-lines extensions preserving uniform norm and contracting variation and `BV` norm.
* `vTripleSet`, `vTripleBaseFun`, `vTripleBaseBV`, `ePlanarVar_vTripleBaseFun`,
  `ePlanarVar_extRealAxis_vTripleBaseFun`, `ePlanarVar_extRealAxis_vTripleBaseFun_lt`,
  `variation_vTripleBaseBV`, `variation_extRealAxis_vTripleBaseBV`,
  `variation_extRealAxis_vTripleBaseBV_lt`:
  three-point example `σ = {-1 + i, 0, 1 + i}` with `var(u, σ_ℝ) = 2` and `var(û, σ) = 1 < 2`.
* `PlanarLine.isBounded_image_proj`, `isBounded_realProjSet`,
  `PlanarBV.extAlongLine_mem_polySubalgebra`, `PlanarBV.extAlongLine_mem_planarAC`,
  `PlanarBV.extRealAxis_mem_polySubalgebra`, `PlanarBV.extRealAxis_mem_planarAC`:
  constant-on-lines extensions carry `𝒫₂` into `𝒫₂` and `AC` into `AC` on bounded planar sets.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`):
  * `varreal` and Section 2.4: `ePlanarVar_ofReal_image_eq_eVariationOn`,
    `ePlanarVar_ofReal_image_re_eq_eVariationOn`, `ePlanarVar_eq_eVariationOn_of_im_eq_zero`,
    `memPlanarBV_ofReal_image_iff`, `memPlanarBV_iff_boundedVariationOn_of_im_eq_zero`,
    `PlanarBV.realSetAlgEquiv`, `PlanarBV.realSetLIE`,
    `PlanarBV.ofImEqZeroAlgEquiv`, `PlanarBV.ofImEqZeroLIE`.
  * `ext-1var` and Section 2.5: `extAlongLine`, `eSupNorm_extAlongLine`,
    `ePlanarVar_extAlongLine_le`, `eBVNorm_extAlongLine_le`, `PlanarBV.extAlongLine`,
    `PlanarBV.extAlongLineCLM`, `realProjSet`, `realAxis_proj_image_eq_realProjSet`,
    `extRealAxis`, `PlanarBV.extRealAxis`, `PlanarBV.extRealAxisCLM`, `vTripleSet`,
    `vTripleBaseFun`, `vTripleBaseBV`, `ePlanarVar_vTripleBaseFun`,
    `ePlanarVar_extRealAxis_vTripleBaseFun`, `ePlanarVar_extRealAxis_vTripleBaseFun_lt`,
    `variation_vTripleBaseBV`, `variation_extRealAxis_vTripleBaseBV`,
    `variation_extRealAxis_vTripleBaseBV_lt`.
  * `ac-ext1`: `PlanarLine.isBounded_image_proj`, `isBounded_realProjSet`,
    `PlanarBV.extAlongLine_mem_polySubalgebra`, `PlanarBV.extAlongLine_mem_planarAC`,
    `PlanarBV.extRealAxis_mem_polySubalgebra`, `PlanarBV.extRealAxis_mem_planarAC`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Planar variation on subsets of the real line -/

/-- For `z ∈ Complex.ofReal '' s`, its real part `z.re` belongs to `s`. -/
theorem re_mem_of_mem_ofReal_image {s : Set ℝ} {z : ℂ} (hz : z ∈ Complex.ofReal '' s) :
    z.re ∈ s := by
  obtain ⟨x, hx, rfl⟩ := hz
  simpa using hx

/-- For `z ∈ Complex.ofReal '' s`, `(z.re : ℂ) = z`. -/
theorem ofReal_re_eq_of_mem_ofReal_image {s : Set ℝ} {z : ℂ}
    (hz : z ∈ Complex.ofReal '' s) : (z.re : ℂ) = z := by
  obtain ⟨x, _, rfl⟩ := hz
  simp

/-- If `σ ⊆ ℂ` lies on the real axis (`∀ z ∈ σ, z.im = 0`), then `(x : ℂ) ∈ σ` for every
`x ∈ Complex.re '' σ`. -/
theorem ofReal_mem_of_im_eq_zero {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0) {x : ℝ}
    (hx : x ∈ Complex.re '' σ) : (x : ℂ) ∈ σ := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hz_eq : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hσR z hz]
  exact hz_eq.symm ▸ hz

private lemma vfLine_vertical_le_one_of_strictMonoOn {n : ℕ} {u : ℕ → ℝ}
    (hu : StrictMonoOn u (Iic n)) (r : ℝ) :
    vfLine (List.ofFn fun k : Fin (n + 1) ↦ (u k.val : ℂ)) (PlanarLine.vertical r) ≤ 1 := by
  classical
  set L : List ℂ := List.ofFn fun k : Fin (n + 1) ↦ (u k.val : ℂ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show L = [(u 0 : ℂ)] by simp [L], vfLine_singleton]; split_ifs <;> omega
  · have hL_len : L.length = n + 1 := List.length_ofFn
    rw [vfLine_eq_card_filter (by omega), Finset.card_le_one]
    have hlt_step : ∀ j : Fin (L.length - 1), u j.val < u (j.val + 1) := fun j ↦
      hu (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (Nat.lt_succ_self j.val)
    have hcross_right : ∀ j : Fin (L.length - 1),
        IsCrossingSegment L (PlanarLine.vertical r) j.val → r ≤ u (j.val + 1) := by
      intro j hj; rw [isCrossingSegment_iff] at hj
      obtain ⟨_, h1 | ⟨_, h2⟩ | ⟨_, h3⟩⟩ := hj
      · rw [PlanarLine.vertical_sOppSide_iff] at h1
        simp only [L, List.getElem_ofFn, Complex.ofReal_re] at h1
        have := hlt_step j; by_contra!; nlinarith
      · rw [PlanarLine.mem_vertical] at h2
        simp only [L, List.getElem_ofFn, Complex.ofReal_re] at h2; linarith [hlt_step j]
      · rw [PlanarLine.mem_vertical] at h3
        simp only [L, List.getElem_ofFn, Complex.ofReal_re] at h3; linarith
    have hcross_left : ∀ j : Fin (L.length - 1), j.val ≠ 0 →
        IsCrossingSegment L (PlanarLine.vertical r) j.val → u j.val < r := by
      intro j hj0 hj; rw [isCrossingSegment_iff] at hj
      obtain ⟨_, h1 | ⟨h0, _⟩ | ⟨_, h3⟩⟩ := hj
      · rw [PlanarLine.vertical_sOppSide_iff] at h1
        simp only [L, List.getElem_ofFn, Complex.ofReal_re] at h1
        have := hlt_step j; by_contra!; nlinarith
      · exact absurd h0 hj0
      · rw [PlanarLine.mem_vertical] at h3
        simp only [L, List.getElem_ofFn, Complex.ofReal_re] at h3; linarith [hlt_step j]
    have hnot_lt : ∀ x y : Fin (L.length - 1),
        IsCrossingSegment L (PlanarLine.vertical r) x.val →
        IsCrossingSegment L (PlanarLine.vertical r) y.val → ¬ x < y := by
      intro x y hx hy hxy
      have hxy' : x.val < y.val := hxy
      have hmono : u (x.val + 1) ≤ u y.val :=
        hu.monotoneOn (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (by omega)
      linarith [hcross_right x hx, hcross_left y (by omega) hy]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact le_antisymm (not_lt.mp (hnot_lt b a hb.2 ha.2)) (not_lt.mp (hnot_lt a b ha.2 hb.2))

private lemma vf_ofFn_strictMonoOn_eq_one {n : ℕ} {u : ℕ → ℝ} (hu : StrictMonoOn u (Iic n)) :
    vf (List.ofFn fun k : Fin (n + 1) ↦ (u k.val : ℂ)) = 1 := by
  set L : List ℂ := List.ofFn fun k : Fin (n + 1) ↦ (u k.val : ℂ)
  have hne : L ≠ [] := by simp [L]
  have him : ∀ z ∈ L, z.im = 0 := by
    intro z hz; rw [List.mem_ofFn] at hz; obtain ⟨k, rfl⟩ := hz; simp
  obtain ⟨r, hr⟩ := exists_vertical_vfLine_eq_vf_of_im_eq_zero hne him
  exact le_antisymm (hr ▸ vfLine_vertical_le_one_of_strictMonoOn hu r) (one_le_vf_of_ne_nil hne)

private lemma cvar_ofFn {σ : Set ℂ} (f : σ → ℂ) {n : ℕ} (v : Fin (n + 1) → σ) :
    cvar f (List.ofFn v) = ∑ i : Fin n, ‖f (v i.succ) - f (v i.castSucc)‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, cvar_cons_cons, ← List.ofFn_succ (f := fun i ↦ v i.succ),
      ih (fun i ↦ v i.succ), Fin.sum_univ_succ]
    rfl

private lemma eVariationOn_le_ePlanarVar_ofReal_image {s : Set ℝ}
    (f : ↥(Complex.ofReal '' s) → ℂ) :
    eVariationOn (fun x : s ↦ f ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩) Set.univ ≤ ePlanarVar f := by
  let ι : s → ↥(Complex.ofReal '' s) := fun x ↦ ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩
  set fR : s → ℂ := fun x ↦ f (ι x)
  rw [eVariationOn.eVariationOn_eq_strictMonoOn fR Set.univ]
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  let S : List ↥(Complex.ofReal '' s) := List.ofFn fun k : Fin (n + 1) ↦ ι (u k.val)
  have hS_ne : S ≠ [] := by simp [S]
  have hmap : S.map Subtype.val = List.ofFn fun k : Fin (n + 1) ↦ ((u k.val).1 : ℂ) := by
    simp [S, ι, List.map_ofFn, Function.comp_def]
  have hu_val : StrictMonoOn (fun k ↦ (u k).1) (Iic n) := fun i hi j hj hij ↦ hu hi hj hij
  have hvf : vf (S.map Subtype.val) = 1 := hmap ▸ vf_ofFn_strictMonoOn_eq_one hu_val
  have hsum_eq : (∑ i ∈ Finset.range n, edist (fR (u (i + 1))) (fR (u i))) =
      ENNReal.ofReal (cvar f S) := by
    rw [ ← Fin.sum_univ_eq_sum_range]
    have hterm : ∀ i : Fin n, edist (fR (u (i.val + 1))) (fR (u i.val)) =
        ENNReal.ofReal ‖fR (u (i.val + 1)) - fR (u i.val)‖ := fun _ ↦ by
      rw [edist_dist, dist_eq_norm]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    congr 1
    rw [show S = List.ofFn (fun k : Fin (n + 1) ↦ ι (u k.val)) from rfl, cvar_ofFn]
    rfl
  rw [hsum_eq, show cvar f S = cvar f S / (vf (S.map Subtype.val) : ℝ) by rw [hvf]; simp]
  exact ofReal_cvar_div_vf_le_ePlanarVar f hS_ne

private lemma norm_sub_le_sum_sorted {s : Set ℝ} (g : s → ℂ) {P : List s}
    (hP_sorted : P.SortedLT) {x y : s} (hx : x ∈ P) (hy : y ∈ P) :
    ‖g y - g x‖ ≤ ∑ k : Fin (P.length - 1),
      if min x y ≤ P[k.val] ∧ P[k.val + 1] ≤ max x y then ‖g P[k.val + 1] - g P[k.val]‖ else 0 := by
  have hP_strict : ∀ ⦃p q : Fin P.length⦄, p < q → P[p.val] < P[q.val] :=
    fun _ _ hpq ↦ hP_sorted.pairwise.rel_get_of_lt hpq
  have hP_mono : ∀ ⦃p q : Fin P.length⦄, p ≤ q → P[p.val] ≤ P[q.val] := fun _ _ hpq ↦
    hpq.eq_or_lt.elim (fun h ↦ (getElem_congr_idx (congrArg Fin.val h)).le)
      (fun h ↦ (hP_strict h).le)
  let lo : s := min x y
  let hi : s := max x y
  have hlo_mem : lo ∈ P := by
    rcases min_choice x y with h | h <;> { dsimp [lo]; rw [h]; assumption }
  have hhi_mem : hi ∈ P := by
    rcases max_choice x y with h | h <;> { dsimp [hi]; rw [h]; assumption }
  obtain ⟨p, hp_lt, hp⟩ := List.getElem_of_mem hlo_mem
  obtain ⟨q, hq_lt, hq⟩ := List.getElem_of_mem hhi_mem
  have hpq : p ≤ q := by
    by_contra hlt
    have hqp : (⟨q, hq_lt⟩ : Fin P.length) < ⟨p, hp_lt⟩ := Nat.lt_of_not_le hlt
    exact not_le_of_gt (hp ▸ hq ▸ hP_strict hqp : hi < lo) min_le_max
  have hfilter : ∀ k : Fin (P.length - 1),
      (lo ≤ P[k.val] ∧ P[k.val + 1] ≤ hi) ↔ (p ≤ k.val ∧ k.val + 1 ≤ q) := fun k ↦
    ⟨fun ⟨h1, h2⟩ ↦
      ⟨by
        by_contra h
        have hlt : (⟨k.val, by omega⟩ : Fin _) < ⟨p, hp_lt⟩ := Nat.lt_of_not_le h
        exact not_lt_of_ge h1 (hp ▸ hP_strict hlt),
       by
        by_contra h
        have hlt : (⟨q, hq_lt⟩ : Fin _) < ⟨k.val + 1, by omega⟩ := Nat.lt_of_not_le h
        exact not_lt_of_ge h2 (hq ▸ hP_strict hlt)⟩,
     fun ⟨h1, h2⟩ ↦
      ⟨hp ▸ hP_mono (show (⟨p, hp_lt⟩ : Fin _) ≤ ⟨k.val, by omega⟩ from h1),
       hq ▸ hP_mono (show (⟨k.val + 1, by omega⟩ : Fin _) ≤ ⟨q, hq_lt⟩ from h2)⟩⟩
  have htele : ∀ (n : ℕ) (hn : n < P.length) (hpn : p ≤ n),
      ‖g P[n] - g P[p]‖ ≤ ∑ k : Fin (P.length - 1),
        if p ≤ k.val ∧ k.val + 1 ≤ n then ‖g P[k.val + 1] - g P[k.val]‖ else 0 := by
    intro n hn hpn
    induction n, hpn using Nat.le_induction with
    | base =>
      rw [sub_self, norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    | succ n hpn' ih =>
      have ih' := ih (by omega)
      have hsplit : ∀ k : Fin (P.length - 1),
          (if p ≤ k.val ∧ k.val + 1 ≤ n + 1 then ‖g P[k.val + 1] - g P[k.val]‖ else 0) =
            (if p ≤ k.val ∧ k.val + 1 ≤ n then ‖g P[k.val + 1] - g P[k.val]‖ else 0) +
              (if k.val = n then ‖g P[k.val + 1] - g P[k.val]‖ else 0) := fun k ↦ by
        by_cases hk : k.val = n
        · subst hk; simp [hpn']
        · simp only [hk, ↓reduceIte, add_zero]
          exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsingle : (∑ k : Fin (P.length - 1),
          if k.val = n then ‖g P[k.val + 1] - g P[k.val]‖ else 0) =
          ‖g P[n + 1] - g P[n]‖ := by
        rw [Finset.sum_eq_single ⟨n, by omega⟩]
        · simp
        · intro k _ hk; simp [show k.val ≠ n from fun h ↦ hk (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle]
      have htri : ‖g P[n + 1] - g P[p]‖ ≤ ‖g P[n] - g P[p]‖ + ‖g P[n + 1] - g P[n]‖ := by
        simpa [sub_add_sub_cancel'] using norm_add_le (g P[n] - g P[p]) (g P[n + 1] - g P[n])
      linarith
  have hnorm_lohi : ‖g y - g x‖ = ‖g hi - g lo‖ := by
    rcases le_total x y with hxy | hyx
    · dsimp [lo, hi]; rw [min_eq_left hxy, max_eq_right hxy]
    · dsimp [lo, hi]; rw [min_eq_right hyx, max_eq_left hyx, norm_sub_rev]
  rw [hnorm_lohi, ← hq, ← hp]
  exact (htele q hq_lt hpq).trans_eq (Finset.sum_congr rfl fun k _ ↦
    ite_congr (propext (hfilter k)).symm (fun _ ↦ rfl) (fun _ ↦ rfl))

private lemma ePlanarVar_ofReal_image_le_eVariationOn {s : Set ℝ}
    (f : ↥(Complex.ofReal '' s) → ℂ) :
    ePlanarVar f ≤
      eVariationOn (fun x : s ↦ f ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩) Set.univ := by
  classical
  let ι : s → ↥(Complex.ofReal '' s) := fun x ↦ ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩
  let ρ : ↥(Complex.ofReal '' s) → s := fun z ↦ ⟨z.1.re, re_mem_of_mem_ofReal_image z.2⟩
  have hιρ : ∀ z, ι (ρ z) = z := fun z ↦ Subtype.ext (ofReal_re_eq_of_mem_ofReal_image z.2)
  set fR : s → ℂ := fun x ↦ f (ι x)
  have hf_eq : ∀ z, f z = fR (ρ z) := fun z ↦ congrArg f (hιρ z).symm
  refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
  rcases S with _ | ⟨z₀, _ | ⟨z₁, rest⟩⟩
  · exact absurd rfl hS
  · simp
  · set S' : List ↥(Complex.ofReal '' s) := z₀ :: z₁ :: rest
    have hS'_len : 2 ≤ S'.length := by simp [S']
    let m : ℕ := S'.length - 1
    have hm_eq : m + 1 = S'.length := by dsimp [m]; omega
    let x : Fin (m + 1) → s := fun i ↦ ρ (S'[i.val]'(by omega))
    let pts : Finset s := Finset.univ.image x
    let P : List s := pts.sort (· ≤ ·)
    have hP_sorted : P.SortedLT := pts.sortedLT_sort
    have hP_mem : ∀ i : Fin (m + 1), x i ∈ P := fun i ↦
      (pts.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
    have hP_pos : 0 < P.length := List.length_pos_of_mem (hP_mem 0)
    have hcvar_x : cvar f S' = ∑ j : Fin m, ‖fR (x j.succ) - fR (x j.castSucc)‖ := by
      rw [cvar_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf_eq, hf_eq]
      rfl
    have hcross_le : ∀ k : Fin (P.length - 1),
        (Finset.univ.filter fun j : Fin m ↦
          min (x j.castSucc) (x j.succ) ≤ P[k.val] ∧
            P[k.val + 1] ≤ max (x j.castSucc) (x j.succ)).card ≤
        vf (S'.map Subtype.val) := by
      intro k
      have hk_lt : (P[k.val]).1 < (P[k.val + 1]).1 :=
        hP_sorted.pairwise.rel_get_of_lt (show (⟨k.val, by omega⟩ : Fin P.length) <
          ⟨k.val + 1, by omega⟩ from Nat.lt_succ_self k.val)
      let mid : ℝ := ((P[k.val]).1 + (P[k.val + 1]).1) / 2
      let ℓ : PlanarLine := PlanarLine.vertical mid
      have hlen_map : 2 ≤ (S'.map Subtype.val).length := by simp [S']
      refine (le_of_le_of_eq ?_ (vfLine_eq_card_filter hlen_map ℓ).symm).trans (vfLine_le_vf _ ℓ)
      refine Finset.card_le_card_of_injOn
        (fun j : Fin m ↦ (⟨j.val, by simp [m]⟩ : Fin ((S'.map Subtype.val).length - 1))) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ⟨by dsimp; rw [List.length_map]; omega, Or.inl ?_⟩⟩
        rw [PlanarLine.vertical_sOppSide_iff]; simp only [List.getElem_map]
        have h1 : (min (x j.castSucc) (x j.succ)).1 ≤ (P[k.val]).1 := hj.2.1
        have h2 : (P[k.val + 1]).1 ≤ (max (x j.castSucc) (x j.succ)).1 := hj.2.2
        change ((x j.castSucc).1 - mid) * ((x j.succ).1 - mid) < 0
        rcases le_total (x j.castSucc) (x j.succ) with hle | hle
        · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
          exact mul_neg_of_neg_of_pos (by dsimp [mid]; linarith) (by dsimp [mid]; linarith)
        · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
          exact mul_neg_of_pos_of_neg (by dsimp [mid]; linarith) (by dsimp [mid]; linarith)
      · intro i _ j _ hij; exact Fin.ext (Fin.mk.inj hij)
    have hcvar_bound : cvar f S' ≤
        (vf (S'.map Subtype.val) : ℝ) *
          ∑ k : Fin (P.length - 1), ‖fR P[k.val + 1] - fR P[k.val]‖ := by
      rw [hcvar_x, Finset.mul_sum]
      calc ∑ j : Fin m, ‖fR (x j.succ) - fR (x j.castSucc)‖
          ≤ ∑ j : Fin m, ∑ k : Fin (P.length - 1),
              if min (x j.castSucc) (x j.succ) ≤ P[k.val] ∧
                  P[k.val + 1] ≤ max (x j.castSucc) (x j.succ)
              then ‖fR P[k.val + 1] - fR P[k.val]‖ else 0 :=
            Finset.sum_le_sum fun j _ ↦
              norm_sub_le_sum_sorted fR hP_sorted (hP_mem j.castSucc) (hP_mem j.succ)
        _ = ∑ k : Fin (P.length - 1), ∑ j : Fin m,
              if min (x j.castSucc) (x j.succ) ≤ P[k.val] ∧
                  P[k.val + 1] ≤ max (x j.castSucc) (x j.succ)
              then ‖fR P[k.val + 1] - fR P[k.val]‖ else 0 := Finset.sum_comm
        _ = ∑ k : Fin (P.length - 1),
              ((Finset.univ.filter fun j : Fin m ↦
                min (x j.castSucc) (x j.succ) ≤ P[k.val] ∧
                  P[k.val + 1] ≤ max (x j.castSucc) (x j.succ)).card : ℝ) *
                ‖fR P[k.val + 1] - fR P[k.val]‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k : Fin (P.length - 1),
              (vf (S'.map Subtype.val) : ℝ) * ‖fR P[k.val + 1] - fR P[k.val]‖ :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcross_le k) (norm_nonneg _)
    have hvf_pos : (0 : ℝ) < (vf (S'.map Subtype.val) : ℝ) := by
      exact_mod_cast vf_pos_of_ne_nil (by simp [S'])
    have hdiv_le : cvar f S' / (vf (S'.map Subtype.val) : ℝ) ≤
        ∑ k : Fin (P.length - 1), ‖fR P[k.val + 1] - fR P[k.val]‖ := by
      rw [div_le_iff₀ hvf_pos, mul_comm]; exact hcvar_bound
    let u : ℕ → s := fun k ↦ P[min k (P.length - 1)]'(by omega)
    have hu_mono : Monotone u := fun i j hij ↦ by
      have hmin : min i (P.length - 1) ≤ min j (P.length - 1) := min_le_min hij le_rfl
      rcases eq_or_lt_of_le hmin with heq | hlt
      · exact (getElem_congr_idx heq).le
      · exact (hP_sorted.pairwise.rel_get_of_lt
          (show (⟨min i (P.length - 1), by omega⟩ : Fin P.length) <
            ⟨min j (P.length - 1), by omega⟩ from hlt)).le
    calc ENNReal.ofReal (cvar f S' / (vf (S'.map Subtype.val) : ℝ))
        ≤ ENNReal.ofReal (∑ k : Fin (P.length - 1), ‖fR P[k.val + 1] - fR P[k.val]‖) :=
          ENNReal.ofReal_le_ofReal hdiv_le
      _ = ∑ k : Fin (P.length - 1), ENNReal.ofReal ‖fR P[k.val + 1] - fR P[k.val]‖ :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      _ = ∑ k ∈ Finset.range (P.length - 1), edist (fR (u (k + 1))) (fR (u k)) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [edist_dist, dist_eq_norm]; dsimp [u]
          rw [getElem_congr_idx (Nat.min_eq_left k.isLt),
            getElem_congr_idx (Nat.min_eq_left (by omega))]
      _ ≤ eVariationOn fR Set.univ := eVariationOn.sum_le hu_mono fun _ ↦ mem_univ _

/-- On the image `Complex.ofReal '' s` of any real subset `s : Set ℝ`, the extended planar total
variation of `f : ↥(Complex.ofReal '' s) → ℂ` coincides with the classical one-dimensional total
variation of `x ↦ f(x)` on `s`. -/
theorem ePlanarVar_ofReal_image_eq_eVariationOn {s : Set ℝ}
    (f : ↥(Complex.ofReal '' s) → ℂ) :
    ePlanarVar f =
      eVariationOn (fun x : s ↦ f ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩) Set.univ :=
  le_antisymm (ePlanarVar_ofReal_image_le_eVariationOn f)
    (eVariationOn_le_ePlanarVar_ofReal_image f)

/-- For any `s : Set ℝ` and any ambient function `g : ℝ → ℂ`, the extended planar total variation
of `z ↦ g z.1.re` on `Complex.ofReal '' s` equals `eVariationOn g s`. -/
theorem ePlanarVar_ofReal_image_re_eq_eVariationOn (s : Set ℝ) (g : ℝ → ℂ) :
    ePlanarVar (σ := Complex.ofReal '' s) (fun z ↦ g z.1.re) = eVariationOn g s := by
  rw [ePlanarVar_ofReal_image_eq_eVariationOn]
  have hcomp : (fun x : s ↦ g ((x.1 : ℂ).re)) = g ∘ (Subtype.val : s → ℝ) := by ext x; simp
  rw [hcomp, eVariationOn.comp_eq_of_monotoneOn g Subtype.val (fun _ _ _ _ h ↦ h),
    Subtype.coe_image_univ]

/-- For any planar set `σ : Set ℂ` contained in the real axis (`∀ z ∈ σ, z.im = 0`) and any
`f : σ → ℂ`, the extended planar total variation `ePlanarVar f` equals the one-dimensional
variation of `x ↦ f(x)` on `Complex.re '' σ`. -/
theorem ePlanarVar_eq_eVariationOn_of_im_eq_zero {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0)
    (f : σ → ℂ) :
    ePlanarVar f =
      eVariationOn (fun x : ↥(Complex.re '' σ) ↦ f ⟨(x.1 : ℂ), ofReal_mem_of_im_eq_zero hσR x.2⟩)
        Set.univ := by
  let s : Set ℝ := Complex.re '' σ
  have hsub₁ : Complex.ofReal '' s ⊆ σ := by
    rintro _ ⟨x, hx, rfl⟩; exact ofReal_mem_of_im_eq_zero hσR hx
  have hsub₂ : σ ⊆ Complex.ofReal '' s := fun z hz ↦
    ⟨z.re, ⟨z, hz, rfl⟩, by apply Complex.ext <;> simp [hσR z hz]⟩
  let g : ↥(Complex.ofReal '' s) → ℂ := fun w ↦ f ⟨w.1, hsub₁ w.2⟩
  have hf_eq : f = fun z : σ ↦ g ⟨z.1, hsub₂ z.2⟩ := rfl
  have hvar_eq : ePlanarVar f = ePlanarVar g :=
    le_antisymm (hf_eq ▸ ePlanarVar_restrict_le hsub₂ g) (ePlanarVar_restrict_le hsub₁ f)
  rw [hvar_eq, ePlanarVar_ofReal_image_eq_eVariationOn]

/-! ### Classical `BV` equivalence on subsets of the real line -/

/-- A function `f : ↥(Complex.ofReal '' s) → ℂ` on a subset of the real axis belongs to
`BV(Complex.ofReal '' s)` if and only if its pullback to `s` has classical bounded variation. -/
theorem memPlanarBV_ofReal_image_iff {s : Set ℝ} {f : ↥(Complex.ofReal '' s) → ℂ} :
    MemPlanarBV f ↔
      BoundedVariationOn (fun x : s ↦ f ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩) Set.univ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hEmpty : IsEmpty ↥(Complex.ofReal '' (∅ : Set ℝ)) := by simp
    rw [memPlanarBV_iff_lt_top, ePlanarVar_ofReal_image_eq_eVariationOn, BoundedVariationOn,
      ← lt_top_iff_ne_top]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨(eSupNorm_le_iff.mpr fun z ↦ isEmptyElim z).trans_lt ENNReal.zero_lt_top, h⟩⟩
  · rw [memPlanarBV_iff_ePlanarVar_lt_top (hs.image Complex.ofReal),
      ePlanarVar_ofReal_image_eq_eVariationOn, BoundedVariationOn, lt_top_iff_ne_top]

/-- For `σ : Set ℂ` contained in the real axis (`∀ z ∈ σ, z.im = 0`), `f : σ → ℂ` belongs to
`BV(σ)` if and only if its pullback to `Complex.re '' σ` has classical bounded variation. -/
theorem memPlanarBV_iff_boundedVariationOn_of_im_eq_zero {σ : Set ℂ}
    (hσR : ∀ z ∈ σ, z.im = 0) {f : σ → ℂ} :
    MemPlanarBV f ↔
      BoundedVariationOn
        (fun x : ↥(Complex.re '' σ) ↦ f ⟨(x.1 : ℂ), ofReal_mem_of_im_eq_zero hσR x.2⟩)
        Set.univ := by
  rcases σ.eq_empty_or_nonempty with rfl | hσ
  · rw [memPlanarBV_iff_lt_top, ePlanarVar_eq_eVariationOn_of_im_eq_zero hσR, BoundedVariationOn,
      ← lt_top_iff_ne_top]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨(eSupNorm_le_iff.mpr fun z ↦ isEmptyElim z).trans_lt ENNReal.zero_lt_top, h⟩⟩
  · rw [memPlanarBV_iff_ePlanarVar_lt_top hσ, ePlanarVar_eq_eVariationOn_of_im_eq_zero hσR,
      BoundedVariationOn, lt_top_iff_ne_top]

namespace PlanarBV

/-- Isometric `ℝ`-algebra isomorphism between `PlanarBV (Complex.ofReal '' s)` and the classical
one-dimensional bounded-variation algebra `BoundedVariationFun s ℂ`. -/
def realSetAlgEquiv (s : Set ℝ) :
    PlanarBV (Complex.ofReal '' s) ≃ₐ[ℝ] BoundedVariationFun s ℂ where
  toFun f :=
    { toFun := fun x ↦ f ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩
      boundedVariationOn_univ' := memPlanarBV_ofReal_image_iff.mp f.memPlanarBV }
  invFun g :=
    { toFun := fun z ↦ g ⟨z.1.re, re_mem_of_mem_ofReal_image z.2⟩
      memPlanarBV' := memPlanarBV_ofReal_image_iff.mpr (by
        have heq : (fun x : s ↦
            g ⟨(x.1 : ℂ).re, re_mem_of_mem_ofReal_image ⟨x.1, x.2, rfl⟩⟩) = ⇑g := by
          ext x; simp
        rw [heq]; exact g.boundedVariationOn) }
  left_inv f := ext fun z ↦ congrArg f (Subtype.ext (ofReal_re_eq_of_mem_ofReal_image z.2))
  right_inv g := BoundedVariationFun.ext fun x ↦ congrArg g (Subtype.ext (Complex.ofReal_re x.1))
  map_mul' _ _ := BoundedVariationFun.ext fun _ ↦ rfl
  map_add' _ _ := BoundedVariationFun.ext fun _ ↦ rfl
  commutes' _ := BoundedVariationFun.ext fun _ ↦ rfl

@[simp, grind =] theorem realSetAlgEquiv_apply (s : Set ℝ) (f : PlanarBV (Complex.ofReal '' s))
    (x : s) : realSetAlgEquiv s f x = f ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩ := rfl
@[simp, grind =] theorem realSetAlgEquiv_symm_apply (s : Set ℝ) (g : BoundedVariationFun s ℂ)
    (z : ↥(Complex.ofReal '' s)) :
    (realSetAlgEquiv s).symm g z = g ⟨z.1.re, re_mem_of_mem_ofReal_image z.2⟩ := rfl
@[simp, grind =] theorem supNorm_realSetAlgEquiv (s : Set ℝ) (f : PlanarBV (Complex.ofReal '' s)) :
    (realSetAlgEquiv s f).supNorm = f.supNorm := by
  refine le_antisymm ((BoundedVariationFun.supNorm_le_iff f.supNorm_nonneg).mpr fun x ↦
    f.norm_apply_le_supNorm ⟨(x.1 : ℂ), ⟨x.1, x.2, rfl⟩⟩) ?_
  refine (supNorm_le_iff (realSetAlgEquiv s f).supNorm_nonneg).mpr fun z ↦ ?_
  have hz : f z = realSetAlgEquiv s f ⟨z.1.re, re_mem_of_mem_ofReal_image z.2⟩ :=
    congrArg f (Subtype.ext (ofReal_re_eq_of_mem_ofReal_image z.2)).symm
  exact hz ▸ (realSetAlgEquiv s f).norm_apply_le_supNorm _
@[simp, grind =] theorem variation_realSetAlgEquiv (s : Set ℝ)
    (f : PlanarBV (Complex.ofReal '' s)) : (realSetAlgEquiv s f).variation = f.variation := by
  rw [BoundedVariationFun.variation_def, variation_def, ePlanarVar_ofReal_image_eq_eVariationOn]
  rfl
@[simp, grind =] theorem norm_realSetAlgEquiv (s : Set ℝ) (f : PlanarBV (Complex.ofReal '' s)) :
    ‖realSetAlgEquiv s f‖ = ‖f‖ := by
  rw [BoundedVariationFun.norm_def, norm_def, supNorm_realSetAlgEquiv, variation_realSetAlgEquiv]

/-- Linear isometric equivalence `PlanarBV (Complex.ofReal '' s) ≃ₗᵢ[ℝ] BoundedVariationFun s ℂ`
matching supremum norms, variations, and `BV` norms identically. -/
def realSetLIE (s : Set ℝ) : PlanarBV (Complex.ofReal '' s) ≃ₗᵢ[ℝ] BoundedVariationFun s ℂ :=
  { (realSetAlgEquiv s).toLinearEquiv with norm_map' := norm_realSetAlgEquiv s }

@[simp, grind =] theorem coe_realSetLIE (s : Set ℝ) (f : PlanarBV (Complex.ofReal '' s)) :
    realSetLIE s f = realSetAlgEquiv s f := rfl
@[simp, grind =] theorem coe_realSetLIE_symm (s : Set ℝ) (g : BoundedVariationFun s ℂ) :
    (realSetLIE s).symm g = (realSetAlgEquiv s).symm g := rfl

/-- Isometric `ℝ`-algebra isomorphism `PlanarBV σ ≃ₐ[ℝ] BoundedVariationFun (Complex.re '' σ) ℂ`
for any planar subset `σ ⊆ ℂ` contained in the real axis (`∀ z ∈ σ, z.im = 0`). -/
def ofImEqZeroAlgEquiv {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0) :
    PlanarBV σ ≃ₐ[ℝ] BoundedVariationFun (Complex.re '' σ) ℂ where
  toFun f :=
    { toFun := fun x ↦ f ⟨(x.1 : ℂ), ofReal_mem_of_im_eq_zero hσR x.2⟩
      boundedVariationOn_univ' :=
        (memPlanarBV_iff_boundedVariationOn_of_im_eq_zero hσR).mp f.memPlanarBV }
  invFun g :=
    { toFun := fun z ↦ g ⟨z.1.re, ⟨z.1, z.2, rfl⟩⟩
      memPlanarBV' := (memPlanarBV_iff_boundedVariationOn_of_im_eq_zero hσR).mpr (by
        have heq : (fun x : ↥(Complex.re '' σ) ↦
            g ⟨(x.1 : ℂ).re, ⟨(x.1 : ℂ), ofReal_mem_of_im_eq_zero hσR x.2, rfl⟩⟩) = ⇑g := by
          ext x; simp
        rw [heq]; exact g.boundedVariationOn) }
  left_inv f := ext fun z ↦ congrArg f (Subtype.ext (by apply Complex.ext <;> simp [hσR z.1 z.2]))
  right_inv g := BoundedVariationFun.ext fun x ↦ congrArg g (Subtype.ext (Complex.ofReal_re x.1))
  map_mul' _ _ := BoundedVariationFun.ext fun _ ↦ rfl
  map_add' _ _ := BoundedVariationFun.ext fun _ ↦ rfl
  commutes' _ := BoundedVariationFun.ext fun _ ↦ rfl

@[simp, grind =] theorem ofImEqZeroAlgEquiv_apply {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0)
    (f : PlanarBV σ) (x : ↥(Complex.re '' σ)) :
    ofImEqZeroAlgEquiv hσR f x = f ⟨(x.1 : ℂ), ofReal_mem_of_im_eq_zero hσR x.2⟩ := rfl
@[simp, grind =] theorem ofImEqZeroAlgEquiv_symm_apply {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0)
    (g : BoundedVariationFun (Complex.re '' σ) ℂ) (z : σ) :
    (ofImEqZeroAlgEquiv hσR).symm g z = g ⟨z.1.re, ⟨z.1, z.2, rfl⟩⟩ := rfl
@[simp, grind =] theorem supNorm_ofImEqZeroAlgEquiv {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0)
    (f : PlanarBV σ) : (ofImEqZeroAlgEquiv hσR f).supNorm = f.supNorm := by
  refine le_antisymm ((BoundedVariationFun.supNorm_le_iff f.supNorm_nonneg).mpr fun x ↦
    f.norm_apply_le_supNorm ⟨(x.1 : ℂ), ofReal_mem_of_im_eq_zero hσR x.2⟩) ?_
  refine (supNorm_le_iff (ofImEqZeroAlgEquiv hσR f).supNorm_nonneg).mpr fun z ↦ ?_
  have hz : f z = ofImEqZeroAlgEquiv hσR f ⟨z.1.re, ⟨z.1, z.2, rfl⟩⟩ :=
    congrArg f (Subtype.ext (by apply Complex.ext <;> simp [hσR z.1 z.2]))
  exact hz ▸ (ofImEqZeroAlgEquiv hσR f).norm_apply_le_supNorm _
@[simp, grind =] theorem variation_ofImEqZeroAlgEquiv {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0)
    (f : PlanarBV σ) : (ofImEqZeroAlgEquiv hσR f).variation = f.variation := by
  rw [BoundedVariationFun.variation_def, variation_def,
    ePlanarVar_eq_eVariationOn_of_im_eq_zero hσR]
  rfl
@[simp, grind =] theorem norm_ofImEqZeroAlgEquiv {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0)
    (f : PlanarBV σ) : ‖ofImEqZeroAlgEquiv hσR f‖ = ‖f‖ := by
  rw [BoundedVariationFun.norm_def, norm_def, supNorm_ofImEqZeroAlgEquiv,
    variation_ofImEqZeroAlgEquiv]

/-- Linear isometric equivalence `PlanarBV σ ≃ₗᵢ[ℝ] BoundedVariationFun (Complex.re '' σ) ℂ` for
any planar set `σ` contained in the real axis (`∀ z ∈ σ, z.im = 0`). -/
def ofImEqZeroLIE {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0) :
    PlanarBV σ ≃ₗᵢ[ℝ] BoundedVariationFun (Complex.re '' σ) ℂ :=
  { (ofImEqZeroAlgEquiv hσR).toLinearEquiv with norm_map' := norm_ofImEqZeroAlgEquiv hσR }

@[simp, grind =] theorem coe_ofImEqZeroLIE {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0) (f : PlanarBV σ) :
    ofImEqZeroLIE hσR f = ofImEqZeroAlgEquiv hσR f := rfl
@[simp, grind =] theorem coe_ofImEqZeroLIE_symm {σ : Set ℂ} (hσR : ∀ z ∈ σ, z.im = 0)
    (g : BoundedVariationFun (Complex.re '' σ) ℂ) :
    (ofImEqZeroLIE hσR).symm g = (ofImEqZeroAlgEquiv hσR).symm g := rfl
end PlanarBV

/-! ### Functions constant on lines -/

/-- Extension of `u : ↥(ℓ.proj '' σ) → ℂ` to `σ → ℂ` constant along lines orthogonal to `ℓ`,
given by `z ↦ u (ℓ.proj z)`. -/
def extAlongLine (ℓ : PlanarLine) {σ : Set ℂ} (u : ↥(ℓ.proj '' σ) → ℂ) : σ → ℂ :=
  fun z ↦ u ⟨ℓ.proj z.1, ⟨z.1, z.2, rfl⟩⟩
theorem extAlongLine_def (ℓ : PlanarLine) {σ : Set ℂ} (u : ↥(ℓ.proj '' σ) → ℂ) :
    extAlongLine ℓ u = fun z : σ ↦ u ⟨ℓ.proj z.1, ⟨z.1, z.2, rfl⟩⟩ := rfl
@[simp, grind =] theorem extAlongLine_apply (ℓ : PlanarLine) {σ : Set ℂ} (u : ↥(ℓ.proj '' σ) → ℂ)
    (z : σ) : extAlongLine ℓ u z = u ⟨ℓ.proj z.1, ⟨z.1, z.2, rfl⟩⟩ := rfl

private lemma cvar_comp_map {σ₁ σ₂ : Set ℂ} (π : σ₁ → σ₂) (u : σ₂ → ℂ) (L : List σ₁) :
    cvar (fun z ↦ u (π z)) L = cvar u (L.map π) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rcases xs with _ | ⟨y, rest⟩
    · simp
    · simp only [List.map_cons, cvar_cons_cons] at ih ⊢; rw [ih]

/-- Extending `u : ↥(ℓ.proj '' σ) → ℂ` constantly along fibers of `ℓ.proj` preserves `eSupNorm`. -/
@[simp, grind =] theorem eSupNorm_extAlongLine (ℓ : PlanarLine) {σ : Set ℂ}
    (u : ↥(ℓ.proj '' σ) → ℂ) : eSupNorm (extAlongLine ℓ u) = eSupNorm u := by
  refine le_antisymm (eSupNorm_le_iff.mpr fun z ↦
    coe_nnnorm_le_eSupNorm u ⟨ℓ.proj z.1, ⟨z.1, z.2, rfl⟩⟩) (eSupNorm_le_iff.mpr fun w ↦ ?_)
  obtain ⟨z, hz, hzw⟩ := w.2
  have hw : (⟨ℓ.proj z, ⟨z, hz, rfl⟩⟩ : ↥(ℓ.proj '' σ)) = w := Subtype.ext hzw
  simpa [extAlongLine_apply, hw] using coe_nnnorm_le_eSupNorm (extAlongLine ℓ u) ⟨z, hz⟩

/-- Extending `u : ↥(ℓ.proj '' σ) → ℂ` constantly along fibers of `ℓ.proj` does not increase
extended planar total variation. -/
theorem ePlanarVar_extAlongLine_le (ℓ : PlanarLine) {σ : Set ℂ} (u : ↥(ℓ.proj '' σ) → ℂ) :
    ePlanarVar (extAlongLine ℓ u) ≤ ePlanarVar u := by
  let π : σ → ↥(ℓ.proj '' σ) := fun z ↦ ⟨ℓ.proj z.1, ⟨z.1, z.2, rfl⟩⟩
  refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
  have hSπ : S.map π ≠ [] := fun h ↦ hS (List.map_eq_nil_iff.mp h)
  have hcvar : cvar (extAlongLine ℓ u) S = cvar u (S.map π) := cvar_comp_map π u S
  have hproj : (S.map π).map Subtype.val = projList (S.map Subtype.val) ℓ := by
    rw [projList_def, List.map_map, List.map_map]; rfl
  have hvf_le : vf ((S.map π).map Subtype.val) ≤ vf (S.map Subtype.val) :=
    hproj ▸ vf_projList_le (S.map Subtype.val) ℓ
  have hvf_pos : (0 : ℝ) < (vf ((S.map π).map Subtype.val) : ℝ) := by
    exact_mod_cast vf_pos_of_ne_nil (fun h ↦ hSπ (List.map_eq_nil_iff.mp h))
  have hdiv : cvar (extAlongLine ℓ u) S / (vf (S.map Subtype.val) : ℝ) ≤
      cvar u (S.map π) / (vf ((S.map π).map Subtype.val) : ℝ) := by
    rw [hcvar]; exact div_le_div_of_nonneg_left (cvar_nonneg u _) hvf_pos (by exact_mod_cast hvf_le)
  exact (ENNReal.ofReal_le_ofReal hdiv).trans (ofReal_cvar_div_vf_le_ePlanarVar u hSπ)

/-- Extending `u : ↥(ℓ.proj '' σ) → ℂ` constantly along fibers of `ℓ.proj` does not increase
`eBVNorm`. -/
theorem eBVNorm_extAlongLine_le (ℓ : PlanarLine) {σ : Set ℂ} (u : ↥(ℓ.proj '' σ) → ℂ) :
    eBVNorm (extAlongLine ℓ u) ≤ eBVNorm u := by
  rw [eBVNorm_def, eBVNorm_def, eSupNorm_extAlongLine]
  exact add_le_add_right (ePlanarVar_extAlongLine_le ℓ u) _

/-- If `u : ↥(ℓ.proj '' σ) → ℂ` belongs to `BV(ℓ.proj '' σ)`, then `extAlongLine ℓ u ∈ BV(σ)`. -/
theorem MemPlanarBV.extAlongLine {ℓ : PlanarLine} {σ : Set ℂ} {u : ↥(ℓ.proj '' σ) → ℂ}
    (hu : MemPlanarBV u) : MemPlanarBV (Papers.arxiv_2206_00986.extAlongLine ℓ u) :=
  (eBVNorm_extAlongLine_le ℓ u).trans_lt hu

/-- Projection `σ_ℝ = Complex.ofReal '' (Complex.re '' σ)` of `σ ⊆ ℂ` onto the real axis in `ℂ`. -/
def realProjSet (σ : Set ℂ) : Set ℂ := Complex.ofReal '' (Complex.re '' σ)
theorem realProjSet_def (σ : Set ℂ) : realProjSet σ = Complex.ofReal '' (Complex.re '' σ) := rfl
@[simp, grind =] theorem mem_realProjSet {σ : Set ℂ} {w : ℂ} :
    w ∈ realProjSet σ ↔ ∃ z ∈ σ, (z.re : ℂ) = w := by simp [realProjSet_def]

/-- Orthogonal projection of `σ` onto `PlanarLine.realAxis` coincides with `realProjSet σ`. -/
theorem realAxis_proj_image_eq_realProjSet (σ : Set ℂ) :
    PlanarLine.realAxis.proj '' σ = realProjSet σ := by ext w; simp [realProjSet_def]

/-- Extension `û(x + iy) = u(x)` of `u : ↥(realProjSet σ) → ℂ` to `σ`, constant on vertical
lines. -/
def extRealAxis {σ : Set ℂ} (u : ↥(realProjSet σ) → ℂ) : σ → ℂ :=
  fun z ↦ u ⟨(z.1.re : ℂ), ⟨z.1.re, ⟨z.1, z.2, rfl⟩, rfl⟩⟩
theorem extRealAxis_def {σ : Set ℂ} (u : ↥(realProjSet σ) → ℂ) :
    extRealAxis u = fun z : σ ↦ u ⟨(z.1.re : ℂ), ⟨z.1.re, ⟨z.1, z.2, rfl⟩, rfl⟩⟩ := rfl
@[simp, grind =] theorem extRealAxis_apply {σ : Set ℂ} (u : ↥(realProjSet σ) → ℂ) (z : σ) :
    extRealAxis u z = u ⟨(z.1.re : ℂ), ⟨z.1.re, ⟨z.1, z.2, rfl⟩, rfl⟩⟩ := rfl

private lemma extRealAxis_eq_extAlongLine {σ : Set ℂ} (u : ↥(realProjSet σ) → ℂ) :
    extRealAxis u = extAlongLine PlanarLine.realAxis
      (fun w : ↥(PlanarLine.realAxis.proj '' σ) ↦
        u ⟨w.1, (realAxis_proj_image_eq_realProjSet σ).le w.2⟩) := by
  ext z; rw [extRealAxis_apply, extAlongLine_apply]
  exact congrArg u (Subtype.ext (PlanarLine.realAxis_proj z.1).symm)

/-- Extending `u : ↥(realProjSet σ) → ℂ` constantly along vertical lines preserves `eSupNorm`. -/
@[simp, grind =] theorem eSupNorm_extRealAxis {σ : Set ℂ} (u : ↥(realProjSet σ) → ℂ) :
    eSupNorm (extRealAxis u) = eSupNorm u := by
  let hsub₁ := (realAxis_proj_image_eq_realProjSet σ).le
  let hsub₂ := (realAxis_proj_image_eq_realProjSet σ).ge
  let u' : ↥(PlanarLine.realAxis.proj '' σ) → ℂ := fun w ↦ u ⟨w.1, hsub₁ w.2⟩
  rw [extRealAxis_eq_extAlongLine, eSupNorm_extAlongLine]
  exact le_antisymm (eSupNorm_restrict_le hsub₁ u) (eSupNorm_restrict_le hsub₂ u')

/-- Extending `u : ↥(realProjSet σ) → ℂ` constantly along vertical lines does not increase
`ePlanarVar`. -/
theorem ePlanarVar_extRealAxis_le {σ : Set ℂ} (u : ↥(realProjSet σ) → ℂ) :
    ePlanarVar (extRealAxis u) ≤ ePlanarVar u := by
  rw [extRealAxis_eq_extAlongLine]
  exact (ePlanarVar_extAlongLine_le PlanarLine.realAxis _).trans
    (ePlanarVar_restrict_le (realAxis_proj_image_eq_realProjSet σ).le u)

/-- Extending `u : ↥(realProjSet σ) → ℂ` constantly along vertical lines does not increase
`eBVNorm`. -/
theorem eBVNorm_extRealAxis_le {σ : Set ℂ} (u : ↥(realProjSet σ) → ℂ) :
    eBVNorm (extRealAxis u) ≤ eBVNorm u := by
  rw [eBVNorm_def, eBVNorm_def, eSupNorm_extRealAxis]
  exact add_le_add_right (ePlanarVar_extRealAxis_le u) _

/-- If `u : ↥(realProjSet σ) → ℂ` belongs to `BV(realProjSet σ)`, then `extRealAxis u ∈ BV(σ)`. -/
theorem MemPlanarBV.extRealAxis {σ : Set ℂ} {u : ↥(realProjSet σ) → ℂ} (hu : MemPlanarBV u) :
    MemPlanarBV (Papers.arxiv_2206_00986.extRealAxis u) :=
  (eBVNorm_extRealAxis_le u).trans_lt hu

namespace PlanarBV

/-- Unital `ℂ`-algebra homomorphism `BV(ℓ.proj '' σ) →ₐ[ℂ] BV(σ)` extending a function on
`ℓ.proj '' σ` constantly along lines orthogonal to `ℓ`. -/
def extAlongLine (ℓ : PlanarLine) (σ : Set ℂ) :
    PlanarBV (ℓ.proj '' σ) →ₐ[ℂ] PlanarBV σ where
  toFun u := ⟨Papers.arxiv_2206_00986.extAlongLine ℓ u, u.memPlanarBV.extAlongLine⟩
  map_one' := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  commutes' _ := ext fun _ ↦ rfl

@[simp, grind =] theorem extAlongLine_apply (ℓ : PlanarLine) (σ : Set ℂ)
    (u : PlanarBV (ℓ.proj '' σ)) (z : σ) :
    extAlongLine ℓ σ u z = u ⟨ℓ.proj z.1, ⟨z.1, z.2, rfl⟩⟩ := rfl
@[simp, grind =] theorem supNorm_extAlongLine (ℓ : PlanarLine) (σ : Set ℂ)
    (u : PlanarBV (ℓ.proj '' σ)) : (extAlongLine ℓ σ u).supNorm = u.supNorm := by
  rw [supNorm_def, supNorm_def]
  exact congrArg ENNReal.toReal (eSupNorm_extAlongLine ℓ (u : ↥(ℓ.proj '' σ) → ℂ))

/-- Constant-on-lines extension does not increase real-valued planar total variation. -/
theorem variation_extAlongLine_le (ℓ : PlanarLine) (σ : Set ℂ) (u : PlanarBV (ℓ.proj '' σ)) :
    (extAlongLine ℓ σ u).variation ≤ u.variation :=
  ENNReal.toReal_mono u.ePlanarVar_ne_top (ePlanarVar_extAlongLine_le ℓ (u : ↥(ℓ.proj '' σ) → ℂ))

/-- Constant-on-lines extension is norm-nonexpansive:
`‖PlanarBV.extAlongLine ℓ σ u‖ ≤ ‖u‖`. -/
theorem norm_extAlongLine_le (ℓ : PlanarLine) (σ : Set ℂ) (u : PlanarBV (ℓ.proj '' σ)) :
    ‖extAlongLine ℓ σ u‖ ≤ ‖u‖ := by
  rw [norm_def, norm_def, supNorm_extAlongLine]; linarith [variation_extAlongLine_le ℓ σ u]

/-- Continuous `ℂ`-linear constant-on-lines extension operator `BV(ℓ.proj '' σ) →L[ℂ] BV(σ)`. -/
def extAlongLineCLM (ℓ : PlanarLine) (σ : Set ℂ) :
    PlanarBV (ℓ.proj '' σ) →L[ℂ] PlanarBV σ :=
  LinearMap.mkContinuous (extAlongLine ℓ σ).toLinearMap 1 fun u ↦ by
    rw [one_mul]; exact norm_extAlongLine_le ℓ σ u

@[simp, grind =] theorem extAlongLineCLM_apply (ℓ : PlanarLine) (σ : Set ℂ)
    (u : PlanarBV (ℓ.proj '' σ)) : extAlongLineCLM ℓ σ u = extAlongLine ℓ σ u := rfl

/-- The operator norm of `extAlongLineCLM ℓ σ` is at most `1`. -/
theorem norm_extAlongLineCLM_le (ℓ : PlanarLine) (σ : Set ℂ) : ‖extAlongLineCLM ℓ σ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Unital `ℂ`-algebra homomorphism `BV(realProjSet σ) →ₐ[ℂ] BV(σ)` extending a function `u` on
the real-axis projection `σ_ℝ` to `û(x + iy) = u(x)` on `σ`. -/
def extRealAxis (σ : Set ℂ) : PlanarBV (realProjSet σ) →ₐ[ℂ] PlanarBV σ where
  toFun u := ⟨Papers.arxiv_2206_00986.extRealAxis u, u.memPlanarBV.extRealAxis⟩
  map_one' := ext fun _ ↦ rfl
  map_mul' _ _ := ext fun _ ↦ rfl
  map_zero' := ext fun _ ↦ rfl
  map_add' _ _ := ext fun _ ↦ rfl
  commutes' _ := ext fun _ ↦ rfl

@[simp, grind =] theorem extRealAxis_apply (σ : Set ℂ) (u : PlanarBV (realProjSet σ)) (z : σ) :
    extRealAxis σ u z = u ⟨(z.1.re : ℂ), ⟨z.1.re, ⟨z.1, z.2, rfl⟩, rfl⟩⟩ := rfl
@[simp, grind =] theorem supNorm_extRealAxis (σ : Set ℂ) (u : PlanarBV (realProjSet σ)) :
    (extRealAxis σ u).supNorm = u.supNorm := by
  rw [supNorm_def, supNorm_def]
  exact congrArg ENNReal.toReal (eSupNorm_extRealAxis (u : ↥(realProjSet σ) → ℂ))

/-- Extension from `realProjSet σ` constant on vertical lines does not increase `variation`. -/
theorem variation_extRealAxis_le (σ : Set ℂ) (u : PlanarBV (realProjSet σ)) :
    (extRealAxis σ u).variation ≤ u.variation :=
  ENNReal.toReal_mono u.ePlanarVar_ne_top (ePlanarVar_extRealAxis_le (u : ↥(realProjSet σ) → ℂ))

/-- Extension from `realProjSet σ` constant on vertical lines is norm-nonexpansive:
`‖PlanarBV.extRealAxis σ u‖ ≤ ‖u‖`. -/
theorem norm_extRealAxis_le (σ : Set ℂ) (u : PlanarBV (realProjSet σ)) :
    ‖extRealAxis σ u‖ ≤ ‖u‖ := by
  rw [norm_def, norm_def, supNorm_extRealAxis]; linarith [variation_extRealAxis_le σ u]

/-- Continuous `ℂ`-linear extension operator `BV(realProjSet σ) →L[ℂ] BV(σ)`. -/
def extRealAxisCLM (σ : Set ℂ) : PlanarBV (realProjSet σ) →L[ℂ] PlanarBV σ :=
  LinearMap.mkContinuous (extRealAxis σ).toLinearMap 1 fun u ↦ by
    rw [one_mul]; exact norm_extRealAxis_le σ u

@[simp, grind =] theorem extRealAxisCLM_apply (σ : Set ℂ) (u : PlanarBV (realProjSet σ)) :
    extRealAxisCLM σ u = extRealAxis σ u := rfl

/-- The operator norm of `extRealAxisCLM σ` is at most `1`. -/
theorem norm_extRealAxisCLM_le (σ : Set ℂ) : ‖extRealAxisCLM σ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end PlanarBV

/-! ### Three-point strict inequality example for constant-on-lines extension -/

/-- The three-point V-shaped planar set `σ = {-1 + i, 0, 1 + i}` whose real-axis projection is
`{-1, 0, 1}`. -/
def vTripleSet : Set ℂ := {-1 + Complex.I, 0, 1 + Complex.I}
theorem vTripleSet_def : vTripleSet = {-1 + Complex.I, 0, 1 + Complex.I} := rfl

/-- The absolute-value profile `u(x) = |x|` on `realProjSet vTripleSet`. -/
def vTripleBaseFun : ↥(realProjSet vTripleSet) → ℂ := fun z ↦ Complex.ofReal |z.1.re|
theorem vTripleBaseFun_def :
    vTripleBaseFun = fun z : ↥(realProjSet vTripleSet) ↦ Complex.ofReal |z.1.re| := rfl
@[simp, grind =] theorem vTripleBaseFun_apply (z : ↥(realProjSet vTripleSet)) :
    vTripleBaseFun z = Complex.ofReal |z.1.re| := rfl

private lemma finite_vTripleSet : vTripleSet.Finite := by
  rw [vTripleSet_def]; exact (Set.finite_singleton _).insert _ |>.insert _

private lemma re_image_vTripleSet : Complex.re '' vTripleSet = ({-1, 0, 1} : Set ℝ) := by
  ext x; simp only [vTripleSet_def, mem_image, mem_insert_iff, mem_singleton_iff]
  refine ⟨by rintro ⟨z, rfl | rfl | rfl, rfl⟩ <;> simp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨-1 + Complex.I, Or.inl rfl, by simp⟩
  · exact ⟨0, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨1 + Complex.I, Or.inr (Or.inr rfl), by simp⟩

/-- The base function `u(x) = |x|` belongs to `BV(realProjSet vTripleSet)`. -/
theorem memPlanarBV_vTripleBaseFun : MemPlanarBV vTripleBaseFun :=
  memPlanarBV_of_finite ((finite_vTripleSet.image Complex.re).image Complex.ofReal) vTripleBaseFun

/-- Bundled element `u(x) = |x|` in `PlanarBV (realProjSet vTripleSet)`. -/
def vTripleBaseBV : PlanarBV (realProjSet vTripleSet) :=
  ⟨vTripleBaseFun, memPlanarBV_vTripleBaseFun⟩
@[simp, grind =] theorem vTripleBaseBV_apply (z : ↥(realProjSet vTripleSet)) :
    vTripleBaseBV z = Complex.ofReal |z.1.re| := rfl

/-- On `realProjSet vTripleSet = {-1, 0, 1}`, `u(x) = |x|` has extended planar variation `2`. -/
theorem ePlanarVar_vTripleBaseFun : ePlanarVar vTripleBaseFun = 2 := by
  have heq : ePlanarVar vTripleBaseFun =
      eVariationOn (fun x : ℝ ↦ Complex.ofReal |x|) (Complex.re '' vTripleSet) :=
    ePlanarVar_ofReal_image_re_eq_eVariationOn (Complex.re '' vTripleSet)
      (fun x : ℝ ↦ Complex.ofReal |x|)
  rw [heq, re_image_vTripleSet]
  have hunion : ({-1, 0, 1} : Set ℝ) = {-1, 0} ∪ {0, 1} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff, mem_union]; tauto
  have hgt : IsGreatest ({-1, 0} : Set ℝ) 0 := ⟨by simp, by rintro x (rfl | rfl) <;> norm_num⟩
  have hlt : IsLeast ({0, 1} : Set ℝ) 0 := ⟨by simp, by rintro x (rfl | rfl) <;> norm_num⟩
  rw [hunion, eVariationOn.union _ hgt hlt, eVariationOn.pair, eVariationOn.pair]
  simp only [edist_dist, dist_eq_norm]; norm_num

/-- On `vTripleSet = {-1 + i, 0, 1 + i}`, the vertical-line extension `û` of `u(x) = |x|` has
extended planar variation `1`. -/
theorem ePlanarVar_extRealAxis_vTripleBaseFun :
    ePlanarVar (extRealAxis vTripleBaseFun) = 1 := by
  apply le_antisymm
  · let τ : Set ℂ := PlanarLine.imagAxis.proj '' vTripleSet
    let v : τ → ℂ := fun w ↦ (w.1.im : ℂ)
    have hext_eq : extRealAxis vTripleBaseFun = extAlongLine PlanarLine.imagAxis v := by
      ext ⟨z, hz⟩; rw [extRealAxis_apply, vTripleBaseFun_apply, extAlongLine_apply]
      dsimp only [v]; rw [PlanarLine.imagAxis_proj]; rw [vTripleSet_def] at hz
      rcases hz with rfl | rfl | rfl <;> simp
    rw [hext_eq]; refine (ePlanarVar_extAlongLine_le PlanarLine.imagAxis v).trans ?_
    let s₀₁ : Set ℝ := {0, 1}
    let σ₀₁ : Set ℂ := Complex.ofReal '' s₀₁
    have hfin₀₁ : σ₀₁.Finite := ((Set.finite_singleton 1).insert 0).image Complex.ofReal
    let G₀₁ : PlanarBV σ₀₁ := ⟨fun z ↦ (z.1.re : ℂ), memPlanarBV_of_finite hfin₀₁ _⟩
    have hG₀₁_var : ePlanarVar (G₀₁ : σ₀₁ → ℂ) = 1 := by
      change ePlanarVar (σ := Complex.ofReal '' s₀₁) (fun z ↦ (z.1.re : ℂ)) = 1
      rw [ePlanarVar_ofReal_image_re_eq_eVariationOn s₀₁ (fun x : ℝ ↦ (x : ℂ)), eVariationOn.pair]
      simp [edist_dist, dist_eq_norm]
    let F := PlanarBV.complexAffineCongr Complex.I_ne_zero 0 σ₀₁ G₀₁
    have hF_var : ePlanarVar (F : _ → ℂ) = 1 := by
      rw [← F.ofReal_variation, PlanarBV.variation_complexAffineCongr, G₀₁.ofReal_variation,
        hG₀₁_var]
    have hsub : τ ⊆ (fun z ↦ Complex.I * z + 0) '' σ₀₁ := by
      rintro _ ⟨z, hz, rfl⟩; rw [vTripleSet_def] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨(1 : ℝ), ⟨1, Or.inr rfl, rfl⟩, by simp⟩
      · exact ⟨(0 : ℝ), ⟨0, Or.inl rfl, rfl⟩, by simp⟩
      · exact ⟨(1 : ℝ), ⟨1, Or.inr rfl, rfl⟩, by simp⟩
    have hv_eq : v = fun w : τ ↦ F ⟨w.1, hsub w.2⟩ := by
      ext w; change (w.1.im : ℂ) = ((Complex.I⁻¹ * (w.1 - 0)).re : ℂ); simp
    rw [hv_eq]; exact (ePlanarVar_restrict_le hsub (F : _ → ℂ)).trans_eq hF_var
  · let z₀ : vTripleSet := ⟨-1 + Complex.I, by simp [vTripleSet_def]⟩
    let z₁ : vTripleSet := ⟨0, by simp [vTripleSet_def]⟩
    have hpair := ofReal_cvar_div_vf_le_ePlanarVar (extRealAxis vTripleBaseFun)
      (S := [z₀, z₁]) (by simp)
    simp only [cvar_pair, List.map_cons, List.map_nil, vf_pair, Nat.cast_one, div_one,
      extRealAxis_apply, vTripleBaseFun_apply, z₀, z₁] at hpair
    norm_num at hpair; exact hpair

/-- Strict variation drop `var(û, σ) = 1 < 2 = var(u, σ_ℝ)` for constant-on-lines extension on
`vTripleSet`. -/
theorem ePlanarVar_extRealAxis_vTripleBaseFun_lt :
    ePlanarVar (extRealAxis vTripleBaseFun) < ePlanarVar vTripleBaseFun := by
  rw [ePlanarVar_extRealAxis_vTripleBaseFun, ePlanarVar_vTripleBaseFun]; norm_num

/-- Real-valued planar variation of `vTripleBaseBV` on `realProjSet vTripleSet` equals `2`. -/
@[simp, grind =] theorem variation_vTripleBaseBV : vTripleBaseBV.variation = 2 := by
  rw [PlanarBV.variation_def]
  change (ePlanarVar vTripleBaseFun).toReal = 2
  rw [ePlanarVar_vTripleBaseFun]; norm_num

/-- Real-valued planar variation of `PlanarBV.extRealAxis vTripleSet vTripleBaseBV` equals `1`. -/
@[simp, grind =] theorem variation_extRealAxis_vTripleBaseBV :
    (PlanarBV.extRealAxis vTripleSet vTripleBaseBV).variation = 1 := by
  rw [PlanarBV.variation_def]
  change (ePlanarVar (extRealAxis vTripleBaseFun)).toReal = 1
  rw [ePlanarVar_extRealAxis_vTripleBaseFun]; norm_num

/-- Strict inequality `(PlanarBV.extRealAxis vTripleSet vTripleBaseBV).variation <
vTripleBaseBV.variation` in `PlanarBV`. -/
theorem variation_extRealAxis_vTripleBaseBV_lt :
    (PlanarBV.extRealAxis vTripleSet vTripleBaseBV).variation < vTripleBaseBV.variation := by
  rw [variation_extRealAxis_vTripleBaseBV, variation_vTripleBaseBV]; norm_num

/-! ### Constant-on-lines extension of polynomials and absolutely continuous functions -/

namespace PlanarLine

/-- Orthogonal projection of a bounded planar set `σ ⊆ ℂ` onto any planar line `ℓ` is bounded. -/
theorem isBounded_image_proj {σ : Set ℂ} (hσ : Bornology.IsBounded σ) (ℓ : PlanarLine) :
    Bornology.IsBounded (ℓ.proj '' σ) := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hσ ⊢
  obtain ⟨R, hR⟩ := hσ
  refine ⟨R + ‖ℓ.proj 0‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have htri : ‖ℓ.proj z‖ ≤ ‖ℓ.proj z - ℓ.proj 0‖ + ‖ℓ.proj 0‖ := by
    simpa [sub_add_cancel] using norm_add_le (ℓ.proj z - ℓ.proj 0) (ℓ.proj 0)
  have hproj : ‖ℓ.proj z - ℓ.proj 0‖ ≤ ‖z‖ := by simpa using ℓ.norm_proj_sub_le z 0
  linarith

end PlanarLine

/-- The real-axis projection `realProjSet σ` of a bounded planar set `σ ⊆ ℂ` is bounded. -/
theorem isBounded_realProjSet {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    Bornology.IsBounded (realProjSet σ) := by
  rw [← realAxis_proj_image_eq_realProjSet]
  exact PlanarLine.realAxis.isBounded_image_proj hσ

private lemma affineMap_apply_eq_re_im (A : ℂ →ᵃ[ℝ] ℂ) (z : ℂ) :
    A z = z.re • A.linear 1 + z.im • A.linear Complex.I + A 0 := by
  have hz : z = (z.re • (1 : ℂ) + z.im • Complex.I) +ᵥ (0 : ℂ) := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [A.map_vadd, map_add, map_smul, map_smul, vadd_eq_add]

namespace PlanarBV

private lemma linearCoord_mem_polySubalgebra {σ : Set ℂ} (hσ : Bornology.IsBounded σ)
    (a b c : ℝ) (f : PlanarBV σ)
    (hf : ∀ z : σ, f z = ((a * z.1.re + b * z.1.im + c : ℝ) : ℂ)) :
    f ∈ polySubalgebra σ hσ := by
  have hpoly : polySubalgebra σ hσ = Algebra.adjoin ℂ {coordRe σ hσ, coordIm σ hσ} := rfl
  have hx : coordRe σ hσ ∈ polySubalgebra σ hσ := hpoly ▸ Algebra.subset_adjoin (by simp)
  have hy : coordIm σ hσ ∈ polySubalgebra σ hσ := hpoly ▸ Algebra.subset_adjoin (by simp)
  have heq : f = (a : ℂ) • coordRe σ hσ + (b : ℂ) • coordIm σ hσ +
      algebraMap ℂ (PlanarBV σ) (c : ℂ) := by
    ext z
    rw [hf z, add_apply, add_apply, smul_apply, smul_apply, coordRe_apply, coordIm_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, mul_one]
    push_cast; ring
  rw [heq]
  exact add_mem (add_mem (Subalgebra.smul_mem _ hx _) (Subalgebra.smul_mem _ hy _))
    (Subalgebra.algebraMap_mem _ _)

private lemma algHom_mem_planarAC_of_continuous {τ σ : Set ℂ} (hτ : Bornology.IsBounded τ)
    (hσ : Bornology.IsBounded σ) (φ : PlanarBV τ →ₐ[ℂ] PlanarBV σ)
    (hcont : Continuous φ)
    (hpoly : ∀ p ∈ polySubalgebra τ hτ, φ p ∈ polySubalgebra σ hσ)
    {u : PlanarBV τ} (hu : u ∈ planarAC τ hτ) :
    φ u ∈ planarAC σ hσ := by
  have hac₁ : planarAC τ hτ = (polySubalgebra τ hτ).topologicalClosure := rfl
  have hac₂ : planarAC σ hσ = (polySubalgebra σ hσ).topologicalClosure := rfl
  have hle : polySubalgebra τ hτ ≤ (planarAC σ hσ).comap φ := fun p hp ↦ by
    change φ p ∈ planarAC σ hσ
    exact hac₂ ▸ Subalgebra.le_topologicalClosure _ (hpoly p hp)
  have hclosed : IsClosed (((planarAC σ hσ).comap φ : Subalgebra ℂ (PlanarBV τ)) :
      Set (PlanarBV τ)) :=
    (hac₂ ▸ Subalgebra.isClosed_topologicalClosure _).preimage hcont
  exact (hac₁ ▸ Subalgebra.topologicalClosure_minimal hle hclosed) hu

/-- Extending any polynomial `p ∈ 𝒫₂(ℓ.proj '' σ)` constantly along lines orthogonal to `ℓ`
yields an element of `𝒫₂(σ)`. -/
theorem extAlongLine_mem_polySubalgebra {σ : Set ℂ} (hσ : Bornology.IsBounded σ) (ℓ : PlanarLine)
    {p : PlanarBV (ℓ.proj '' σ)}
    (hp : p ∈ polySubalgebra (ℓ.proj '' σ) (ℓ.isBounded_image_proj hσ)) :
    extAlongLine ℓ σ p ∈ polySubalgebra σ hσ := by
  set hσ' := ℓ.isBounded_image_proj hσ
  have hpoly₁ : polySubalgebra (ℓ.proj '' σ) hσ' =
      Algebra.adjoin ℂ {coordRe (ℓ.proj '' σ) hσ', coordIm (ℓ.proj '' σ) hσ'} := rfl
  have hsub : polySubalgebra (ℓ.proj '' σ) hσ' ≤
      (polySubalgebra σ hσ).comap (extAlongLine ℓ σ) := by
    rw [hpoly₁, Algebra.adjoin_le_iff]
    rintro g (rfl | rfl)
    · exact linearCoord_mem_polySubalgebra hσ (ℓ.proj.linear 1).re
        (ℓ.proj.linear Complex.I).re (ℓ.proj 0).re _ fun z ↦ by
          apply congrArg Complex.ofReal
          change (ℓ.proj z.1).re = _
          rw [affineMap_apply_eq_re_im ℓ.proj z.1]
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          ring
    · exact linearCoord_mem_polySubalgebra hσ (ℓ.proj.linear 1).im
        (ℓ.proj.linear Complex.I).im (ℓ.proj 0).im _ fun z ↦ by
          apply congrArg Complex.ofReal
          change (ℓ.proj z.1).im = _
          rw [affineMap_apply_eq_re_im ℓ.proj z.1]
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          ring
  exact hsub hp

/-- Extending an absolutely continuous function `u ∈ AC(ℓ.proj '' σ)` constantly along lines
orthogonal to `ℓ` yields an absolutely continuous function in `AC(σ)`. -/
theorem extAlongLine_mem_planarAC {σ : Set ℂ} (hσ : Bornology.IsBounded σ) (ℓ : PlanarLine)
    {u : PlanarBV (ℓ.proj '' σ)}
    (hu : u ∈ planarAC (ℓ.proj '' σ) (ℓ.isBounded_image_proj hσ)) :
    extAlongLine ℓ σ u ∈ planarAC σ hσ :=
  algHom_mem_planarAC_of_continuous (ℓ.isBounded_image_proj hσ) hσ (extAlongLine ℓ σ)
    (extAlongLineCLM ℓ σ).continuous (fun _ hp ↦ extAlongLine_mem_polySubalgebra hσ ℓ hp) hu

/-- Extending any polynomial `p ∈ 𝒫₂(realProjSet σ)` constantly along vertical lines yields an
element of `𝒫₂(σ)`. -/
theorem extRealAxis_mem_polySubalgebra {σ : Set ℂ} (hσ : Bornology.IsBounded σ)
    {p : PlanarBV (realProjSet σ)}
    (hp : p ∈ polySubalgebra (realProjSet σ) (isBounded_realProjSet hσ)) :
    extRealAxis σ p ∈ polySubalgebra σ hσ := by
  set hσR := isBounded_realProjSet hσ
  have hpoly₁ : polySubalgebra (realProjSet σ) hσR =
      Algebra.adjoin ℂ {coordRe (realProjSet σ) hσR, coordIm (realProjSet σ) hσR} := rfl
  have hsub : polySubalgebra (realProjSet σ) hσR ≤
      (polySubalgebra σ hσ).comap (extRealAxis σ) := by
    rw [hpoly₁, Algebra.adjoin_le_iff]
    rintro g (rfl | rfl)
    · exact linearCoord_mem_polySubalgebra hσ 1 0 0 _ fun z ↦ by simp
    · exact linearCoord_mem_polySubalgebra hσ 0 0 0 _ fun z ↦ by simp
  exact hsub hp

/-- Extending an absolutely continuous function `u ∈ AC(realProjSet σ)` constantly along vertical
lines (`û(x + iy) = u(x)`) yields an absolutely continuous function in `AC(σ)`. -/
theorem extRealAxis_mem_planarAC {σ : Set ℂ} (hσ : Bornology.IsBounded σ)
    {u : PlanarBV (realProjSet σ)}
    (hu : u ∈ planarAC (realProjSet σ) (isBounded_realProjSet hσ)) :
    extRealAxis σ u ∈ planarAC σ hσ :=
  algHom_mem_planarAC_of_continuous (isBounded_realProjSet hσ) hσ (extRealAxis σ)
    (extRealAxisCLM σ).continuous (fun _ hp ↦ extRealAxis_mem_polySubalgebra hσ hp) hu

end PlanarBV

end

end Papers.arxiv_2206_00986

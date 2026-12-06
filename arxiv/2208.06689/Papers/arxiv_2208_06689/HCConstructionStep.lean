module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_06689.Defs
public import Papers.arxiv_2208_06689.HCConstructionState

/-!
# Bridging, Path-Extension DP, and Coloring Evaluators for Proposition 10

This module provides the first half of the `HCOMP` diagonalization forest construction from Felix
Weilacher, *Computable vs Descriptive Combinatorics of Local Problems on Trees*
(`arXiv:2208.06689`, Proposition 10 and Claim 11, `main.tex:173-262`):

- `bridgeVirtual` and its primitive-recursiveness and structural specification,
- finite LCL encoding `FinLCL`, path-extension dynamic programming `pathColorableDP`, and
  `BadWitnessTable` for non-full LCLs,
- per-slice state `SliceState`, bounded partial-recursive color evaluator `evalCol`, vertex
  multiset classifier `vertColorIdx`, and path-coloring check `pathColorOk`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06689

/-! ### Part 1: Bridging Two Virtual Edges (`bridgeVirtual`) -/

/-- Edge index of the `k`-th active virtual edge in `bridgeChain Δ g e₁ k`. -/
private def chainEdge (Δ : ℕ) (g : FinGraph) (e₁ k : ℕ) : ℕ :=
  if k == 0 then e₁ else g.nextE + (k - 1) * (Δ - 1)

/-- `k`-step `addLeaf` chain extending virtual edge `e₁`. -/
private def bridgeChain (Δ : ℕ) (g : FinGraph) (e₁ : ℕ) : ℕ → FinGraph
  | 0 => g
  | k + 1 => addLeaf Δ (bridgeChain Δ g e₁ k) (chainEdge Δ g e₁ k)

/-- Bridge virtual edge `e₁` to virtual edge `e₂` using `s ≥ 1` fresh vertices.
Returns `(g', newVerts, newEdges)` with `newVerts.length = s` and `newEdges.length = s + 1`. -/
def bridgeVirtual (Δ : ℕ) (g : FinGraph) (e₁ e₂ s : ℕ) : FinGraph × List ℕ × List ℕ :=
  (joinVertex Δ (bridgeChain Δ g e₁ (s - 1)) (chainEdge Δ g e₁ (s - 1)) e₂,
   (List.range s).map (fun j ↦ g.nextV + j),
   (e₁ :: (List.range (s - 1)).map (fun j ↦ g.nextE + j * (Δ - 1))) ++ [e₂])

private lemma primrec_chainEdge (Δ : ℕ) :
    Primrec (fun q : FinGraph × ℕ × ℕ ↦ chainEdge Δ q.1 q.2.1 q.2.2) :=
  hc_primrec_ite_bool (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
    (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_add.comp (primrec_finGraph_nextE.comp Primrec.fst)
      (Primrec.nat_mul.comp
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))
        (Primrec.const (Δ - 1))))

lemma primrec_bridgeVirtual (Δ : ℕ) :
    Primrec (fun q : FinGraph × ℕ × ℕ × ℕ ↦ bridgeVirtual Δ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let hs : Primrec (fun q : FinGraph × ℕ × ℕ × ℕ ↦ q.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let he₁ : Primrec (fun q : FinGraph × ℕ × ℕ × ℕ ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  let he₂ : Primrec (fun q : FinGraph × ℕ × ℕ × ℕ ↦ q.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let hchain : Primrec (fun q : FinGraph × ℕ × ℕ × ℕ ↦ bridgeChain Δ q.1 q.2.1 (q.2.2.2 - 1)) := by
    refine (Primrec.nat_rec' (Primrec.nat_sub.comp hs (Primrec.const 1)) Primrec.fst
      ((primrec_addLeaf Δ).comp (Primrec.snd.comp Primrec.snd)
        ((primrec_chainEdge Δ).comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (he₁.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))))).to₂).of_eq
      fun q ↦ ?_
    suffices ∀ k, Nat.rec (motive := fun _ ↦ FinGraph) q.1
        (fun k acc ↦ addLeaf Δ acc (chainEdge Δ q.1 q.2.1 k)) k = bridgeChain Δ q.1 q.2.1 k from
      this (q.2.2.2 - 1)
    intro k; induction k with | zero => rfl | succ k ih => simp [bridgeChain, ih]
  let hce := (primrec_chainEdge Δ).comp
    (Primrec.pair Primrec.fst (Primrec.pair he₁ (Primrec.nat_sub.comp hs (Primrec.const 1))))
  exact Primrec.pair
    ((primrec_joinVertex Δ).comp (Primrec.pair hchain (Primrec.pair hce he₂)))
    (Primrec.pair
      (Primrec.list_map (Primrec.list_range.comp hs)
        (Primrec.nat_add.comp ((primrec_finGraph_nextV.comp Primrec.fst).comp Primrec.fst)
          Primrec.snd).to₂)
      (Primrec.list_concat.comp
        (Primrec.list_cons.comp he₁
          (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp hs (Primrec.const 1)))
            (Primrec.nat_add.comp ((primrec_finGraph_nextE.comp Primrec.fst).comp Primrec.fst)
              (Primrec.nat_mul.comp Primrec.snd (Primrec.const (Δ - 1)))).to₂))
        he₂))

private structure ChainInv (Δ : ℕ) (g : FinGraph) (e₁ e₂ u₁ u₂ k : ℕ)
    (hu₁c : u₁ < g.comp.length) (gk : FinGraph) : Prop where
  valid : FinGraphValid Δ gk
  ext : FinGraphExt g gk
  nv : gk.nextV = g.nextV + k
  ne : gk.nextE = g.nextE + k * (Δ - 1)
  ek_lt : chainEdge Δ g e₁ k < gk.nextE
  ek_virt : gk.eEnds[chainEdge Δ g e₁ k]'ek_lt = (if k = 0 then u₁ else g.nextV + (k - 1), none)
  e2_lt : e₂ < gk.nextE
  e2_virt : gk.eEnds[e₂]'e2_lt = (u₂, none)
  edges : ∀ j < k, ∃ hej : chainEdge Δ g e₁ j < gk.nextE,
    gk.eEnds[chainEdge Δ g e₁ j]'hej = (if j = 0 then u₁ else g.nextV + (j - 1), some (g.nextV + j))
  vcomp : ∀ j < k, ∀ hj' : g.nextV + j < gk.comp.length, gk.comp[g.nextV + j]'hj' = g.comp[u₁]'hu₁c
  xcomp : ∀ x (hx : x < g.comp.length) (hx' : x < gk.comp.length), gk.comp[x]'hx' = g.comp[x]'hx

private lemma bridgeChain_inv {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : FinGraph} (hg : FinGraphValid Δ g)
    {e₁ e₂ u₁ u₂ : ℕ} (h₁ : e₁ < g.nextE) (h₂ : e₂ < g.nextE)
    (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (hu₁c : u₁ < g.comp.length) (hu₂c : u₂ < g.comp.length)
    (hcomp_ne : g.comp[u₁]'hu₁c ≠ g.comp[u₂]'hu₂c) :
    ∀ k, ChainInv Δ g e₁ e₂ u₁ u₂ k hu₁c (bridgeChain Δ g e₁ k) := by
  intro k; induction k with
  | zero =>
    exact ⟨hg, FinGraphExt.refl g, by simp [bridgeChain], by simp [bridgeChain],
      by simpa [bridgeChain, chainEdge] using h₁, by simpa [bridgeChain, chainEdge] using hv₁,
      h₂, hv₂, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
      fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    set gk := bridgeChain Δ g e₁ k
    let uk := if k = 0 then u₁ else g.nextV + (k - 1)
    have hval' := addLeaf_valid hΔ ih.valid ih.ek_lt ih.ek_virt
    have hext' := addLeaf_ext (Δ := Δ) ih.ek_lt ih.ek_virt
    have hnv' := addLeaf_nextV (Δ := Δ) ih.ek_lt ih.ek_virt
    have hne' := addLeaf_nextE (Δ := Δ) ih.ek_lt ih.ek_virt
    have hnv_k1 : (addLeaf Δ gk (chainEdge Δ g e₁ k)).nextV = g.nextV + (k + 1) := by
      rw [hnv', ih.nv]; omega
    have hne_k1 : (addLeaf Δ gk (chainEdge Δ g e₁ k)).nextE = g.nextE + (k + 1) * (Δ - 1) := by
      rw [hne', ih.ne, Nat.succ_mul]; omega
    have hce_k1 : chainEdge Δ g e₁ (k + 1) = gk.nextE := by simp [chainEdge, ih.ne]
    have huk_lt : uk < gk.comp.length := ih.valid.eEnds_fst_comp_lt ih.ek_lt ih.ek_virt
    have hcomp_uk : gk.comp[uk]'huk_lt = g.comp[u₁]'hu₁c := by
      by_cases hk0 : k = 0
      · simp only [uk, hk0, ↓reduceIte]; exact ih.xcomp u₁ hu₁c _
      · simp only [uk, hk0, ↓reduceIte]; exact ih.vcomp (k - 1) (by omega) _
    have hu2_gk : u₂ < gk.comp.length := ih.valid.eEnds_fst_comp_lt ih.e2_lt ih.e2_virt
    have he2_ne : e₂ ≠ chainEdge Δ g e₁ k := fun h ↦ by
      have hv_eq : gk.eEnds[chainEdge Δ g e₁ k]'ih.ek_lt = (u₂, none) := by
        convert ih.e2_virt using 2; exact h.symm
      rw [ih.ek_virt] at hv_eq
      have hu2_eq : uk = u₂ := (Prod.mk.inj hv_eq).1
      exact hcomp_ne (hcomp_uk.symm.trans (by simp only [hu2_eq]; exact ih.xcomp u₂ hu₂c hu2_gk))
    change ChainInv Δ g e₁ e₂ u₁ u₂ (k + 1) hu₁c (addLeaf Δ gk (chainEdge Δ g e₁ k))
    refine ⟨hval', ih.ext.trans hext', hnv_k1, hne_k1, by rw [hce_k1, hne']; omega, ?_,
      by rw [hne']; have := ih.e2_lt; omega, ?_, fun j hj ↦ ?_, fun j hj hj' ↦ ?_,
      fun x hx hx' ↦ ?_⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hce_k1]
      simpa [ih.nv] using addLeaf_eEnds_ge (Δ := Δ) ih.ek_lt ih.ek_virt le_rfl (by rw [hne']; omega)
    · exact (addLeaf_eEnds_old ih.ek_lt ih.ek_virt ih.e2_lt he2_ne _).trans ih.e2_virt
    · by_cases hjk : j < k
      · obtain ⟨hej_lt, hej_eq⟩ := ih.edges j hjk
        exact ⟨by rw [hne']; omega, Prod.ext ((hext'.eEnds_fst_eq _ hej_lt).trans (by rw [hej_eq]))
          (hext'.eEnds_snd_mono _ hej_lt _ (by rw [hej_eq]))⟩
      · obtain rfl : j = k := by omega
        exact ⟨by rw [hne']; have := ih.ek_lt; omega, by
          simpa [ih.nv] using addLeaf_eEnds_self (Δ := Δ) ih.ek_lt ih.ek_virt
            (by rw [hne']; have := ih.ek_lt; omega)⟩
    · by_cases hjk : j < k
      · have hj_gk : g.nextV + j < gk.comp.length := by rw [ih.valid.comp_len, ih.nv]; omega
        rw [addLeaf_comp_old ih.ek_lt ih.ek_virt hj_gk hj']; exact ih.vcomp j hjk hj_gk
      · obtain rfl : j = k := by omega
        simpa [ih.nv] using (addLeaf_comp_new ih.valid ih.ek_lt ih.ek_virt
          (by simpa [ih.nv] using hj')).trans hcomp_uk
    · have hx_gk : x < gk.comp.length := by
        rw [ih.valid.comp_len]; rw [hg.comp_len] at hx; exact Nat.lt_of_lt_of_le hx ih.ext.nextV_le
      rw [addLeaf_comp_old ih.ek_lt ih.ek_virt hx_gk hx']; exact ih.xcomp x hx hx_gk

lemma bridgeVirtual_spec {Δ : ℕ} (hΔ : 2 ≤ Δ) {g : FinGraph} (hg : FinGraphValid Δ g)
    {e₁ e₂ u₁ u₂ s : ℕ} (hs : 1 ≤ s) (h₁ : e₁ < g.nextE) (h₂ : e₂ < g.nextE)
    (hv₁ : g.eEnds[e₁] = (u₁, none)) (hv₂ : g.eEnds[e₂] = (u₂, none))
    (hu₁c : u₁ < g.comp.length) (hu₂c : u₂ < g.comp.length)
    (hcomp_ne : g.comp[u₁]'hu₁c ≠ g.comp[u₂]'hu₂c) :
    let g' := (bridgeVirtual Δ g e₁ e₂ s).1
    let newVs := (bridgeVirtual Δ g e₁ e₂ s).2.1
    let newEs := (bridgeVirtual Δ g e₁ e₂ s).2.2
    FinGraphValid Δ g' ∧ FinGraphExt g g' ∧
    newVs.length = s ∧ newEs.length = s + 1 ∧ newVs.Nodup ∧
    (∀ v ∈ newVs, g.nextV ≤ v ∧ v < g'.nextV) ∧ (∀ e ∈ newEs, e < g'.nextE) ∧
    (∀ h0 : 0 < newEs.length, newEs[0]'h0 = e₁) ∧
    (∀ hls : s < newEs.length, newEs[s]'hls = e₂) ∧
    (∀ (h0 : 0 < newEs.length) (hv0 : 0 < newVs.length) (he : newEs[0]'h0 < g'.nextE),
      g'.eEnds[newEs[0]'h0]'he = (u₁, some (newVs[0]'hv0))) ∧
    (∀ (hls : s < newEs.length) (hvl : s - 1 < newVs.length) (he : newEs[s]'hls < g'.nextE),
      g'.eEnds[newEs[s]'hls]'he = (u₂, some (newVs[s - 1]'hvl))) ∧
    (∀ j (_ : j + 1 < s) (hej : j + 1 < newEs.length) (hvj : j < newVs.length)
      (hvj1 : j + 1 < newVs.length),
      ∃ he : newEs[j + 1]'hej < g'.nextE,
        g'.eEnds[newEs[j + 1]'hej]'he = (newVs[j]'hvj, some (newVs[j + 1]'hvj1))) ∧
    (∀ v ∈ newVs, ∀ hv' : v < g'.comp.length, g'.comp[v]'hv' = g.comp[u₁]'hu₁c) ∧
    (∀ x (hx : x < g.comp.length) (hx' : x < g'.comp.length),
      g'.comp[x]'hx' = if g.comp[x] == g.comp[u₂]'hu₂c then g.comp[u₁]'hu₁c else g.comp[x]) := by
  dsimp only [bridgeVirtual]
  set gk := bridgeChain Δ g e₁ (s - 1)
  have ih : ChainInv Δ g e₁ e₂ u₁ u₂ (s - 1) hu₁c gk :=
    bridgeChain_inv hΔ hg h₁ h₂ hv₁ hv₂ hu₁c hu₂c hcomp_ne (s - 1)
  let uk := if s - 1 = 0 then u₁ else g.nextV + (s - 1 - 1)
  have huk_lt : uk < gk.comp.length := ih.valid.eEnds_fst_comp_lt ih.ek_lt ih.ek_virt
  have hu2_lt : u₂ < gk.comp.length := ih.valid.eEnds_fst_comp_lt ih.e2_lt ih.e2_virt
  have huk_comp : gk.comp[uk]'huk_lt = g.comp[u₁]'hu₁c := by
    by_cases hs1 : s - 1 = 0
    · simp only [uk, hs1, ↓reduceIte]; exact ih.xcomp u₁ hu₁c _
    · simp only [uk, hs1, ↓reduceIte]; exact ih.vcomp (s - 1 - 1) (by omega) _
  have hu2_comp : gk.comp[u₂]'hu2_lt = g.comp[u₂]'hu₂c := ih.xcomp u₂ hu₂c hu2_lt
  have hcomp_ne_k : gk.comp[uk]'huk_lt ≠ gk.comp[u₂]'hu2_lt := by
    rw [huk_comp, hu2_comp]; exact hcomp_ne
  have hek_ne : chainEdge Δ g e₁ (s - 1) ≠ e₂ := fun h ↦ by
    have hv_eq : gk.eEnds[e₂]'ih.e2_lt = (uk, none) := by convert ih.ek_virt using 2; exact h.symm
    rw [ih.e2_virt] at hv_eq; exact hcomp_ne_k (by simp only [(Prod.mk.inj hv_eq).1])
  have hval' := joinVertex_valid hΔ ih.valid ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt hcomp_ne_k
  have hext' := joinVertex_ext (Δ := Δ) ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt hek_ne
  have hnv' := joinVertex_nextV (Δ := Δ) ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt
  have hne' := joinVertex_nextE (Δ := Δ) ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt
  set pref := e₁ :: (List.range (s - 1)).map (fun j ↦ g.nextE + j * (Δ - 1))
  have hpref_len : pref.length = s := by simp [pref]; omega
  have hes_0 : ∀ h0 : 0 < (pref ++ [e₂]).length, (pref ++ [e₂])[0]'h0 = e₁ := fun _ ↦ rfl
  have hes_last : ∀ hls : s < (pref ++ [e₂]).length, (pref ++ [e₂])[s]'hls = e₂ := fun hls ↦ by
    rw [List.getElem_append_right (by omega)]; simp [hpref_len]
  have hes_mid : ∀ j (_ : j + 1 < s) (hej : j + 1 < (pref ++ [e₂]).length),
      (pref ++ [e₂])[j + 1]'hej = chainEdge Δ g e₁ (j + 1) := fun j hj hej ↦ by
    rw [List.getElem_append_left (by omega)]; simp [pref, chainEdge]
  refine ⟨hval', ih.ext.trans hext', by simp, by simp [hpref_len],
    List.nodup_range.map (fun _ _ h ↦ by omega), fun v hv ↦ ?_, fun e he ↦ ?_, hes_0, hes_last,
    fun h0 hv0 he0 ↦ ?_, fun hls hvl hes ↦ ?_, fun j hj hej hvj hvj1 ↦ ?_,
    fun v hv hv' ↦ ?_, fun x hx hx' ↦ ?_⟩
  · simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨j, hj, rfl⟩; rw [hnv', ih.nv]
    omega
  · simp only [List.mem_append, List.mem_singleton] at he; rcases he with he | rfl
    · simp only [pref, List.mem_cons, List.mem_map, List.mem_range] at he
      rcases he with rfl | ⟨j, hj, rfl⟩
      · have := ih.ext.nextE_le; rw [hne']; omega
      · rw [hne', ih.ne]
        have hmul : (j + 1) * (Δ - 1) ≤ (s - 1) * (Δ - 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hmul; omega
    · rw [hne']; have := ih.e2_lt; omega
  · simp only [hes_0 h0, List.getElem_map, List.getElem_range, add_zero]
    by_cases hs1 : s = 1
    · subst hs1
      have he1' : e₁ < (joinVertex Δ gk (chainEdge Δ g e₁ (1 - 1)) e₂).nextE := by
        simpa [hes_0 h0] using he0
      simpa [chainEdge, uk, ih.nv] using
        joinVertex_eEnds_left (Δ := Δ) ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt hek_ne he1'
    · obtain ⟨h0k, he0k⟩ := ih.edges 0 (by omega)
      simp only [chainEdge, ↓reduceIte, beq_self_eq_true, add_zero] at h0k he0k
      exact Prod.ext ((hext'.eEnds_fst_eq e₁ h0k).trans (by rw [he0k]))
        (hext'.eEnds_snd_mono e₁ h0k _ (by rw [he0k]))
  · simp only [hes_last hls, List.getElem_map, List.getElem_range]
    simpa [ih.nv] using joinVertex_eEnds_right (Δ := Δ) ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt
      (by simpa [hes_last hls] using hes)
  · simp only [hes_mid j hj hej, List.getElem_map, List.getElem_range]
    by_cases hjk : j + 1 < s - 1
    · obtain ⟨hej_lt, hej_eq⟩ := ih.edges (j + 1) hjk
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hej_eq
      exact ⟨by rw [hne']; omega, Prod.ext ((hext'.eEnds_fst_eq _ hej_lt).trans (by rw [hej_eq]))
        (hext'.eEnds_snd_mono _ hej_lt _ (by rw [hej_eq]))⟩
    · have hjeq : j + 1 = s - 1 := by omega
      have he_lt : chainEdge Δ g e₁ (j + 1) <
          (joinVertex Δ gk (chainEdge Δ g e₁ (s - 1)) e₂).nextE := by
        rw [hjeq, hne']; have := ih.ek_lt; omega
      refine ⟨he_lt, ?_⟩
      have hlj := joinVertex_eEnds_left (Δ := Δ) ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt hek_ne
        (by simpa [hjeq] using he_lt)
      have huk_eq : (if s - 1 = 0 then u₁ else g.nextV + (s - 1 - 1)) = g.nextV + j := by
        simp only [show s - 1 ≠ 0 by omega, ↓reduceIte]; omega
      simpa [hjeq, huk_eq, ih.nv] using hlj
  · simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨j, hj, rfl⟩
    by_cases hjk : j < s - 1
    · have hj_gk : g.nextV + j < gk.comp.length := by rw [ih.valid.comp_len, ih.nv]; omega
      rw [joinVertex_comp_old ih.valid ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt hj_gk hv',
        ih.vcomp j hjk hj_gk, hu2_comp, huk_comp, beq_false_of_ne hcomp_ne]; rfl
    · have hjeq : j = s - 1 := by omega
      simpa [hjeq, ih.nv] using (joinVertex_comp_new ih.valid ih.ek_lt ih.e2_lt ih.ek_virt
        ih.e2_virt (by simpa [hjeq, ih.nv] using hv')).trans huk_comp
  · have hx_gk : x < gk.comp.length := by
      rw [ih.valid.comp_len]; rw [hg.comp_len] at hx; exact Nat.lt_of_lt_of_le hx ih.ext.nextV_le
    rw [joinVertex_comp_old ih.valid ih.ek_lt ih.e2_lt ih.ek_virt ih.e2_virt hx_gk hx',
      ih.xcomp x hx hx_gk, hu2_comp, huk_comp]

/-! ### Part 2: Finite LCL Encoding & Path-Extension DP -/

/-- Canonical finite LCL data encoded on `Fin q` (colors) and `Fin nV` (allowed vertex multisets).
`vList[c]` is a list of length `Δ` over `Fin q` representing the `c`-th multiset in `P.V`,
and `edgeOk α β` tests `{α, β} ∈ P.E`. -/
structure FinLCL (Δ : ℕ) where
  /-- Number of half-edge colors. -/
  q : ℕ
  hq : 0 < q
  /-- Number of distinct allowed vertex multisets. -/
  nV : ℕ
  hnV : 0 < nV
  /-- Canonical list of length-`Δ` color lists representing the allowed vertex multisets. -/
  vList : List (List ℕ)
  vList_len : vList.length = nV
  vList_inner : ∀ c (hc : c < nV), (vList[c]'(vList_len.symm ▸ hc)).length = Δ
  vList_lt : ∀ c (hc : c < nV), ∀ x ∈ vList[c]'(vList_len.symm ▸ hc), x < q
  vList_nodup : ∀ c₁ (h₁ : c₁ < nV) c₂ (h₂ : c₂ < nV),
    (vList[c₁]'(vList_len.symm ▸ h₁)).Perm (vList[c₂]'(vList_len.symm ▸ h₂)) → c₁ = c₂
  /-- Symmetric boolean predicate testing whether an unordered pair of colors is edge-allowed. -/
  edgeOk : ℕ → ℕ → Bool
  edgeOk_symm : ∀ a b, edgeOk a b = edgeOk b a
  edgeOk_prim : Primrec₂ edgeOk

/-- Does `l` (representing a vertex multiset) contain two distinct positions carrying `u` and `w`?
Equivalently, `{u, w} ≤ ↑l` as multisets. -/
private def hasTwoColors (l : List ℕ) (u w : ℕ) : Bool :=
  if u == w then decide (2 ≤ l.count u)
  else decide (1 ≤ l.count u) && decide (1 ≤ l.count w)

private lemma hasTwoColors_iff {l : List ℕ} {u w : ℕ} :
    hasTwoColors l u w = true ↔ ({u, w} : Multiset ℕ) ≤ ↑l := by
  rw [Multiset.le_iff_count]; simp only [hasTwoColors]
  have hcnt : ∀ x : ℕ, Multiset.count x ({u, w} : Multiset ℕ) =
      (if x = u then 1 else 0) + (if x = w then 1 else 0) := fun x ↦ by
    change Multiset.count x (u ::ₘ {w}) = _
    rw [Multiset.count_cons, Multiset.count_singleton]; omega
  by_cases huw : u = w
  · subst huw; simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
    constructor
    · intro h2 x; rw [hcnt x, Multiset.coe_count]; split_ifs with h <;> simp_all
    · intro h; have := h u; rw [hcnt u, Multiset.coe_count] at this; simp at this; omega
  · simp only [beq_false_of_ne huw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hu, hw⟩ x; rw [hcnt x, Multiset.coe_count]
      split_ifs with h1 h2 <;> simp_all
    · intro h
      have h1 := h u; have h2 := h w
      rw [hcnt u, Multiset.coe_count] at h1; rw [hcnt w, Multiset.coe_count] at h2
      simp only [↓reduceIte, huw, Ne.symm huw, add_zero, zero_add] at h1 h2; exact ⟨h1, h2⟩

/-- One DP reachability step: given allowed multiset indices `vp` and a boolean table `S` of
length `L.q`, compute the next reachable outgoing color table of length `L.q`. -/
private def dpStep {Δ : ℕ} (L : FinLCL Δ) (vp : List ℕ) (S : List Bool) : List Bool :=
  (List.range L.q).map fun w ↦
    (List.range L.q).any fun u ↦
      (S[u]?).getD false &&
        vp.any fun c ↦
          let m := (L.vList[c]?).getD []
          (List.range L.q).any fun u' ↦ L.edgeOk u u' && hasTwoColors m u' w

/-- Reachability table after `k` internal vertices starting from outgoing color `α`. -/
private def dpRun {Δ : ℕ} (L : FinLCL Δ) (vp : List ℕ) (α : ℕ) : ℕ → List Bool
  | 0 => (List.range L.q).map (fun x ↦ x == α)
  | k + 1 => dpStep L vp (dpRun L vp α k)

/-- Boolean DP checking whether a `vp`-valid path coloring of length `l ≥ 1` exists with
outgoing color `α` at `0` and incoming color `β` at `l`. -/
def pathColorableDP {Δ : ℕ} (L : FinLCL Δ) (vp : List ℕ) (α β l : ℕ) : Bool :=
  if l == 0 then false
  else
    let S := dpRun L vp α (l - 1)
    (List.range L.q).any fun u ↦ (S[u]?).getD false && L.edgeOk u β

private lemma primrec_list_count_nat : Primrec₂ (fun (l : List ℕ) (a : ℕ) ↦ l.count a) := by
  have h : Primrec (fun p : List ℕ × ℕ ↦ (p.1.filter fun x ↦ x == p.2).length) :=
    Primrec.list_length.comp
      (hc_primrec_list_filter (Primrec.fst : Primrec fun p : List ℕ × ℕ ↦ p.1)
        (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)
  exact h.of_eq fun p ↦ (List.count_eq_length_filter (a := p.2) (l := p.1)).symm

private lemma primrec_hasTwoColors :
    Primrec (fun p : List ℕ × ℕ × ℕ ↦ hasTwoColors p.1 p.2.1 p.2.2) := by
  let hl : Primrec (fun p : List ℕ × ℕ × ℕ ↦ p.1) := Primrec.fst
  let hu : Primrec (fun p : List ℕ × ℕ × ℕ ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  let hw : Primrec (fun p : List ℕ × ℕ × ℕ ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  let hcu := primrec_list_count_nat.comp hl hu
  let hcw := primrec_list_count_nat.comp hl hw
  exact hc_primrec_ite_bool (Primrec.beq.comp hu hw)
    ((Primrec.nat_le.comp (Primrec.const 2) hcu).decide)
    (Primrec.and.comp ((Primrec.nat_le.comp (Primrec.const 1) hcu).decide)
      ((Primrec.nat_le.comp (Primrec.const 1) hcw).decide))

private lemma primrec_dpStep {Δ : ℕ} (L : FinLCL Δ) : Primrec₂ (dpStep L) := by
  have hinner : Primrec₂ (fun (p : (List ℕ × List Bool) × ℕ × ℕ) (c : ℕ) ↦
      let m := (L.vList[c]?).getD []
      (List.range L.q).any fun u' ↦ L.edgeOk p.2.2 u' && hasTwoColors m u' p.2.1) := by
    let hm : Primrec (fun q : ((List ℕ × List Bool) × ℕ × ℕ) × ℕ ↦ (L.vList[q.2]?).getD []) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const L.vList) Primrec.snd)
        (Primrec.const [])
    let hu : Primrec (fun q : ((List ℕ × List Bool) × ℕ × ℕ) × ℕ ↦ q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    let hw : Primrec (fun q : ((List ℕ × List Bool) × ℕ × ℕ) × ℕ ↦ q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    exact hc_primrec_list_any (Primrec.const (List.range L.q))
      (Primrec.and.comp
        (L.edgeOk_prim.comp (hu.comp Primrec.fst) Primrec.snd)
        (primrec_hasTwoColors.comp
          (Primrec.pair (hm.comp Primrec.fst)
            (Primrec.pair Primrec.snd (hw.comp Primrec.fst))))).to₂
  have hmid : Primrec₂ (fun (p : (List ℕ × List Bool) × ℕ) (u : ℕ) ↦
      (p.1.2[u]?).getD false &&
        p.1.1.any fun c ↦
          let m := (L.vList[c]?).getD []
          (List.range L.q).any fun u' ↦ L.edgeOk u u' && hasTwoColors m u' p.2) :=
    Primrec.and.comp
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.const false))
      (hc_primrec_list_any (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (hinner.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))) Primrec.snd).to₂)
  exact Primrec.list_map (Primrec.const (List.range L.q))
    (hc_primrec_list_any (Primrec.const (List.range L.q)) hmid).to₂

lemma primrec_pathColorableDP {Δ : ℕ} (L : FinLCL Δ) :
    Primrec (fun p : List ℕ × ℕ × ℕ × ℕ ↦ pathColorableDP L p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let hvp : Primrec (fun p : List ℕ × ℕ × ℕ × ℕ ↦ p.1) := Primrec.fst
  let hα : Primrec (fun p : List ℕ × ℕ × ℕ × ℕ ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  let hβ : Primrec (fun p : List ℕ × ℕ × ℕ × ℕ ↦ p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let hl : Primrec (fun p : List ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hrun : Primrec (fun p : List ℕ × ℕ × ℕ × ℕ ↦ dpRun L p.1 p.2.1 (p.2.2.2 - 1)) := by
    refine (Primrec.nat_rec' (Primrec.nat_sub.comp hl (Primrec.const 1))
      (Primrec.list_map (Primrec.const (List.range L.q))
        (Primrec.beq.comp Primrec.snd (hα.comp Primrec.fst)).to₂)
      ((primrec_dpStep L).comp (hvp.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun p ↦ ?_
    suffices ∀ k, Nat.rec (motive := fun _ ↦ List Bool)
        ((List.range L.q).map (fun x ↦ x == p.2.1)) (fun _ acc ↦ dpStep L p.1 acc) k =
        dpRun L p.1 p.2.1 k from this (p.2.2.2 - 1)
    intro k; induction k with | zero => rfl | succ k ih => simp [dpRun, ih]
  exact hc_primrec_ite_bool (Primrec.beq.comp hl (Primrec.const 0)) (Primrec.const false)
    (hc_primrec_list_any (Primrec.const (List.range L.q))
      (Primrec.and.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hrun.comp Primrec.fst) Primrec.snd)
          (Primrec.const false))
        (L.edgeOk_prim.comp Primrec.snd (hβ.comp Primrec.fst))).to₂)

private lemma dpRun_length {Δ : ℕ} (L : FinLCL Δ) (vp : List ℕ) (α k : ℕ) :
    (dpRun L vp α k).length = L.q := by
  cases k with | zero => simp [dpRun] | succ k => simp [dpRun, dpStep]

/-- Inductive reachability relation corresponding to `dpRun`. -/
private def dpReach {Δ : ℕ} (L : FinLCL Δ) (vp : List ℕ) (α : ℕ) : ℕ → ℕ → Prop
  | 0, w => w < L.q ∧ w = α
  | k + 1, w => w < L.q ∧ ∃ u < L.q, dpReach L vp α k u ∧
      ∃ c ∈ vp, ∃ hc : c < L.nV, ∃ u' < L.q, L.edgeOk u u' = true ∧
        ({u', w} : Multiset ℕ) ≤ ↑(L.vList[c]'(L.vList_len.symm ▸ hc))

private lemma dpRun_getElem_iff {Δ : ℕ} (L : FinLCL Δ) {vp : List ℕ} (hvp : ∀ c ∈ vp, c < L.nV)
    (α : ℕ) :
    ∀ k w, w < L.q →
      (((dpRun L vp α k)[w]?).getD false = true ↔ dpReach L vp α k w) := by
  intro k; induction k with
  | zero =>
    intro w hw
    simp [dpRun, dpReach, hw]
  | succ k ih =>
    intro w hw
    have hlen : (dpRun L vp α (k + 1)).length = L.q := dpRun_length L vp α (k + 1)
    rw [List.getElem?_eq_getElem (hlen.symm ▸ hw), Option.getD_some]
    simp only [dpRun, dpStep, List.getElem_map, List.getElem_range, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, dpReach, hw, true_and]
    constructor
    · rintro ⟨u, hu, hSu, c, hc, u', hu', hed, htwo⟩
      have hcn : c < L.nV := hvp c hc
      rw [List.getElem?_eq_getElem (L.vList_len.symm ▸ hcn), Option.getD_some] at htwo
      exact ⟨u, hu, (ih u hu).mp hSu, c, hc, hcn, u', hu', hed, hasTwoColors_iff.mp htwo⟩
    · rintro ⟨u, hu, hru, c, hc, hcn, u', hu', hed, hsub⟩
      refine ⟨u, hu, (ih u hu).mpr hru, c, hc, u', hu', hed, ?_⟩
      rw [List.getElem?_eq_getElem (L.vList_len.symm ▸ hcn), Option.getD_some]
      exact hasTwoColors_iff.mpr hsub

private lemma pathColorableDP_iff {Δ : ℕ} (L : FinLCL Δ) {vp : List ℕ} (hvp : ∀ c ∈ vp, c < L.nV)
    {α β l : ℕ} (hl : 1 ≤ l) :
    pathColorableDP L vp α β l = true ↔
      ∃ u < L.q, dpReach L vp α (l - 1) u ∧ L.edgeOk u β = true := by
  simp only [pathColorableDP, beq_false_of_ne (show l ≠ 0 by omega), Bool.false_eq_true,
    ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨u, hu, hS, hed⟩; exact ⟨u, hu, (dpRun_getElem_iff L hvp α (l - 1) u hu).mp hS, hed⟩
  · rintro ⟨u, hu, hru, hed⟩; exact ⟨u, hu, (dpRun_getElem_iff L hvp α (l - 1) u hu).mpr hru, hed⟩

/-- A `FinLCL` representation of a concrete `LCL Δ Λ` with `P.V.Nonempty`, transferred along
`eΛ : Λ ≃ Fin q`. -/
structure LCLTransfer {Δ : ℕ} {Λ : Type*} [Fintype Λ] (P : LCL Δ Λ) where
  /-- Encoded finite LCL representation of `P`. -/
  L : FinLCL Δ
  /-- Equivalence identifying the finite color set `Λ` with `Fin L.q`. -/
  eΛ : Λ ≃ Fin L.q
  mem_V_iff : ∀ m : Multiset Λ, m ∈ P.V ↔ ∃ c, ∃ hc : c < L.nV,
    m.map (fun x ↦ (eΛ x).val) = ↑(L.vList[c]'(L.vList_len.symm ▸ hc))
  edgeOk_iff : ∀ a b : Λ, L.edgeOk (eΛ a).val (eΛ b).val = true ↔ ({a, b} : Multiset Λ) ∈ P.E

lemma exists_lclTransfer {Δ : ℕ} {Λ : Type*} [Fintype Λ] (P : LCL Δ Λ)
    (hVne : P.V.Nonempty) (hΔ : 2 ≤ Δ) : Nonempty (LCLTransfer P) := by
  classical
  have hΛne : Nonempty Λ := by
    obtain ⟨m, hm⟩ := hVne
    have hcard : 0 < m.card := by rw [P.V_card m hm]; omega
    obtain ⟨x, _⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    exact ⟨x⟩
  let q := Fintype.card Λ
  have hq : 0 < q := Fintype.card_pos_iff.mpr hΛne
  let eΛ : Λ ≃ Fin q := Fintype.equivFin Λ
  have hVfin : P.V.Finite := by
    have hsub : P.V ⊆ Set.range (fun s : Sym Λ Δ ↦ (s : Multiset Λ)) := fun m hm ↦
      ⟨⟨m, P.V_card m hm⟩, rfl⟩
    exact (Set.finite_range _).subset hsub
  let sV : Finset (Multiset Λ) := hVfin.toFinset
  have hne_sV : sV.Nonempty := by
    obtain ⟨m, hm⟩ := hVne; exact ⟨m, hVfin.mem_toFinset.mpr hm⟩
  let nV := sV.card
  have hnV : 0 < nV := Finset.card_pos.mpr hne_sV
  let vRaw : List (Multiset Λ) := sV.toList
  have hvRaw_len : vRaw.length = nV := Finset.length_toList sV
  have hvRaw_nodup : vRaw.Nodup := Finset.nodup_toList sV
  let vList : List (List ℕ) := vRaw.map (fun m ↦ (m.map (fun x ↦ (eΛ x).val)).toList)
  have hvList_len : vList.length = nV := by simp [vList, hvRaw_len]
  have hvList_coe : ∀ c (hc : c < nV),
      (↑(vList[c]'(hvList_len.symm ▸ hc)) : Multiset ℕ) =
        (vRaw[c]'(hvRaw_len.symm ▸ hc)).map (fun x ↦ (eΛ x).val) := fun c hc ↦ by
    simp [vList, Multiset.coe_toList]
  have hval_inj : Function.Injective (fun x : Λ ↦ (eΛ x).val) :=
    Fin.val_injective.comp eΛ.injective
  have hvList_inner : ∀ c (hc : c < nV), (vList[c]'(hvList_len.symm ▸ hc)).length = Δ := by
    intro c hc
    have hm : vRaw[c]'(hvRaw_len.symm ▸ hc) ∈ P.V :=
      hVfin.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem _))
    have hcard := congrArg Multiset.card (hvList_coe c hc)
    simp only [Multiset.coe_card, Multiset.card_map, P.V_card _ hm] at hcard; exact hcard
  have hvList_lt : ∀ c (hc : c < nV), ∀ x ∈ vList[c]'(hvList_len.symm ▸ hc), x < q := by
    intro c hc x hx
    have hmem : x ∈ (vRaw[c]'(hvRaw_len.symm ▸ hc)).map (fun y ↦ (eΛ y).val) := by
      rw [← hvList_coe c hc]; exact Multiset.mem_coe.mpr hx
    rcases Multiset.mem_map.mp hmem with ⟨y, _, rfl⟩; exact (eΛ y).isLt
  have hvList_nodup : ∀ c₁ (h₁ : c₁ < nV) c₂ (h₂ : c₂ < nV),
      (vList[c₁]'(hvList_len.symm ▸ h₁)).Perm (vList[c₂]'(hvList_len.symm ▸ h₂)) → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ hperm
    have hcoe : (↑(vList[c₁]'(hvList_len.symm ▸ h₁)) : Multiset ℕ) =
        ↑(vList[c₂]'(hvList_len.symm ▸ h₂)) := Multiset.coe_eq_coe.mpr hperm
    rw [hvList_coe c₁ h₁, hvList_coe c₂ h₂] at hcoe
    have heq_m : vRaw[c₁]'(hvRaw_len.symm ▸ h₁) = vRaw[c₂]'(hvRaw_len.symm ▸ h₂) :=
      Multiset.map_injective hval_inj hcoe
    exact (List.Nodup.getElem_inj_iff hvRaw_nodup).mp heq_m
  let ePairs : List (ℕ × ℕ) :=
    ((Finset.univ : Finset (Fin q × Fin q)).filter fun p ↦
      ({eΛ.symm p.1, eΛ.symm p.2} : Multiset Λ) ∈ P.E).toList.map fun p ↦ (p.1.val, p.2.val)
  let edgeOk : ℕ → ℕ → Bool := fun a b ↦ ePairs.any fun p ↦ (p.1 == a) && (p.2 == b)
  have hedgeOk_iff : ∀ a b : ℕ, edgeOk a b = true ↔
      ∃ (ha : a < q) (hb : b < q), ({eΛ.symm ⟨a, ha⟩, eΛ.symm ⟨b, hb⟩} : Multiset Λ) ∈ P.E := by
    intro a b
    simp only [edgeOk, ePairs, List.any_eq_true, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, hE, rfl⟩, rfl, rfl⟩; exact ⟨ha', hb', hE⟩
    · rintro ⟨ha, hb, hE⟩; exact ⟨(a, b), ⟨(⟨a, ha⟩, ⟨b, hb⟩), hE, rfl⟩, rfl, rfl⟩
  have hedgeOk_symm : ∀ a b, edgeOk a b = edgeOk b a := fun a b ↦ by
    apply Bool.eq_iff_iff.mpr; simp only [hedgeOk_iff]
    constructor
    · rintro ⟨h1, h2, hE⟩; exact ⟨h2, h1, (Multiset.pair_comm ..) ▸ hE⟩
    · rintro ⟨h1, h2, hE⟩; exact ⟨h2, h1, (Multiset.pair_comm ..) ▸ hE⟩
  have hedgeOk_prim : Primrec₂ edgeOk :=
    hc_primrec_list_any (Primrec.const ePairs)
      (Primrec.and.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
        (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂
  let L : FinLCL Δ :=
    ⟨q, hq, nV, hnV, vList, hvList_len, hvList_inner, hvList_lt, hvList_nodup, edgeOk,
      hedgeOk_symm, hedgeOk_prim⟩
  refine ⟨⟨L, eΛ, ?_, ?_⟩⟩
  · intro m; constructor
    · intro hm
      have hmem : m ∈ vRaw := Finset.mem_toList.mpr (hVfin.mem_toFinset.mpr hm)
      obtain ⟨c, hc_lt, hc_eq⟩ := List.getElem_of_mem hmem
      have hc : c < nV := hvRaw_len ▸ hc_lt
      exact ⟨c, hc, by rw [hvList_coe c hc, hc_eq]⟩
    · rintro ⟨c, hc, hmap⟩
      rw [hvList_coe c hc] at hmap
      have heq : m = vRaw[c]'(hvRaw_len.symm ▸ hc) := Multiset.map_injective hval_inj hmap
      rw [heq]; exact hVfin.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem _))
  · intro a b; rw [hedgeOk_iff]
    constructor
    · rintro ⟨ha, hb, hE⟩; simpa using hE
    · intro hE; exact ⟨(eΛ a).isLt, (eΛ b).isLt, by simpa using hE⟩

/-- Given a list `l` of length `Δ` with `{u, w} ≤ ↑l`, produce `f : Fin Δ → ℕ` with `f 0 = u`,
`f 1 = w`, and multiset image equal to `↑l`. -/
private lemma exists_port_fn_of_pair_le {Δ : ℕ} (hΔ : 2 ≤ Δ) {l : List ℕ} (hlen : l.length = Δ)
    {u w : ℕ} (hle : ({u, w} : Multiset ℕ) ≤ ↑l) :
    ∃ f : Fin Δ → ℕ, f ⟨0, by omega⟩ = u ∧ f ⟨1, by omega⟩ = w ∧
      (Finset.univ : Finset (Fin Δ)).val.map f = ↑l := by
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
  let rl : List ℕ := u :: w :: r.toList
  have hrl_coe : (↑rl : Multiset ℕ) = ↑l := by
    change u ::ₘ w ::ₘ (↑r.toList : Multiset ℕ) = ↑l
    rw [Multiset.coe_toList, hr]
    change u ::ₘ w ::ₘ r = (u ::ₘ w ::ₘ 0) + r
    rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
  have hrl_len : rl.length = Δ := by
    have := congrArg Multiset.card hrl_coe; simpa [hlen] using this
  refine ⟨fun k ↦ rl[k.val]'(hrl_len.symm ▸ k.isLt), rfl, rfl, ?_⟩
  rw [← hrl_coe, Fin.univ_def]; dsimp only
  rw [Multiset.map_coe]; congr 1
  apply List.ext_getElem (by simp [hrl_len])
  intro i hi₁ hi₂; simp

/-- Soundness of the DP for `regPath`: if `pathColorableDP L vp α β l = true` (`l ≥ 1`), then
every endpoint precoloring `c₀` on `regPath hΔ l` whose endpoint colors match `V'` and whose
inward half-edges carry `α` and `β` extends to a `V'`-valid `P`-coloring. -/
private lemma exists_regPath_coloring_of_dp {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Fintype Λ]
    {P : LCL Δ Λ} (T : LCLTransfer P) {vp : List ℕ} (hvp : ∀ c ∈ vp, c < T.L.nV)
    {l : ℕ} (hl : 1 ≤ l) (c₀ : (regPath hΔ l).HalfEdge → Λ)
    (h0_mem : ∃ c ∈ vp, ∃ hc : c < T.L.nV,
      (LCL.vertexColors (regPath hΔ l) c₀ 0).map (fun x ↦ (T.eΛ x).val) =
        ↑(T.L.vList[c]'(T.L.vList_len.symm ▸ hc)))
    (hl_mem : ∃ c ∈ vp, ∃ hc : c < T.L.nV,
      (LCL.vertexColors (regPath hΔ l) c₀ (Fin.last l)).map (fun x ↦ (T.eΛ x).val) =
        ↑(T.L.vList[c]'(T.L.vList_len.symm ▸ hc)))
    (hdp : pathColorableDP T.L vp
      (T.eΛ (c₀ ⟨(0, Sum.inl ⟨0, by omega⟩),
        (regPath_inc_inl hΔ l 0 ⟨0, by omega⟩).mpr (Or.inl (Fin.ext rfl))⟩)).val
      (T.eΛ (c₀ ⟨(Fin.last l, Sum.inl ⟨l - 1, by omega⟩),
        (regPath_inc_inl hΔ l (Fin.last l) ⟨l - 1, by omega⟩).mpr
          (Or.inr (Fin.ext (by simp; omega)))⟩)).val l = true) :
    ∃ c : (regPath hΔ l).HalfEdge → Λ,
      (∀ h : (regPath hΔ l).HalfEdge, h.1.1 = 0 ∨ h.1.1 = Fin.last l → c h = c₀ h) ∧
      P.IsColoring (regPath hΔ l) c ∧
      ∀ z : Fin (l + 1), ∃ ci ∈ vp, ∃ hci : ci < T.L.nV,
        (LCL.vertexColors (regPath hΔ l) c z).map (fun x ↦ (T.eΛ x).val) =
          ↑(T.L.vList[ci]'(T.L.vList_len.symm ▸ hci)) := by
  classical
  set α := (T.eΛ (c₀ ⟨(0, Sum.inl ⟨0, by omega⟩),
    (regPath_inc_inl hΔ l 0 ⟨0, by omega⟩).mpr (Or.inl (Fin.ext rfl))⟩)).val
  set β := (T.eΛ (c₀ ⟨(Fin.last l, Sum.inl ⟨l - 1, by omega⟩),
    (regPath_inc_inl hΔ l (Fin.last l) ⟨l - 1, by omega⟩).mpr
      (Or.inr (Fin.ext (by simp; omega)))⟩)).val
  obtain ⟨uLast, huLast_lt, hreach, hedgeLast⟩ := (pathColorableDP_iff T.L hvp hl).mp hdp
  have hchain : ∀ k w, dpReach T.L vp α k w →
      ∃ (pf : Fin k → Fin Δ → ℕ) (ci : Fin k → ℕ),
        (∀ i : Fin k, ci i ∈ vp ∧ ∃ hci : ci i < T.L.nV,
          (Finset.univ : Finset (Fin Δ)).val.map (pf i) =
            ↑(T.L.vList[ci i]'(T.L.vList_len.symm ▸ hci))) ∧
        (∀ i : Fin k, ∀ p : Fin Δ, pf i p < T.L.q) ∧
        (∀ h0 : 0 < k, T.L.edgeOk α (pf ⟨0, h0⟩ ⟨0, by omega⟩) = true) ∧
        (∀ i (hi : i + 1 < k),
          T.L.edgeOk (pf ⟨i, by omega⟩ ⟨1, by omega⟩) (pf ⟨i + 1, hi⟩ ⟨0, by omega⟩) = true) ∧
        (if hk : 0 < k then pf ⟨k - 1, by omega⟩ ⟨1, by omega⟩ = w else w = α) := by
    intro k; induction k with
    | zero =>
      intro w ⟨_, hw⟩
      exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun h0 ↦ (Nat.not_lt_zero _ h0).elim, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, by simp [hw]⟩
    | succ k ih =>
      intro w ⟨hw_lt, u, hu_lt, hru, c, hc_vp, hc_lt, u', hu'_lt, hedu, hsub⟩
      obtain ⟨pf, ci, hci, hpf_lt, hfirst, hstep, hlast⟩ := ih u hru
      obtain ⟨fnew, hf0, hf1, hfmap⟩ :=
        exists_port_fn_of_pair_le hΔ (T.L.vList_inner c hc_lt) hsub
      refine ⟨Fin.snoc pf fnew, Fin.snoc ci c, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]; exact ⟨hc_vp, hc_lt, hfmap⟩
        · simp only [Fin.snoc_castSucc]; exact hci j
      · intro i p; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]
          have hmem : fnew p ∈ (↑(T.L.vList[c]'(T.L.vList_len.symm ▸ hc_lt)) : Multiset ℕ) := by
            rw [← hfmap]; exact Multiset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩
          exact T.L.vList_lt c hc_lt _ (Multiset.mem_coe.mp hmem)
        · simp only [Fin.snoc_castSucc]; exact hpf_lt j p
      · intro _
        cases k with
        | zero =>
          simp only [Nat.lt_irrefl, ↓reduceDIte] at hlast
          have : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 := rfl
          rw [this, Fin.snoc_last, hf0, ← hlast]; exact hedu
        | succ k' =>
          have h0 : (⟨0, Nat.zero_lt_succ (k' + 1)⟩ : Fin (k' + 2)) =
              (⟨0, Nat.zero_lt_succ k'⟩ : Fin (k' + 1)).castSucc := rfl
          rw [h0, Fin.snoc_castSucc]; exact hfirst (Nat.zero_lt_succ k')
      · intro i hi
        by_cases hik : i + 1 < k
        · have hi1 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨i, by omega⟩ : Fin k).castSucc := rfl
          have hi2 : (⟨i + 1, hi⟩ : Fin (k + 1)) = (⟨i + 1, hik⟩ : Fin k).castSucc := rfl
          rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hstep i hik
        · have hik_eq : i + 1 = k := by omega
          have hi1 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc :=
            Fin.ext (by dsimp; omega)
          have hi2 : (⟨i + 1, hi⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hik_eq
          rw [hi1, hi2, Fin.snoc_castSucc, Fin.snoc_last, hf0]
          have hkpos : 0 < k := by omega
          simp only [hkpos, ↓reduceDIte] at hlast; rw [hlast]; exact hedu
      · simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
        have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [this, Fin.snoc_last, hf1]
  obtain ⟨pf, ci, hci, hpf_lt, hfirst, hstep, hlast⟩ := hchain (l - 1) uLast hreach
  let portOf (h : (regPath hΔ l).HalfEdge) : Fin Δ :=
    Classical.choose ((regPath_inc hΔ l h.1.1 h.1.2).mp h.2)
  have hport_eq : ∀ (i : Fin (l + 1)) (k : Fin Δ),
      portOf ⟨(i, regPathPortEdge i k), regPath_inc_port hΔ l i k⟩ = k := fun i k ↦
    regPathPortEdge_injective i
      (Classical.choose_spec ((regPath_inc hΔ l i (regPathPortEdge i k)).mp
        (regPath_inc_port hΔ l i k)))
  let c : (regPath hΔ l).HalfEdge → Λ := fun h ↦
    if h1 : 0 < h.1.1.val ∧ h.1.1.val < l then
      T.eΛ.symm ⟨pf ⟨h.1.1.val - 1, by omega⟩ (portOf h),
        hpf_lt ⟨h.1.1.val - 1, by omega⟩ (portOf h)⟩
    else c₀ h
  have hc_end : ∀ h : (regPath hΔ l).HalfEdge, h.1.1 = 0 ∨ h.1.1 = Fin.last l → c h = c₀ h := by
    intro h hh
    have hnot : ¬ (0 < h.1.1.val ∧ h.1.1.val < l) := by
      rcases hh with h0 | hl'
      · simp [h0]
      · simp [hl']
    dsimp only [c]; rw [dite_eq_right hnot]
  have hc_int_port : ∀ (i : Fin (l + 1)) (hi1 : 0 < i.val) (hi2 : i.val < l) (k : Fin Δ),
      c ⟨(i, regPathPortEdge i k), regPath_inc_port hΔ l i k⟩ =
        T.eΛ.symm ⟨pf ⟨i.val - 1, by omega⟩ k, hpf_lt ⟨i.val - 1, by omega⟩ k⟩ := by
    intro i hi1 hi2 k
    simp only [c, hi1, hi2, and_self, ↓reduceDIte, hport_eq]
  have hvc_mem : ∀ z : Fin (l + 1), ∃ cz ∈ vp, ∃ hcz : cz < T.L.nV,
      (LCL.vertexColors (regPath hΔ l) c z).map (fun x ↦ (T.eΛ x).val) =
        ↑(T.L.vList[cz]'(T.L.vList_len.symm ▸ hcz)) := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      have hcongr : LCL.vertexColors (regPath hΔ l) c 0 = LCL.vertexColors (regPath hΔ l) c₀ 0 :=
        LCL.vertexColors_congr _ (fun e he ↦ hc_end ⟨(0, e), he⟩ (Or.inl rfl))
      rw [hcongr]; exact h0_mem
    · by_cases hzl : z = Fin.last l
      · subst hzl
        have hcongr : LCL.vertexColors (regPath hΔ l) c (Fin.last l) =
            LCL.vertexColors (regPath hΔ l) c₀ (Fin.last l) :=
          LCL.vertexColors_congr _ (fun e he ↦ hc_end ⟨(Fin.last l, e), he⟩ (Or.inr rfl))
        rw [hcongr]; exact hl_mem
      · have hz1 : 0 < z.val := Nat.pos_of_ne_zero (fun h ↦ hz0 (Fin.ext h))
        have hz2 : z.val < l := by
          have := z.isLt
          exact lt_of_le_of_ne (by omega) (fun h ↦ hzl (Fin.ext h))
        obtain ⟨hcz_vp, hcz_lt, hcz_map⟩ := hci ⟨z.val - 1, by omega⟩
        refine ⟨ci ⟨z.val - 1, by omega⟩, hcz_vp, hcz_lt, ?_⟩
        rw [vertexColors_regPath, Multiset.map_map, ← hcz_map]
        refine Multiset.map_congr rfl fun k _ ↦ ?_
        simp [hc_int_port z hz1 hz2 k]
  refine ⟨c, hc_end, (P.isColoring_iff _ c).mpr ⟨?_, ?_⟩, hvc_mem⟩
  · intro z; obtain ⟨cz, _, hcz_lt, hcz_eq⟩ := hvc_mem z
    exact (T.mem_V_iff _).mpr ⟨cz, hcz_lt, hcz_eq⟩
  · intro e x y hx hy hxy
    cases e with
    | inr p =>
      have h1 := (regPath_inc_inr hΔ l x p).mp hx
      have h2 := (regPath_inc_inr hΔ l y p).mp hy
      exact (hxy (h1.trans h2.symm)).elim
    | inl j =>
      have hx' := (regPath_inc_inl hΔ l x j).mp hx
      have hy' := (regPath_inc_inl hΔ l y j).mp hy
      suffices hord : ({c ⟨(j.castSucc, Sum.inl j),
          (regPath_inc_inl hΔ l j.castSucc j).mpr (Or.inl rfl)⟩,
          c ⟨(j.succ, Sum.inl j),
            (regPath_inc_inl hΔ l j.succ j).mpr (Or.inr rfl)⟩} : Multiset Λ) ∈ P.E by
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact (hxy rfl).elim
        · exact hord
        · rw [Multiset.pair_comm]; exact hord
        · exact (hxy rfl).elim
      rw [← T.edgeOk_iff]
      have hleft_val : (T.eΛ (c ⟨(j.castSucc, Sum.inl j),
          (regPath_inc_inl hΔ l j.castSucc j).mpr (Or.inl rfl)⟩)).val =
          if hj0 : j.val = 0 then α else pf ⟨j.val - 1, by omega⟩ ⟨1, by omega⟩ := by
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceDIte]
          have hc0 : j.castSucc = 0 := Fin.ext (by simp [hj0])
          rw [hc_end _ (Or.inl hc0)]
          have hhe : (⟨(j.castSucc, Sum.inl j),
              (regPath_inc_inl hΔ l j.castSucc j).mpr (Or.inl rfl)⟩ : (regPath hΔ l).HalfEdge) =
              ⟨(0, Sum.inl ⟨0, by omega⟩),
                (regPath_inc_inl hΔ l 0 ⟨0, by omega⟩).mpr (Or.inl (Fin.ext rfl))⟩ :=
            Subtype.ext (Prod.ext hc0 (congrArg Sum.inl (Fin.ext hj0)))
          rw [hhe]
        · simp only [hj0, ↓reduceDIte]
          have hport : regPathPortEdge (Δ := Δ) j.castSucc ⟨1, by omega⟩ = Sum.inl j := by
            rw [regPathPortEdge_def]; simp [j.isLt]
          have hhe : (⟨(j.castSucc, Sum.inl j),
              (regPath_inc_inl hΔ l j.castSucc j).mpr (Or.inl rfl)⟩ : (regPath hΔ l).HalfEdge) =
              ⟨(j.castSucc, regPathPortEdge j.castSucc ⟨1, by omega⟩),
                regPath_inc_port hΔ l j.castSucc ⟨1, by omega⟩⟩ := by
            apply Subtype.ext; exact Prod.ext rfl hport.symm
          rw [hhe, hc_int_port j.castSucc (by simp; omega) (by simp [j.isLt]) ⟨1, by omega⟩]; simp
      have hright_val : (T.eΛ (c ⟨(j.succ, Sum.inl j),
          (regPath_inc_inl hΔ l j.succ j).mpr (Or.inr rfl)⟩)).val =
          if hjl : j.val + 1 = l then β else pf ⟨j.val, by omega⟩ ⟨0, by omega⟩ := by
        by_cases hjl : j.val + 1 = l
        · simp only [hjl, ↓reduceDIte]
          have hcl : j.succ = Fin.last l := Fin.ext (by simp [hjl])
          rw [hc_end _ (Or.inr hcl)]
          have hhe : (⟨(j.succ, Sum.inl j),
              (regPath_inc_inl hΔ l j.succ j).mpr (Or.inr rfl)⟩ : (regPath hΔ l).HalfEdge) =
              ⟨(Fin.last l, Sum.inl ⟨l - 1, by omega⟩),
                (regPath_inc_inl hΔ l (Fin.last l) ⟨l - 1, by omega⟩).mpr
                  (Or.inr (Fin.ext (by simp; omega)))⟩ :=
            Subtype.ext (Prod.ext hcl (congrArg Sum.inl (Fin.ext (by dsimp; omega))))
          rw [hhe]
        · simp only [hjl, ↓reduceDIte]
          have hport : regPathPortEdge (Δ := Δ) j.succ ⟨0, by omega⟩ = Sum.inl j := by
            rw [regPathPortEdge_def]; simp
          have hhe : (⟨(j.succ, Sum.inl j),
              (regPath_inc_inl hΔ l j.succ j).mpr (Or.inr rfl)⟩ : (regPath hΔ l).HalfEdge) =
              ⟨(j.succ, regPathPortEdge j.succ ⟨0, by omega⟩),
                regPath_inc_port hΔ l j.succ ⟨0, by omega⟩⟩ := by
            apply Subtype.ext; exact Prod.ext rfl hport.symm
          rw [hhe, hc_int_port j.succ (by simp) (by simp; omega) ⟨0, by omega⟩]
          simp only [Fin.val_succ, Nat.add_sub_cancel, Equiv.apply_symm_apply]
      rw [hleft_val, hright_val]
      by_cases hj0 : j.val = 0 <;> by_cases hjl : j.val + 1 = l
      · rw [dite_eq_left hj0, dite_eq_left hjl]
        have hl1 : l - 1 = 0 := by omega
        simp only [hl1, Nat.lt_irrefl, ↓reduceDIte] at hlast
        rw [← hlast]; exact hedgeLast
      · rw [dite_eq_left hj0, dite_eq_right hjl]
        have hpos : 0 < l - 1 := by omega
        have hidx : (⟨j.val, by omega⟩ : Fin (l - 1)) = ⟨0, hpos⟩ := Fin.ext hj0
        rw [hidx]; exact hfirst hpos
      · rw [dite_eq_right hj0, dite_eq_left hjl]
        have hpos : 0 < l - 1 := by omega
        simp only [hpos, ↓reduceDIte] at hlast
        have hidx : (⟨j.val - 1, by omega⟩ : Fin (l - 1)) = ⟨l - 1 - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hlast]; exact hedgeLast
      · rw [dite_eq_right hj0, dite_eq_right hjl]
        have hstep_j := hstep (j.val - 1) (by omega)
        have hidx2 : (⟨j.val - 1 + 1, by omega⟩ : Fin (l - 1)) = ⟨j.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx2] at hstep_j

/-- Completeness of the DP along any valid path `(vs, es)` in a `FinGraph`: if `φ` assigns colors
`< L.q` to all half-edges meeting `vs` with every vertex multiset in `vp` and every edge along `es`
satisfying `edgeOk`, then `pathColorableDP L vp α β es.length = true`. -/
lemma pathColorableDP_of_graph_path {Δ : ℕ} (L : FinLCL Δ) {g : FinGraph}
    (hg : FinGraphValid Δ g) {vp : List ℕ} (hvp : ∀ c ∈ vp, c < L.nV)
    {vs es : List ℕ} (hlen : vs.length = es.length + 1) (hpos : 1 ≤ es.length)
    (hvs_lt : ∀ v ∈ vs, v < g.nextV) (hes_lt : ∀ e ∈ es, e < g.nextE)
    (hadj : ∀ j (hj : j < es.length) (hv1 : j < vs.length) (hv2 : j + 1 < vs.length)
      (he : es[j] < g.nextE),
      g.eEnds[es[j]]'he = (vs[j]'hv1, some (vs[j + 1]'hv2)) ∨
      g.eEnds[es[j]]'he = (vs[j + 1]'hv2, some (vs[j]'hv1)))
    (hnodup : vs.Nodup) (φ : ℕ → ℕ → ℕ)
    (hφ_lt : ∀ v ∈ vs, ∀ hv : v < g.nextV, ∀ e ∈ g.vEdges[v]'hv, φ v e < L.q)
    (hφ_V : ∀ v ∈ vs, ∀ hv : v < g.nextV, ∃ c ∈ vp, ∃ hc : c < L.nV,
      ((g.vEdges[v]'hv).map (φ v)).Perm (L.vList[c]'(L.vList_len.symm ▸ hc)))
    (hφ_E : ∀ j (hj : j < es.length) (hv1 : j < vs.length) (hv2 : j + 1 < vs.length),
      L.edgeOk (φ (vs[j]'hv1) (es[j]'hj)) (φ (vs[j + 1]'hv2) (es[j]'hj)) = true) :
    pathColorableDP L vp (φ (vs[0]'(by omega)) (es[0]'(by omega)))
      (φ (vs[es.length]'(by omega)) (es[es.length - 1]'(by omega))) es.length = true := by
  have he_inc : ∀ j (hj : j < es.length) (hv1 : j < vs.length) (hv2 : j + 1 < vs.length),
      es[j]'hj ∈ g.vEdges[vs[j]'hv1]'(hvs_lt _ (List.getElem_mem hv1)) ∧
      es[j]'hj ∈ g.vEdges[vs[j + 1]'hv2]'(hvs_lt _ (List.getElem_mem hv2)) := by
    intro j hj hv1 hv2
    have he := hes_lt _ (List.getElem_mem hj)
    rcases hadj j hj hv1 hv2 he with h | h
    · exact ⟨(hg.inc_iff _ _ _ he).mpr (by rw [h]; exact Or.inl rfl),
        (hg.inc_iff _ _ _ he).mpr (by rw [h]; exact Or.inr rfl)⟩
    · exact ⟨(hg.inc_iff _ _ _ he).mpr (by rw [h]; exact Or.inr rfl),
        (hg.inc_iff _ _ _ he).mpr (by rw [h]; exact Or.inl rfl)⟩
  have hreach : ∀ k (hk : k < es.length),
      dpReach L vp (φ (vs[0]'(by omega)) (es[0]'(by omega))) k
        (φ (vs[k]'(by omega)) (es[k]'hk)) := by
    intro k; induction k with
    | zero =>
      intro hk
      exact ⟨hφ_lt _ (List.getElem_mem _) _ _ (he_inc 0 hk (by omega) (by omega)).1, rfl⟩
    | succ k ih =>
      intro hk
      have hk' : k < es.length := by omega
      have hvk1_lt : vs[k + 1]'(by omega) < g.nextV := hvs_lt _ (List.getElem_mem _)
      have hinc_prev : es[k]'hk' ∈ g.vEdges[vs[k + 1]'(by omega)]'hvk1_lt :=
        (he_inc k hk' (by omega) (by omega)).2
      have hinc_next : es[k + 1]'hk ∈ g.vEdges[vs[k + 1]'(by omega)]'hvk1_lt :=
        (he_inc (k + 1) hk (by omega) (by omega)).1
      have hne_e : es[k]'hk' ≠ es[k + 1]'hk := by
        intro heq
        have hlt1 := hes_lt _ (List.getElem_mem hk')
        have hv0_ne : vs[k]'(by omega) ≠ vs[k + 2]'(by omega) := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
        have hne01 : vs[k]'(by omega) ≠ vs[k + 1]'(by omega) := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
        have hne12 : vs[k + 1]'(by omega) ≠ vs[k + 2]'(by omega) := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
        have h1 := hadj k hk' (by omega) (by omega) hlt1
        have h2 := hadj (k + 1) hk (by omega) (by omega) (heq ▸ hlt1)
        simp only [← heq] at h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1] at h2; exact hne01 (Prod.mk.inj h2).1
        · rw [h1] at h2; exact hv0_ne (Prod.mk.inj h2).1
        · rw [h1] at h2; exact hv0_ne (Option.some.inj (Prod.mk.inj h2).2)
        · rw [h1] at h2; exact hne12 (Prod.mk.inj h2).1
      obtain ⟨c, hc_vp, hc_lt, hc_perm⟩ := hφ_V _ (List.getElem_mem _) hvk1_lt
      have hsub_e : ({es[k]'hk', es[k + 1]'hk} : Multiset ℕ) ≤
          ↑(g.vEdges[vs[k + 1]'(by omega)]'hvk1_lt) := by
        rw [Multiset.le_iff_count]
        intro e
        have hcnt : Multiset.count e ({es[k]'hk', es[k + 1]'hk} : Multiset ℕ) =
            (if e = es[k]'hk' then 1 else 0) + (if e = es[k + 1]'hk then 1 else 0) := by
          change Multiset.count e (es[k]'hk' ::ₘ {es[k + 1]'hk}) = _
          rw [Multiset.count_cons, Multiset.count_singleton]; omega
        rw [hcnt, Multiset.coe_count]
        by_cases h1 : e = es[k]'hk'
        · subst h1
          have hne' : ¬ es[k]'hk' = es[k + 1]'hk := hne_e
          simp only [↓reduceIte, hne', add_zero]
          exact List.count_pos_iff.mpr hinc_prev
        · by_cases h2 : e = es[k + 1]'hk
          · subst h2
            simp only [h1, ↓reduceIte, zero_add]
            exact List.count_pos_iff.mpr hinc_next
          · simp [h1, h2]
      have hsub_col : ({φ (vs[k + 1]'(by omega)) (es[k]'hk'),
          φ (vs[k + 1]'(by omega)) (es[k + 1]'hk)} : Multiset ℕ) ≤
          ↑(L.vList[c]'(L.vList_len.symm ▸ hc_lt)) := by
        rw [← Multiset.coe_eq_coe.mpr hc_perm, ← Multiset.map_coe]
        simpa using Multiset.map_le_map (f := φ (vs[k + 1]'(by omega))) hsub_e
      exact ⟨hφ_lt _ (List.getElem_mem _) _ _ hinc_next,
        φ (vs[k]'(by omega)) (es[k]'hk'),
        hφ_lt _ (List.getElem_mem _) _ _ (he_inc k hk' (by omega) (by omega)).1, ih hk',
        c, hc_vp, hc_lt, φ (vs[k + 1]'(by omega)) (es[k]'hk'),
        hφ_lt _ (List.getElem_mem _) _ _ hinc_prev, hφ_E k hk' (by omega) (by omega), hsub_col⟩
  rw [pathColorableDP_iff L hvp hpos]
  refine ⟨φ (vs[es.length - 1]'(by omega)) (es[es.length - 1]'(by omega)),
    hφ_lt _ (List.getElem_mem _) _ _ (he_inc (es.length - 1) (by omega) (by omega) (by omega)).1,
    hreach (es.length - 1) (by omega), ?_⟩
  simpa [Nat.sub_add_cancel hpos] using hφ_E (es.length - 1) (by omega) (by omega) (by omega)

/-- Bitmask encoding a subset `vp ⊆ {0, ..., nV - 1}` as a natural number `< 2 ^ nV`. -/
def vpMask (nV : ℕ) (vp : List ℕ) : ℕ :=
  (List.range nV).foldl (fun acc i ↦ 2 * acc + if vp.any (· == i) then 1 else 0) 0

lemma primrec_vpMask (nV : ℕ) : Primrec (vpMask nV) := by
  have hstep : Primrec₂ (fun (vp : List ℕ) (p : ℕ × ℕ) ↦
      2 * p.1 + if vp.any (· == p.2) then 1 else 0) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      (hc_primrec_ite_bool
        (hc_primrec_list_any Primrec.fst
          (Primrec.beq.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂)
        (Primrec.const 1) (Primrec.const 0))
  exact Primrec.list_foldl (Primrec.const (List.range nV)) (Primrec.const 0) hstep

lemma vpMask_lt (nV : ℕ) (vp : List ℕ) : vpMask nV vp < 2 ^ nV := by
  suffices ∀ k, (List.range k).foldl
      (fun acc i ↦ 2 * acc + if vp.any (· == i) then 1 else 0) 0 < 2 ^ k from this nV
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ']
    split_ifs <;> omega

private lemma vpMask_inj {nV : ℕ} {vp₁ vp₂ : List ℕ}
    (h : vpMask nV vp₁ = vpMask nV vp₂) : ∀ i < nV, i ∈ vp₁ ↔ i ∈ vp₂ := by
  suffices ∀ k,
      (List.range k).foldl (fun acc i ↦ 2 * acc + if vp₁.any (· == i) then 1 else 0) 0 =
      (List.range k).foldl (fun acc i ↦ 2 * acc + if vp₂.any (· == i) then 1 else 0) 0 →
      ∀ i < k, i ∈ vp₁ ↔ i ∈ vp₂ from this nV h
  intro k; induction k with
  | zero => intro _ _ hi; omega
  | succ k ih =>
    intro heq i hi
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
    set a₁ := (List.range k).foldl (fun acc j ↦ 2 * acc + if vp₁.any (· == j) then 1 else 0) 0
    set a₂ := (List.range k).foldl (fun acc j ↦ 2 * acc + if vp₂.any (· == j) then 1 else 0) 0
    set b₁ := if vp₁.any (· == k) then 1 else 0
    set b₂ := if vp₂.any (· == k) then 1 else 0
    have hb : b₁ = b₂ ∧ a₁ = a₂ := by
      have hb1 : b₁ ≤ 1 := by dsimp [b₁]; split_ifs <;> omega
      have hb2 : b₂ ≤ 1 := by dsimp [b₂]; split_ifs <;> omega
      omega
    by_cases hik : i < k
    · exact ih hb.2 i hik
    · obtain rfl : i = k := by omega
      have hiff : vp₁.any (· == i) = true ↔ vp₂.any (· == i) = true := by
        dsimp [b₁, b₂] at hb
        by_cases h1 : vp₁.any (· == i) = true <;> by_cases h2 : vp₂.any (· == i) = true <;>
          simp [h1, h2] at hb ⊢
      simpa [List.any_eq_true] using hiff

/-- Finite lookup table mapping each nonempty subset mask `vpMask L.nV vp` to a quadruple
`(a, α, b, β)` with `a, b ∈ vp`, `α ∈ vList[a]`, `β ∈ vList[b]`, and infinitely many bad lengths
`l ≥ 1` where `pathColorableDP L vp α β l = false`. -/
structure BadWitnessTable {Δ : ℕ} (L : FinLCL Δ) where
  /-- Lookup table indexed by `vpMask L.nV vp` giving bad endpoint-color witnesses. -/
  table : List (ℕ × ℕ × ℕ × ℕ)
  table_len : table.length = 2 ^ L.nV
  spec : ∀ vp : List ℕ, vp ≠ [] → (∀ c ∈ vp, c < L.nV) →
    let q := table[vpMask L.nV vp]'(table_len.symm ▸ vpMask_lt L.nV vp)
    q.1 ∈ vp ∧ q.2.2.1 ∈ vp ∧
    (∃ ha : q.1 < L.nV, q.2.1 ∈ L.vList[q.1]'(L.vList_len.symm ▸ ha)) ∧
    (∃ hb : q.2.2.1 < L.nV, q.2.2.2 ∈ L.vList[q.2.2.1]'(L.vList_len.symm ▸ hb)) ∧
    ∀ B : ℕ, ∃ l : ℕ, B ≤ l ∧ 1 ≤ l ∧ pathColorableDP L vp q.2.1 q.2.2.2 l = false

lemma exists_badWitnessTable {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Fintype Λ]
    {P : LCL Δ Λ} (T : LCLTransfer P) (hnot : ¬ IsFull hΔ P) :
    Nonempty (BadWitnessTable T.L) := by
  classical
  let vpOfMask (m : ℕ) : List ℕ :=
    (List.range T.L.nV).filter fun i ↦ Nat.testBit m (T.L.nV - 1 - i)
  have hvpOfMask_lt : ∀ m, ∀ c ∈ vpOfMask m, c < T.L.nV := fun _ _ hc ↦
    List.mem_range.mp (List.mem_filter.mp hc).1
  have hvpOfMask_mask : ∀ m < 2 ^ T.L.nV, vpMask T.L.nV (vpOfMask m) = m := by
    intro m hm
    suffices ∀ k (hk : k ≤ T.L.nV),
        (List.range k).foldl
          (fun acc i ↦ 2 * acc + if (vpOfMask m).any (· == i) then 1 else 0) 0 =
          m / 2 ^ (T.L.nV - k) by
      have h := this T.L.nV le_rfl
      simp only [Nat.sub_self, pow_zero, Nat.div_one] at h
      exact h
    intro k; induction k with
    | zero => intro _; simp [Nat.div_eq_of_lt hm]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hmem : (vpOfMask m).any (· == k) = Nat.testBit m (T.L.nV - 1 - k) := by
        apply Bool.eq_iff_iff.mpr
        simp only [vpOfMask, List.any_eq_true, List.mem_filter, List.mem_range, beq_iff_eq]
        exact ⟨fun ⟨j, ⟨_, htb⟩, hjk⟩ ↦ hjk ▸ htb, fun htb ↦ ⟨k, ⟨by omega, htb⟩, rfl⟩⟩
      have hsub : T.L.nV - 1 - k = T.L.nV - (k + 1) := by omega
      rw [hmem, hsub, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ (T.L.nV - k) = 2 ^ (T.L.nV - (k + 1)) * 2 := by
        rw [← pow_succ, show T.L.nV - (k + 1) + 1 = T.L.nV - k by omega]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      set q := m / 2 ^ (T.L.nV - (k + 1))
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · simp only [h1, decide_true, ↓reduceIte]; omega
  have hex_quad : ∀ vp : List ℕ, vp ≠ [] → (∀ c ∈ vp, c < T.L.nV) →
      ∃ q : ℕ × ℕ × ℕ × ℕ, q.1 ∈ vp ∧ q.2.2.1 ∈ vp ∧
        (∃ ha : q.1 < T.L.nV, q.2.1 ∈ T.L.vList[q.1]'(T.L.vList_len.symm ▸ ha)) ∧
        (∃ hb : q.2.2.1 < T.L.nV, q.2.2.2 ∈ T.L.vList[q.2.2.1]'(T.L.vList_len.symm ▸ hb)) ∧
        ∀ B : ℕ, ∃ l : ℕ, B ≤ l ∧ 1 ≤ l ∧ pathColorableDP T.L vp q.2.1 q.2.2.2 l = false := by
    intro vp hne hvp
    let V' : Set (Multiset Λ) := {m | ∃ c ∈ vp, ∃ hc : c < T.L.nV,
      m.map (fun x ↦ (T.eΛ x).val) = ↑(T.L.vList[c]'(T.L.vList_len.symm ▸ hc))}
    have hV'_ne : V'.Nonempty := by
      cases h : vp with
      | nil => exact (hne h).elim
      | cons c _ =>
        have hc : c < T.L.nV := hvp c (h ▸ List.mem_cons_self ..)
        refine ⟨Multiset.map T.eΛ.symm (↑((T.L.vList[c]'(T.L.vList_len.symm ▸ hc)).attach.map
          fun ⟨x, hx⟩ ↦ (⟨x, T.L.vList_lt c hc x hx⟩ : Fin T.L.q)) : Multiset (Fin T.L.q)),
          c, h ▸ List.mem_cons_self .., hc, ?_⟩
        rw [Multiset.map_map, Multiset.map_coe]; congr 1
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂; simp
    have hV'_sub : V' ⊆ P.V := fun m ⟨c, _, hc, hm⟩ ↦ (T.mem_V_iff m).mpr ⟨c, hc, hm⟩
    let Q := Fin T.L.nV × Fin T.L.q × Fin T.L.nV × Fin T.L.q
    have hstep : ∀ B : ℕ, ∃ (l : ℕ) (q : Q),
        B ≤ l ∧ 1 ≤ l ∧ q.1.val ∈ vp ∧ q.2.2.1.val ∈ vp ∧
        q.2.1.val ∈ T.L.vList[q.1.val]'(T.L.vList_len.symm ▸ q.1.isLt) ∧
        q.2.2.2.val ∈ T.L.vList[q.2.2.1.val]'(T.L.vList_len.symm ▸ q.2.2.1.isLt) ∧
        pathColorableDP T.L vp q.2.1.val q.2.2.2.val l = false := by
      intro B
      have hnf : ¬ IsLFullSet hΔ P (max 1 B) V' := fun hlf ↦
        hnot ((isFull_iff hΔ P).mpr ⟨max 1 B, V', hV'_ne, hlf⟩)
      rw [isLFullSet_iff] at hnf
      push Not at hnf
      obtain ⟨l, hl_ge, c₀, h0, hl', hno⟩ := hnf (le_max_left 1 B) hV'_sub
      have hl1 : 1 ≤ l := le_trans (le_max_left 1 B) hl_ge
      have hlB : B ≤ l := le_trans (le_max_right 1 B) hl_ge
      obtain ⟨a, ha_vp, ha_lt, ha_eq⟩ := h0
      obtain ⟨b, hb_vp, hb_lt, hb_eq⟩ := hl'
      let αF : Fin T.L.q := T.eΛ (c₀ ⟨(0, Sum.inl ⟨0, by omega⟩),
        (regPath_inc_inl hΔ l 0 ⟨0, by omega⟩).mpr (Or.inl (Fin.ext rfl))⟩)
      let βF : Fin T.L.q := T.eΛ (c₀ ⟨(Fin.last l, Sum.inl ⟨l - 1, by omega⟩),
        (regPath_inc_inl hΔ l (Fin.last l) ⟨l - 1, by omega⟩).mpr
          (Or.inr (Fin.ext (by simp; omega)))⟩)
      have hα_mem : αF.val ∈ T.L.vList[a]'(T.L.vList_len.symm ▸ ha_lt) := by
        rw [← Multiset.mem_coe, ← ha_eq, Multiset.mem_map]
        exact ⟨_, (LCL.mem_vertexColors ..).mpr ⟨_, _, rfl⟩, rfl⟩
      have hβ_mem : βF.val ∈ T.L.vList[b]'(T.L.vList_len.symm ▸ hb_lt) := by
        rw [← Multiset.mem_coe, ← hb_eq, Multiset.mem_map]
        exact ⟨_, (LCL.mem_vertexColors ..).mpr ⟨_, _, rfl⟩, rfl⟩
      have hdp_f : pathColorableDP T.L vp αF.val βF.val l = false := by
        cases hdp : pathColorableDP T.L vp αF.val βF.val l
        · rfl
        · obtain ⟨c, hc_ext, hc_col, hc_V'⟩ := exists_regPath_coloring_of_dp hΔ T hvp hl1 c₀
            ⟨a, ha_vp, ha_lt, ha_eq⟩ ⟨b, hb_vp, hb_lt, hb_eq⟩ hdp
          obtain ⟨z, hz⟩ := hno c hc_ext hc_col
          exact (hz (hc_V' z)).elim
      exact ⟨l, (⟨a, ha_lt⟩, αF, ⟨b, hb_lt⟩, βF), hlB, hl1, ha_vp, hb_vp, hα_mem, hβ_mem, hdp_f⟩
    let f : ℕ → Q := fun B ↦ (hstep B).choose_spec.choose
    obtain ⟨q₀, hinf⟩ := Finite.exists_infinite_fiber f
    have hinf_set : (f ⁻¹' {q₀}).Infinite := Set.infinite_coe_iff.mp hinf
    obtain ⟨B₀, hB₀⟩ := hinf_set.nonempty
    have hq₀_eq : f B₀ = q₀ := hB₀
    have hspec₀ := (hstep B₀).choose_spec.choose_spec
    refine ⟨(q₀.1.val, q₀.2.1.val, q₀.2.2.1.val, q₀.2.2.2.val),
      hq₀_eq ▸ hspec₀.2.2.1, hq₀_eq ▸ hspec₀.2.2.2.1,
      ⟨q₀.1.isLt, hq₀_eq ▸ hspec₀.2.2.2.2.1⟩,
      ⟨q₀.2.2.1.isLt, hq₀_eq ▸ hspec₀.2.2.2.2.2.1⟩, fun B ↦ ?_⟩
    obtain ⟨B', hB'_mem, hB'_gt⟩ := hinf_set.exists_gt B
    have hspec' := (hstep B').choose_spec.choose_spec
    have hq'_eq : f B' = q₀ := hB'_mem
    exact ⟨(hstep B').choose, by omega, hspec'.2.1, hq'_eq ▸ hspec'.2.2.2.2.2.2⟩
  let entry (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    if h : vpOfMask m ≠ [] then (hex_quad (vpOfMask m) h (hvpOfMask_lt m)).choose else (0, 0, 0, 0)
  refine ⟨⟨(List.range (2 ^ T.L.nV)).map entry, by simp, fun vp hne hvp ↦ ?_⟩⟩
  set m := vpMask T.L.nV vp
  have hm_lt : m < 2 ^ T.L.nV := vpMask_lt T.L.nV vp
  have hsame : ∀ i < T.L.nV, i ∈ vpOfMask m ↔ i ∈ vp :=
    vpMask_inj (hvpOfMask_mask m hm_lt)
  have hne_m : vpOfMask m ≠ [] := by
    cases h : vp with
    | nil => exact (hne h).elim
    | cons c _ =>
      have hc_mem : c ∈ vpOfMask m := (hsame c (hvp c (h ▸ List.mem_cons_self ..))).mpr
        (h ▸ List.mem_cons_self ..)
      exact List.ne_nil_of_mem hc_mem
  have hentry : ((List.range (2 ^ T.L.nV)).map entry)[m]'(by simp [hm_lt]) =
      (hex_quad (vpOfMask m) hne_m (hvpOfMask_lt m)).choose := by
    simp [entry, hne_m]
  have hsp := (hex_quad (vpOfMask m) hne_m (hvpOfMask_lt m)).choose_spec
  rw [hentry]
  have ha_lt := hsp.2.2.1.choose
  have hb_lt := hsp.2.2.2.1.choose
  refine ⟨(hsame _ ha_lt).mp hsp.1, (hsame _ hb_lt).mp hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun B ↦ ?_⟩
  obtain ⟨l, hlB, hl1, hdp_f⟩ := hsp.2.2.2.2 B
  refine ⟨l, hlB, hl1, ?_⟩
  have hdp_eq : ∀ α k w, dpReach T.L (vpOfMask m) α k w ↔ dpReach T.L vp α k w := by
    intro α k; induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w; simp only [dpReach]
      refine and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
        and_congr (ih u) (exists_congr fun c ↦ ?_)
      constructor
      · rintro ⟨hc, hcn, rest⟩; exact ⟨(hsame c hcn).mp hc, hcn, rest⟩
      · rintro ⟨hc, hcn, rest⟩; exact ⟨(hsame c hcn).mpr hc, hcn, rest⟩
  cases hdp2 : pathColorableDP T.L vp
      (hex_quad (vpOfMask m) hne_m (hvpOfMask_lt m)).choose.2.1
      (hex_quad (vpOfMask m) hne_m (hvpOfMask_lt m)).choose.2.2.2 l
  · rfl
  · obtain ⟨u, hu, hru, hed⟩ := (pathColorableDP_iff T.L hvp hl1).mp hdp2
    have hdp1 := (pathColorableDP_iff T.L (hvpOfMask_lt m) hl1).mpr
      ⟨u, hu, (hdp_eq _ _ u).mpr hru, hed⟩
    rw [hdp_f] at hdp1; cases hdp1

/-! ### Part 3: Per-Slice Diagonalization State Machine -/

/-- State of the per-slice diagonalization construction at a single stage. -/
structure SliceState where
  /-- Current finite acyclic graph approximation. -/
  g : FinGraph
  /-- Accumulated list of distinct vertex-multiset color indices already eliminated. -/
  vPrime : List ℕ
  /-- Currently tracked vertex-disjoint simple paths (as vertex-list and edge-list pairs). -/
  paths : List (List ℕ × List ℕ)
  /-- Buckets of vertices grouped by their observed vertex-multiset color index. -/
  ys : List (List ℕ)

/-- Equivalence encoding `SliceState` as a nested product for `Primcodable`. -/
def sliceStateEquiv :
    SliceState ≃ FinGraph × List ℕ × List (List ℕ × List ℕ) × List (List ℕ) where
  toFun s := (s.g, s.vPrime, s.paths, s.ys)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableSliceState : Primcodable SliceState :=
  Primcodable.ofEquiv _ sliceStateEquiv

lemma primrec_sliceState_mk {α : Type*} [Primcodable α]
    {f₁ : α → FinGraph} {f₂ : α → List ℕ} {f₃ : α → List (List ℕ × List ℕ)}
    {f₄ : α → List (List ℕ)}
    (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec (fun a ↦ SliceState.mk (f₁ a) (f₂ a) (f₃ a) (f₄ a)) :=
  (Primrec.of_equiv_symm_iff sliceStateEquiv).mpr
    (Primrec.pair h₁ (Primrec.pair h₂ (Primrec.pair h₃ h₄)))

lemma computable_sliceState_mk {α : Type*} [Primcodable α]
    {f₁ : α → FinGraph} {f₂ : α → List ℕ} {f₃ : α → List (List ℕ × List ℕ)}
    {f₄ : α → List (List ℕ)}
    (h₁ : Computable f₁) (h₂ : Computable f₂) (h₃ : Computable f₃) (h₄ : Computable f₄) :
    Computable (fun a ↦ SliceState.mk (f₁ a) (f₂ a) (f₃ a) (f₄ a)) :=
  Computable.encode_iff.mp
    ((Computable.encode.comp
      (Computable.pair h₁ (Computable.pair h₂ (Computable.pair h₃ h₄)))).of_eq fun _ ↦ rfl)

lemma primrec_sliceState_g : Primrec SliceState.g := Primrec.fst.comp Primrec.of_equiv
lemma primrec_sliceState_vPrime : Primrec SliceState.vPrime :=
  (Primrec.fst.comp Primrec.snd).comp Primrec.of_equiv
lemma primrec_sliceState_paths : Primrec SliceState.paths :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.of_equiv
lemma primrec_sliceState_ys : Primrec SliceState.ys :=
  (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.of_equiv

private lemma primrec_natPair : Primrec₂ Nat.pair :=
  Primrec.encode.of_eq fun p ↦ by
    rw [Encodable.encode_prod_val, Encodable.encode_nat, Encodable.encode_nat]

lemma computable_ite_bool {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Bool} {f g : α → σ} (hp : Computable p) (hf : Computable f) (hg : Computable g) :
    Computable (fun a ↦ if p a then f a else g a) :=
  (Computable.cond hp hf hg).of_eq fun a ↦ by cases p a <;> rfl

/-- Bounded evaluation of partial recursive code `t` at half-edge `((t, v), (t, e))`, filtered to
`< q`. -/
def evalCol (q t m v e : ℕ) : Option ℕ :=
  (Nat.Partrec.Code.evaln m (Nat.Partrec.Code.ofNatCode t)
    (Nat.pair (Nat.pair t v) (Nat.pair t e))).bind fun c ↦ if decide (c < q) then some c else none

lemma primrec_evalCol (q : ℕ) :
    Primrec (fun a : (ℕ × ℕ) × (ℕ × ℕ) ↦ evalCol q a.1.1 a.1.2 a.2.1 a.2.2) := by
  let ht : Primrec (fun a : (ℕ × ℕ) × (ℕ × ℕ) ↦ a.1.1) := Primrec.fst.comp Primrec.fst
  let hm : Primrec (fun a : (ℕ × ℕ) × (ℕ × ℕ) ↦ a.1.2) := Primrec.snd.comp Primrec.fst
  let hv : Primrec (fun a : (ℕ × ℕ) × (ℕ × ℕ) ↦ a.2.1) := Primrec.fst.comp Primrec.snd
  let he : Primrec (fun a : (ℕ × ℕ) × (ℕ × ℕ) ↦ a.2.2) := Primrec.snd.comp Primrec.snd
  have hcode : Primrec Nat.Partrec.Code.ofNatCode :=
    Nat.Partrec.Code.ofNatCode_eq ▸ Primrec.ofNat Nat.Partrec.Code
  have hev : Primrec (fun a : (ℕ × ℕ) × (ℕ × ℕ) ↦
      Nat.Partrec.Code.evaln a.1.2 (Nat.Partrec.Code.ofNatCode a.1.1)
        (Nat.pair (Nat.pair a.1.1 a.2.1) (Nat.pair a.1.1 a.2.2))) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair hm (hcode.comp ht))
        (primrec_natPair.comp (primrec_natPair.comp ht hv) (primrec_natPair.comp ht he)))
  exact Primrec.option_bind hev
    (hc_primrec_ite_bool (hc_primrec_nat_lt.comp Primrec.snd (Primrec.const q))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂

lemma evalCol_lt {q t m v e c : ℕ} (h : evalCol q t m v e = some c) : c < q := by
  simp only [evalCol, Option.bind_eq_some_iff] at h
  rcases h with ⟨x, _, hx⟩
  split_ifs at hx with hlt
  exact (Option.some.inj hx) ▸ of_decide_eq_true hlt

lemma evalCol_mono {q t m₁ m₂ v e c : ℕ} (hle : m₁ ≤ m₂)
    (h : evalCol q t m₁ v e = some c) : evalCol q t m₂ v e = some c := by
  simp only [evalCol, Option.bind_eq_some_iff] at h ⊢
  rcases h with ⟨x, hx, hxc⟩
  exact ⟨x, Nat.Partrec.Code.evaln_mono hle hx, hxc⟩

/-- Primitive-recursive permutation test on lists with entries `< q`. -/
private def listPermFin (q : ℕ) (l₁ l₂ : List ℕ) : Bool :=
  (List.range q).all fun x ↦ l₁.count x == l₂.count x

private lemma primrec_listPermFin (q : ℕ) : Primrec₂ (listPermFin q) :=
  hc_primrec_list_all (Primrec.const (List.range q))
    (Primrec.beq.comp (primrec_list_count_nat.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (primrec_list_count_nat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂

private lemma listPermFin_iff {q : ℕ} {l₁ l₂ : List ℕ}
    (h₁ : ∀ x ∈ l₁, x < q) (h₂ : ∀ x ∈ l₂, x < q) :
    listPermFin q l₁ l₂ = true ↔ l₁.Perm l₂ := by
  rw [listPermFin, List.all_eq_true, List.perm_iff_count]
  constructor
  · intro h a
    by_cases ha : a < q
    · exact beq_iff_eq.mp (h a (List.mem_range.mpr ha))
    · rw [List.count_eq_zero_of_not_mem (fun hm ↦ ha (h₁ a hm)),
        List.count_eq_zero_of_not_mem (fun hm ↦ ha (h₂ a hm))]
  · intro h a ha; exact beq_iff_eq.mpr (h a)

/-- Index `c < L.nV` of the vertex multiset assigned by `evalCol` to vertex `v` in `g`, if all
incident half-edges converge to colors `< L.q` forming `L.vList[c]`. -/
def vertColorIdx {Δ : ℕ} (L : FinLCL Δ) (t m : ℕ) (g : FinGraph) (v : ℕ) : Option ℕ :=
  let opts := ((g.vEdges[v]?).getD []).map (evalCol L.q t m v)
  if opts.all Option.isSome then
    let cols := opts.map (fun o ↦ o.getD 0)
    (List.range L.nV).find? fun c ↦ listPermFin L.q cols ((L.vList[c]?).getD [])
  else none

lemma primrec_vertColorIdx {Δ : ℕ} (L : FinLCL Δ) :
    Primrec (fun a : (ℕ × ℕ) × (FinGraph × ℕ) ↦ vertColorIdx L a.1.1 a.1.2 a.2.1 a.2.2) := by
  let ht : Primrec (fun a : (ℕ × ℕ) × (FinGraph × ℕ) ↦ a.1.1) := Primrec.fst.comp Primrec.fst
  let hm : Primrec (fun a : (ℕ × ℕ) × (FinGraph × ℕ) ↦ a.1.2) := Primrec.snd.comp Primrec.fst
  let hg : Primrec (fun a : (ℕ × ℕ) × (FinGraph × ℕ) ↦ a.2.1) := Primrec.fst.comp Primrec.snd
  let hv : Primrec (fun a : (ℕ × ℕ) × (FinGraph × ℕ) ↦ a.2.2) := Primrec.snd.comp Primrec.snd
  let hes := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (primrec_finGraph_vEdges.comp hg) hv) (Primrec.const [])
  let hopts := Primrec.list_map hes
    ((primrec_evalCol L.q).comp (Primrec.pair (Primrec.pair (ht.comp Primrec.fst)
      (hm.comp Primrec.fst)) (Primrec.pair (hv.comp Primrec.fst) Primrec.snd))).to₂
  let hcols := Primrec.list_map hopts (Primrec.option_getD.comp Primrec.snd (Primrec.const 0)).to₂
  exact hc_primrec_ite_bool (hc_primrec_list_all hopts (Primrec.option_isSome.comp Primrec.snd).to₂)
    (hc_primrec_list_find? (Primrec.const (List.range L.nV))
      ((primrec_listPermFin L.q).comp (hcols.comp Primrec.fst)
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const L.vList) Primrec.snd)
          (Primrec.const []))).to₂)
    (Primrec.const none)

lemma vertColorIdx_eq_some_iff {Δ : ℕ} (L : FinLCL Δ) {t m : ℕ} {g : FinGraph}
    {v c : ℕ} (hv : v < g.nextV) :
    vertColorIdx L t m g v = some c ↔
      ∃ hc : c < L.nV, (∀ e ∈ g.vEdges[v], (evalCol L.q t m v e).isSome = true) ∧
        ((g.vEdges[v]).map (fun e ↦ (evalCol L.q t m v e).getD 0)).Perm
          (L.vList[c]'(L.vList_len.symm ▸ hc)) := by
  simp only [vertColorIdx, List.getElem?_eq_getElem hv, Option.getD_some, List.map_map]
  constructor
  · intro h; split_ifs at h with hall
    have hc_lt : c < L.nV := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hall' : ∀ e ∈ g.vEdges[v], (evalCol L.q t m v e).isSome = true := by
      simpa [List.all_eq_true] using hall
    have hcols_lt : ∀ x ∈ (g.vEdges[v]).map (fun e ↦ (evalCol L.q t m v e).getD 0), x < L.q := by
      intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      cases hev : evalCol L.q t m v e with
      | none => have := hall' e he; simp [hev] at this
      | some col => simpa using evalCol_lt hev
    have hp := List.find?_some h
    rw [List.getElem?_eq_getElem (L.vList_len.symm ▸ hc_lt), Option.getD_some] at hp
    exact ⟨hc_lt, hall', (listPermFin_iff hcols_lt (L.vList_lt c hc_lt)).mp hp⟩
  · rintro ⟨hc_lt, hall', hperm⟩
    have hall : ((g.vEdges[v]).map (evalCol L.q t m v)).all Option.isSome = true := by
      simpa [List.all_eq_true] using hall'
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hall).elim)]
    have hcols_lt : ∀ x ∈ (g.vEdges[v]).map (fun e ↦ (evalCol L.q t m v e).getD 0), x < L.q := by
      intro x hx; rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      cases hev : evalCol L.q t m v e with
      | none => have := hall' e he; simp [hev] at this
      | some col => simpa using evalCol_lt hev
    have hp_c : listPermFin L.q ((g.vEdges[v]).map ((fun o ↦ o.getD 0) ∘ evalCol L.q t m v))
        ((L.vList[c]?).getD []) = true := by
      rw [List.getElem?_eq_getElem (L.vList_len.symm ▸ hc_lt), Option.getD_some]
      exact (listPermFin_iff hcols_lt (L.vList_lt c hc_lt)).mpr hperm
    cases hf : (List.range L.nV).find? (fun c' ↦
        listPermFin L.q ((g.vEdges[v]).map ((fun o ↦ o.getD 0) ∘ evalCol L.q t m v))
          ((L.vList[c']?).getD [])) with
    | none => exact (List.find?_eq_none.mp hf c (List.mem_range.mpr hc_lt) hp_c).elim
    | some c' =>
      have hc'_lt : c' < L.nV := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hp' := List.find?_some hf
      rw [List.getElem?_eq_getElem (L.vList_len.symm ▸ hc'_lt), Option.getD_some] at hp'
      have hperm' := (listPermFin_iff hcols_lt (L.vList_lt c' hc'_lt)).mp hp'
      exact congrArg some (L.vList_nodup c' hc'_lt c hc_lt (hperm'.symm.trans hperm))

lemma vertColorIdx_mono {Δ : ℕ} (L : FinLCL Δ) {t m₁ m₂ : ℕ} {g₁ g₂ : FinGraph}
    {v c : ℕ} (hle : m₁ ≤ m₂) (hext : FinGraphExt g₁ g₂) (hv : v < g₁.nextV)
    (h : vertColorIdx L t m₁ g₁ v = some c) : vertColorIdx L t m₂ g₂ v = some c := by
  have hv₂ : v < g₂.nextV := Nat.lt_of_lt_of_le hv hext.nextV_le
  rw [vertColorIdx_eq_some_iff L hv] at h
  rw [vertColorIdx_eq_some_iff L hv₂, hext.vEdges_eq v hv]
  rcases h with ⟨hc, hall, hperm⟩
  have hcol_eq : ∀ e ∈ g₁.vEdges[v], evalCol L.q t m₂ v e = evalCol L.q t m₁ v e := by
    intro e he
    cases h1 : evalCol L.q t m₁ v e with
    | none => have := hall e he; simp [h1] at this
    | some col => exact evalCol_mono hle h1
  refine ⟨hc, fun e he ↦ by rw [hcol_eq e he]; exact hall e he, ?_⟩
  have hmap : (g₁.vEdges[v]).map (fun e ↦ (evalCol L.q t m₂ v e).getD 0) =
      (g₁.vEdges[v]).map (fun e ↦ (evalCol L.q t m₁ v e).getD 0) :=
    List.map_congr_left fun e he ↦ by rw [hcol_eq e he]
  rwa [hmap]

/-- Check whether `evalCol` at stage `m` gives a valid `P`-coloring along path `p = (vs, es)`. -/
def pathColorOk {Δ : ℕ} (L : FinLCL Δ) (t m : ℕ) (g : FinGraph)
    (p : List ℕ × List ℕ) : Bool :=
  p.1.all (fun v ↦ (vertColorIdx L t m g v).isSome) &&
  (List.range p.2.length).all fun j ↦
    let v1 := (p.1[j]?).getD 0
    let v2 := (p.1[j + 1]?).getD 0
    let e := (p.2[j]?).getD 0
    Option.casesOn (motive := fun _ ↦ Bool) (evalCol L.q t m v1 e) false fun c1 ↦
      Option.casesOn (motive := fun _ ↦ Bool) (evalCol L.q t m v2 e) false fun c2 ↦
        L.edgeOk c1 c2

lemma primrec_pathColorOk {Δ : ℕ} (L : FinLCL Δ) :
    Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (List ℕ × List ℕ) ↦
      pathColorOk L a.1.1.1 a.1.1.2 a.1.2 a.2) := by
  let ht : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (List ℕ × List ℕ) ↦ a.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let hm : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (List ℕ × List ℕ) ↦ a.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hg : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (List ℕ × List ℕ) ↦ a.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hvs : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (List ℕ × List ℕ) ↦ a.2.1) :=
    Primrec.fst.comp Primrec.snd
  let hes : Primrec (fun a : ((ℕ × ℕ) × FinGraph) × (List ℕ × List ℕ) ↦ a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have h1 := hc_primrec_list_all hvs
    (Primrec.option_isSome.comp ((primrec_vertColorIdx L).comp
      (Primrec.pair (Primrec.pair (ht.comp Primrec.fst) (hm.comp Primrec.fst))
        (Primrec.pair (hg.comp Primrec.fst) Primrec.snd)))).to₂
  let hv1 := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (hvs.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
  let hv2 := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (hvs.comp Primrec.fst)
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))) (Primrec.const 0)
  let he := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (hes.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
  let hc1 := (primrec_evalCol L.q).comp (Primrec.pair
    (Primrec.pair (ht.comp Primrec.fst) (hm.comp Primrec.fst)) (Primrec.pair hv1 he))
  let hc2 := (primrec_evalCol L.q).comp (Primrec.pair
    (Primrec.pair (ht.comp Primrec.fst) (hm.comp Primrec.fst)) (Primrec.pair hv2 he))
  have h2 := hc_primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp hes))
    (Primrec.option_casesOn hc1 (Primrec.const false)
      (Primrec.option_casesOn (hc2.comp Primrec.fst) (Primrec.const false)
        (L.edgeOk_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  exact Primrec.and.comp h1 h2


lemma evalCol_eq_some_iff {q t m v e c : ℕ} :
    evalCol q t m v e = some c ↔
      c < q ∧ Nat.Partrec.Code.evaln m (Nat.Partrec.Code.ofNatCode t)
        (Nat.pair (Nat.pair t v) (Nat.pair t e)) = some c := by
  simp only [evalCol, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, hx, hxc⟩
    split_ifs at hxc with hlt
    · obtain rfl : x = c := Option.some.inj hxc
      exact ⟨of_decide_eq_true hlt, hx⟩
  · rintro ⟨hlt, hx⟩
    exact ⟨c, hx, by simp [hlt]⟩

lemma pathColorOk_eq_true_iff {Δ : ℕ} (L : FinLCL Δ) {t m : ℕ} {g : FinGraph}
    {p : List ℕ × List ℕ} :
    pathColorOk L t m g p = true ↔
      (∀ v ∈ p.1, (vertColorIdx L t m g v).isSome = true) ∧
      (∀ j < p.2.length, ∃ c1 c2,
        evalCol L.q t m ((p.1[j]?).getD 0) ((p.2[j]?).getD 0) = some c1 ∧
        evalCol L.q t m ((p.1[j + 1]?).getD 0) ((p.2[j]?).getD 0) = some c2 ∧
        L.edgeOk c1 c2 = true) := by
  simp only [pathColorOk, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  cases hc1 : evalCol L.q t m ((p.1[j]?).getD 0) ((p.2[j]?).getD 0) with
  | none => simp
  | some c1 =>
    cases hc2 : evalCol L.q t m ((p.1[j + 1]?).getD 0) ((p.2[j]?).getD 0) with
    | none => simp
    | some c2 => simp

end Papers.arxiv_2208_06689

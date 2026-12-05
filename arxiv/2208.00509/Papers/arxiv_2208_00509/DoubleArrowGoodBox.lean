module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00509.Defs
public import Papers.arxiv_2208_00509.DoubleArrowAutohomeo
public import Papers.arxiv_2208_00509.ClopenBoxHelpers
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Local Box Product Structure of Autohomeomorphisms of ${}^m\mathbb{A}$ (`Claim 2.6`)

This module proves `Claim 2.6` inside the proof of `Theorem 1.5` / `Theorem 2.6` of
`arXiv:2208.00509`: every autohomeomorphism $h : {}^m\mathbb{A} \simeqₜ {}^m\mathbb{A}$
($m \ge 1$) restricts on a nonempty clopen sub-box of any given nonempty clopen box to a
coordinate permutation composed with a product of strictly monotone or strictly antitone
homeomorphisms onto clopen intervals.

## Main declarations

- `Papers.arxiv_2208_00509.claim_2_6_good_on_box`: Baire-category inductive extraction of a
  nonempty clopen sub-box on which $h$ decomposes as a coordinate permutation composed with a
  product of strictly monotone or antitone homeomorphisms onto clopen intervals.

## Source correspondence

- `main.tex` Section 2 (`lines 204–227`, `Claim` at `lines 215–219`): `claim_2_6_good_on_box`.

## Formalization Notes

None (minor coordinate-index notation typos in `main.tex` lines 209–212, 223, 227 are noted in
`Papers/arxiv_2208_00509/README.md`).
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

/-- Given a clopen box $V \subseteq {}^m\mathbb{A}$ on which $h$ decomposes as
$h(x)(\sigma(j)) = f_j(x(j))$ with each $f_j$ continuous and strictly monotone or antitone, we
can shrink $V$ to a nonempty clopen sub-box $W \subseteq V$ such that every image $f_j''[W_j]$ is
a single nonempty clopen interval. -/
lemma shrink_to_clopenInterval_image {m : ℕ}
    (h : (Fin m → DoubleArrow) ≃ₜ (Fin m → DoubleArrow))
    (V : ClopenBox m) (σ : Equiv.Perm (Fin m)) (f : Fin m → DoubleArrow → DoubleArrow)
    (hf_cont : ∀ j, ContinuousOn (f j) (V j).toSet)
    (hf_mono : ∀ j, StrictMonoOn (f j) (V j).toSet ∨ StrictAntiOn (f j) (V j).toSet)
    (hdecomp : ∀ x ∈ V.toSet, ∀ j, h x (σ j) = f j (x j)) :
    ∃ (W : ClopenBox m) (u v : Fin m → ℝ)
      (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j < v j) (hv : ∀ j, v j ≤ 1),
      W.toSet ⊆ V.toSet ∧
      ∀ j, f j '' (W j).toSet = DoubleArrow.clopenInterval (u j) (v j) (hu j) (huv j) (hv j) := by
  obtain ⟨x₀, hx₀V⟩ := V.nonempty
  have himg_eq : h '' V.toSet =
      Set.pi Set.univ (fun k ↦ f (σ.symm k) '' (V (σ.symm k)).toSet) := by
    ext y
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, hxV, rfl⟩ k
      refine ⟨x (σ.symm k), hxV (σ.symm k) trivial, ?_⟩
      simpa using (hdecomp x hxV (σ.symm k)).symm
    · intro hy
      choose g hgV hgf using hy
      refine ⟨fun j ↦ g (σ j), fun j _ ↦ by simpa using hgV (σ j), ?_⟩
      funext k
      have h1 := hdecomp (fun j ↦ g (σ j)) (fun j _ ↦ by simpa using hgV (σ j)) (σ.symm k)
      simpa [hgf k] using h1
  have himg_clopen : IsClopen (h '' V.toSet) :=
    ⟨h.isClosedMap _ V.isClopen.1, h.isOpenMap _ V.isClopen.2⟩
  have hstep : ∀ j : Fin m, ∃ (wj : ClopenSeg) (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1),
      wj.toSet ⊆ (V j).toSet ∧
      f j '' wj.toSet = DoubleArrow.clopenInterval u v hu huv hv := by
    intro j
    let emb : DoubleArrow → (Fin m → DoubleArrow) := Function.update (h x₀) (σ j)
    have hemb_cont : Continuous emb := continuous_pi fun k ↦ by
      by_cases hkj : k = σ j
      · subst hkj; simpa [emb] using continuous_id'
      · simpa [emb, Function.update_of_ne hkj] using continuous_const
    have hpre_eq : emb ⁻¹' (h '' V.toSet) = f j '' (V j).toSet := by
      ext p
      rw [Set.mem_preimage, himg_eq]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, emb]
      constructor
      · intro hp
        simpa using hp (σ j)
      · intro hp k
        by_cases hkj : k = σ j
        · subst hkj; simpa using hp
        · simp only [Function.update_of_ne hkj]
          refine ⟨x₀ (σ.symm k), hx₀V _ trivial, ?_⟩
          simpa using (hdecomp x₀ hx₀V (σ.symm k)).symm
    have himgj_clopen : IsClopen (f j '' (V j).toSet) := by
      rw [← hpre_eq]
      exact ⟨himg_clopen.1.preimage hemb_cont, himg_clopen.2.preimage hemb_cont⟩
    have hmem0 : f j (x₀ j) ∈ f j '' (V j).toSet := ⟨x₀ j, hx₀V j trivial, rfl⟩
    obtain ⟨q, r, hq, hqr, hr, h0I, hI_sub⟩ :=
      exists_rat_clopenInterval_mem_subset himgj_clopen.2 hmem0
    let I := DoubleArrow.clopenInterval q r hq hqr hr
    have hI_clopen : IsClopen I := DoubleArrow.isClopen_clopenInterval hq hqr hr
    let K : Set DoubleArrow := (V j).toSet ∩ f j ⁻¹' I
    have hK_ne : K.Nonempty := ⟨x₀ j, hx₀V j trivial, h0I⟩
    have hK_clopen : IsClopen K :=
      ⟨(hf_cont j).preimage_isClosed_of_isClosed (V j).isClopen.1 hI_clopen.1,
       (hf_cont j).isOpen_inter_preimage (V j).isClopen.2 hI_clopen.2⟩
    have hK_conv : ∀ y₁ ∈ K, ∀ y₂ ∈ K, ∀ y, y₁ < y → y < y₂ → y ∈ K := by
      intro y₁ hy₁ y₂ hy₂ y hy1 hy2
      have hyV : y ∈ (V j).toSet := ⟨le_trans hy₁.1.1 hy1.le, le_trans hy2.le hy₂.1.2⟩
      refine ⟨hyV, ?_⟩
      rcases hf_mono j with hm | ha
      · exact ⟨le_trans hy₁.2.1 (hm hy₁.1 hyV hy1).le, le_trans (hm hyV hy₂.1 hy2).le hy₂.2.2⟩
      · exact ⟨le_trans hy₂.2.1 (ha hyV hy₂.1 hy2).le, le_trans (ha hy₁.1 hyV hy1).le hy₁.2.2⟩
    obtain ⟨a', b', ha', hab', hb', hK_eq⟩ :=
      clopen_ordConnected_eq_clopenInterval hK_clopen hK_ne hK_conv
    have hfK : f j '' K = I := by
      dsimp only [K]
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hI_sub]
    refine ⟨⟨a', b', ha', hab', hb'⟩, q, r, hq, hqr, hr, fun y hy ↦ ?_, ?_⟩
    · change y ∈ DoubleArrow.clopenInterval a' b' ha' hab' hb' at hy
      rw [← hK_eq] at hy
      exact hy.1
    · change f j '' DoubleArrow.clopenInterval a' b' ha' hab' hb' = I
      rw [← hK_eq]
      exact hfK
  choose W u v hu huv hv hWV hfW using hstep
  exact ⟨W, u, v, hu, huv, hv, fun x hx j _ ↦ hWV j (hx j trivial), hfW⟩

/-- Claim inside `Theorem 2.6` (`main.tex` lines 204–227): given an autohomeomorphism
$h : {}^m\mathbb{A} \simeqₜ {}^m\mathbb{A}$ and any nonempty clopen box
$V_0 \subseteq {}^m\mathbb{A}$, there exists a nonempty clopen sub-box $V \subseteq V_0$, a
coordinate permutation $\sigma \in S_m$, and strictly monotone or strictly antitone continuous
maps $f_j$ ($j \in m$) onto clopen intervals such that $h(x)(\sigma(j)) = f_j(x(j))$ on $V$. -/
theorem claim_2_6_good_on_box {m : ℕ}
    (h : (Fin m → DoubleArrow) ≃ₜ (Fin m → DoubleArrow))
    {a₀ b₀ : Fin m → ℝ}
    (ha₀ : ∀ j, 0 ≤ a₀ j) (hab₀ : ∀ j, a₀ j < b₀ j) (hb₀ : ∀ j, b₀ j ≤ 1) :
    ∃ (a b : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j < b j) (hb : ∀ j, b j ≤ 1)
      (u v : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j < v j) (hv : ∀ j, v j ≤ 1)
      (σ : Equiv.Perm (Fin m)) (f : Fin m → DoubleArrow → DoubleArrow),
      (Set.pi Set.univ fun j ↦ DoubleArrow.clopenInterval (a j) (b j) (ha j) (hab j) (hb j)) ⊆
        (Set.pi Set.univ fun j ↦
          DoubleArrow.clopenInterval (a₀ j) (b₀ j) (ha₀ j) (hab₀ j) (hb₀ j)) ∧
      (∀ j, ContinuousOn (f j)
        (DoubleArrow.clopenInterval (a j) (b j) (ha j) (hab j) (hb j))) ∧
      (∀ j, Set.BijOn (f j)
        (DoubleArrow.clopenInterval (a j) (b j) (ha j) (hab j) (hb j))
        (DoubleArrow.clopenInterval (u j) (v j) (hu j) (huv j) (hv j))) ∧
      (∀ j, StrictMonoOn (f j)
        (DoubleArrow.clopenInterval (a j) (b j) (ha j) (hab j) (hb j)) ∨
        StrictAntiOn (f j)
          (DoubleArrow.clopenInterval (a j) (b j) (ha j) (hab j) (hb j))) ∧
      (∀ x ∈ Set.pi Set.univ (fun j ↦
          DoubleArrow.clopenInterval (a j) (b j) (ha j) (hab j) (hb j)),
        ∀ j, h x (σ j) = f j (x j)) := by
  classical
  let V₀ : ClopenBox m := fun j ↦ ⟨a₀ j, b₀ j, ha₀ j, hab₀ j, hb₀ j⟩
  have hrec : ∀ k ≤ m, ∃ (V : ClopenBox m) (σ : Fin m → Fin m),
      V.toSet ⊆ V₀.toSet ∧
      Set.InjOn σ {i : Fin m | i.1 < k} ∧
      ∀ (i : Fin m) (hi : i.1 < k) (x : Fin m → DoubleArrow), x ∈ V.toSet →
        IsGoodOn (V i).toSet (fun p ↦ h (Function.update x i p)) (σ i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨V₀, id, Subset.rfl, fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩
    | succ k ih =>
      intro hkm
      obtain ⟨Vk, σk, hVk_sub, hσk_inj, hVk_good⟩ := ih (Nat.le_of_succ_le hkm)
      have hkm' : k < m := hkm
      let ik : Fin m := ⟨k, hkm'⟩
      let oiso : (Vk ik).toSet ≃o DoubleArrow :=
        DoubleArrow.orderIsoClopenInterval (Vk ik).ha (Vk ik).hab (Vk ik).hb
      let g : (Fin m → DoubleArrow) → DoubleArrow → (Fin m → DoubleArrow) :=
        fun x p ↦ h (Function.update x ik (oiso.symm p).1)
      have hoiso_cont : Continuous oiso := by
        have htop_eq : (inferInstance : TopologicalSpace DoubleArrow) =
            Preorder.topology DoubleArrow :=
          OrderTopology.topology_eq_generate_intervals
        rw [continuous_def]
        intro U hU
        have hU' : (Preorder.topology DoubleArrow).IsOpen U := htop_eq ▸ hU
        have hopen_of_gen : ∀ {s : Set DoubleArrow},
            TopologicalSpace.GenerateOpen _ s → IsOpen s := fun {s} hs ↦
          (congrFun (congrArg (@TopologicalSpace.IsOpen DoubleArrow) htop_eq) s).mpr hs
        change TopologicalSpace.GenerateOpen _ U at hU'
        induction hU' with
        | basic S hS =>
          rcases hS with ⟨y, rfl | rfl⟩
          · have hpre : oiso ⁻¹' Set.Ioi y = Subtype.val ⁻¹' Set.Ioi (oiso.symm y).1 := by
              ext z
              simp only [Set.mem_preimage, Set.mem_Ioi, Subtype.coe_lt_coe]
              exact ⟨fun h ↦ by simpa using oiso.symm.strictMono h,
                fun h ↦ by simpa using oiso.strictMono h⟩
            rw [hpre]
            exact isOpen_Ioi.preimage continuous_subtype_val
          · have hpre : oiso ⁻¹' Set.Iio y = Subtype.val ⁻¹' Set.Iio (oiso.symm y).1 := by
              ext z
              simp only [Set.mem_preimage, Set.mem_Iio, Subtype.coe_lt_coe]
              exact ⟨fun h ↦ by simpa using oiso.symm.strictMono h,
                fun h ↦ by simpa using oiso.strictMono h⟩
            rw [hpre]
            exact isOpen_Iio.preimage continuous_subtype_val
        | univ => exact isOpen_univ
        | inter _ _ h1 h2 ih1 ih2 =>
          exact (ih1 (hopen_of_gen h1)).inter (ih2 (hopen_of_gen h2))
        | sUnion _ hS ih =>
          rw [Set.preimage_sUnion]
          exact isOpen_biUnion fun s hs ↦ ih s hs (hopen_of_gen (hS s hs))
      have : CompactSpace (Vk ik).toSet :=
        isCompact_iff_compactSpace.mp (Vk ik).isClopen.1.isCompact
      have hoiso_symm_cont : Continuous (fun p : DoubleArrow ↦ (oiso.symm p).1) :=
        continuous_subtype_val.comp hoiso_cont.homeoOfEquivCompactToT2.symm.continuous
      have hg_embed : ∀ x, Topology.IsEmbedding (g x) := by
        intro x
        have hcont : Continuous (g x) := h.continuous.comp (continuous_pi fun l ↦ by
          by_cases hlik : l = ik
          · subst hlik; simpa [Function.update_self] using hoiso_symm_cont
          · simpa [Function.update_of_ne hlik] using continuous_const)
        have hinj : Function.Injective (g x) := by
          intro p q hpq
          have h1 := h.injective hpq
          have h2 := congrFun h1 ik
          simp only [Function.update_self] at h2
          exact oiso.symm.injective (Subtype.ext h2)
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      have hg_gdelta : ∀ x, IsGδ (Set.range (g x)) := by
        intro x
        let S : Set (Fin m → DoubleArrow) :=
          {y : Fin m → DoubleArrow | y ik ∈ (Vk ik).toSet} ∩
            ⋂ l ∈ Finset.univ.filter (· ≠ ik), {y : Fin m → DoubleArrow | y l = x l}
        have hS_gdelta : IsGδ S := by
          refine ((Vk ik).isClopen.2.preimage (continuous_apply ik)).isGδ.inter ?_
          induction (Finset.univ.filter (· ≠ ik)) using Finset.induction_on with
          | empty => simp [IsGδ.univ]
          | @insert l s _ ih =>
            simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
            have hl : IsGδ {y : Fin m → DoubleArrow | y l = x l} := by
              change IsGδ ((fun y : Fin m → DoubleArrow ↦ y l) ⁻¹' {x l})
              exact (IsGδ.singleton (x l)).preimage (continuous_apply l)
            exact hl.inter ih
        have hrange_eq : Set.range (g x) = h.symm ⁻¹' S := by
          ext z
          simp only [Set.mem_range, Set.mem_preimage, S, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨p, rfl⟩
            rw [h.symm_apply_apply]
            refine ⟨?_, fun l hl ↦ ?_⟩
            · simp
            · simp [Function.update_of_ne hl]
          · rintro ⟨hyik, hyother⟩
            refine ⟨oiso ⟨h.symm z ik, hyik⟩, ?_⟩
            apply h.symm.injective
            rw [h.symm_apply_apply]
            funext l
            by_cases hlik : l = ik
            · subst hlik
              simp [Function.update_self]
            · simp [Function.update_of_ne hlik, hyother l hlik]
        rw [hrange_eq]
        exact hS_gdelta.preimage h.symm.continuous
      let Idx := {qr : ℚ × ℚ // (0 : ℝ) ≤ qr.1 ∧ (qr.1 : ℝ) < qr.2 ∧ (qr.2 : ℝ) ≤ 1} × Fin m
      let X := Vk.toSet
      have : CompactSpace X := isCompact_iff_compactSpace.mp Vk.isClopen.1.isCompact
      have : BaireSpace X := inferInstance
      let E : Idx → Set X := fun α ↦
        {x : X | IsGoodOn (DoubleArrow.clopenInterval α.1.1.1 α.1.1.2
          α.1.2.1 α.1.2.2.1 α.1.2.2.2) (g x.1) α.2}
      have huniv : (⋃ α : Idx, E α) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        obtain ⟨a, b, ha, hab, hb, _, _, hgood0⟩ :=
          lemma_2_5_exists_good_sequence (g x.1) (hg_embed x.1) (hg_gdelta x.1)
        obtain ⟨q, r, hq, hqr, hr, hsub_qr⟩ :=
          DoubleArrow.exists_rat_clopenInterval_subset
            (DoubleArrow.isClopen_clopenInterval (ha 0) (hab 0) (hb 0)).2
            (DoubleArrow.nonempty_clopenInterval (ha 0) (hab 0) (hb 0))
        obtain ⟨j₀, hj₀⟩ := isGood_iff.mp (hgood0 0)
        obtain ⟨hsm₀, hconst₀⟩ := isGoodOn_iff.mp hj₀
        refine ⟨(⟨(q, r), hq, hqr, hr⟩, j₀), isGoodOn_iff.mpr ⟨
          hsm₀.elim (fun h1 ↦ Or.inl (h1.mono hsub_qr)) (fun h1 ↦ Or.inr (h1.mono hsub_qr)),
          fun j hj ↦ let ⟨c, hc⟩ := hconst₀ j hj; ⟨c, fun p hp ↦ hc p (hsub_qr hp)⟩⟩⟩
      have hdense_int : Dense (⋃ α : Idx, interior (closure (E α))) := by
        refine dense_iUnion_interior_of_closed (fun _ ↦ isClosed_closure) ?_
        rw [← Set.univ_subset_iff, ← huniv]
        exact Set.iUnion_mono fun α ↦ subset_closure
      obtain ⟨x₀_raw, hx₀Vk⟩ := Vk.nonempty
      have : Nonempty X := ⟨⟨x₀_raw, hx₀Vk⟩⟩
      obtain ⟨y₀, hy₀⟩ := hdense_int.nonempty
      simp only [Set.mem_iUnion] at hy₀
      obtain ⟨α₀, hy₀_int⟩ := hy₀
      rcases α₀ with ⟨⟨⟨q, r⟩, hq, hqr, hr⟩, j₀⟩
      have hopenX : IsOpen (interior (closure (E (⟨(q, r), hq, hqr, hr⟩, j₀)))) := isOpen_interior
      rw [isOpen_induced_iff] at hopenX
      obtain ⟨U, hUopen, hUeq⟩ := hopenX
      have hy₀U : y₀.1 ∈ U := by
        have : y₀ ∈ Subtype.val ⁻¹' U := hUeq ▸ hy₀_int
        exact this
      obtain ⟨lo, hi, hlo, hlohi, hhi, hy₀W, hW_sub⟩ :=
        exists_clopenBox_mem_subset (hUopen.inter Vk.isClopen.2) ⟨hy₀U, y₀.2⟩
      let W : ClopenBox m := fun j ↦ ⟨lo j, hi j, hlo j, hlohi j, hhi j⟩
      have hW_in_cl : ∀ (y : Fin m → DoubleArrow) (hyW : y ∈ W.toSet),
          (⟨y, (hW_sub hyW).2⟩ : X) ∈ closure (E (⟨(q, r), hq, hqr, hr⟩, j₀)) := by
        intro y hyW
        have hyU : (⟨y, (hW_sub hyW).2⟩ : X) ∈ Subtype.val ⁻¹' U := (hW_sub hyW).1
        rw [hUeq] at hyU
        exact interior_subset hyU
      set Jqr := DoubleArrow.clopenInterval q r hq hqr hr
      have hclaim26 : ∀ y ∈ W.toSet, IsGoodOn Jqr (g y) j₀ := by
        intro y hyW
        have hcl := hW_in_cl y hyW
        rw [mem_closure_iff_seq_limit] at hcl
        obtain ⟨xn, hxnE, hxn_lim⟩ := hcl
        have hxn_tend : Tendsto (fun n ↦ (xn n).1) atTop (nhds y) :=
          continuous_subtype_val.continuousAt.tendsto.comp hxn_lim
        have htend_eval : ∀ (p : DoubleArrow) (j : Fin m),
            Tendsto (fun n ↦ g (xn n).1 p j) atTop (nhds (g y p j)) := by
          intro p j
          have hc : Continuous (fun z : Fin m → DoubleArrow ↦ g z p j) :=
            (continuous_apply j).comp h.continuous |>.comp (continuous_pi fun l ↦ by
              by_cases hlik : l = ik
              · subst hlik; simpa using continuous_const
              · simpa [Function.update_of_ne hlik] using continuous_apply l)
          exact hc.continuousAt.tendsto.comp hxn_tend
        have hconst_other : ∀ j ≠ j₀, ∃ c : DoubleArrow, ∀ p ∈ Jqr, g y p j = c := by
          intro j hj
          let p₀ := DoubleArrow.mkRight ⟨q, hq, hqr.trans_le hr⟩
          have hp₀ : p₀ ∈ Jqr := Set.left_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq hqr hr).le
          refine ⟨g y p₀ j, fun p hp ↦ ?_⟩
          have heq_n : ∀ n : ℕ, g (xn n).1 p j = g (xn n).1 p₀ j := by
            intro n
            have hxn_good : IsGoodOn Jqr (g (xn n).1) j₀ := hxnE n
            obtain ⟨c_n, hc_n⟩ := (isGoodOn_iff.mp hxn_good).2 j hj
            exact (hc_n p hp).trans (hc_n p₀ hp₀).symm
          exact tendsto_nhds_unique (htend_eval p j)
            (by simpa only [heq_n] using htend_eval p₀ j)
        have hinj_j₀ : Set.InjOn (fun p ↦ g y p j₀) Jqr := by
          intro p₁ hp₁ p₂ hp₂ heq
          apply (hg_embed y).injective
          funext j
          by_cases hjj : j = j₀
          · subst hjj; exact heq
          · obtain ⟨c, hc⟩ := hconst_other j hjj
            exact (hc p₁ hp₁).trans (hc p₂ hp₂).symm
        refine isGoodOn_iff.mpr ⟨?_, hconst_other⟩
        let pL := DoubleArrow.mkRight ⟨q, hq, hqr.trans_le hr⟩
        let pR := DoubleArrow.mkLeft ⟨r, hq.trans_lt hqr, hr⟩
        have hpL : pL ∈ Jqr := Set.left_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq hqr hr).le
        have hpR : pR ∈ Jqr := Set.right_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq hqr hr).le
        have hpLR : pL < pR := DoubleArrow.mkRight_lt_mkLeft hq hqr hr
        by_cases hdir : g y pL j₀ ≤ g y pR j₀
        · left
          intro p₁ hp₁ p₂ hp₂ hp12
          have hlt_LR : g y pL j₀ < g y pR j₀ :=
            lt_of_le_of_ne hdir (fun heq ↦ hpLR.ne (hinj_j₀ hpL hpR heq))
          have hev_lt : ∀ᶠ n in atTop, g (xn n).1 pL j₀ < g (xn n).1 pR j₀ :=
            Filter.Tendsto.eventually_lt (htend_eval pL j₀) (htend_eval pR j₀) hlt_LR
          have hev_le12 : ∀ᶠ n in atTop, g (xn n).1 p₁ j₀ ≤ g (xn n).1 p₂ j₀ := by
            filter_upwards [hev_lt] with n hn
            have hxn_good : IsGoodOn Jqr (g (xn n).1) j₀ := hxnE n
            rcases (isGoodOn_iff.mp hxn_good).1 with hsm | hsa
            · exact (hsm hp₁ hp₂ hp12).le
            · exact absurd (hsa hpL hpR hpLR) (not_lt.mpr hn.le)
          have hle12 : g y p₁ j₀ ≤ g y p₂ j₀ :=
            le_of_tendsto_of_tendsto (htend_eval p₁ j₀) (htend_eval p₂ j₀) hev_le12
          exact lt_of_le_of_ne hle12 (fun heq ↦ hp12.ne (hinj_j₀ hp₁ hp₂ heq))
        · right
          intro p₁ hp₁ p₂ hp₂ hp12
          have hlt_RL : g y pR j₀ < g y pL j₀ := not_le.mp hdir
          have hev_lt : ∀ᶠ n in atTop, g (xn n).1 pR j₀ < g (xn n).1 pL j₀ :=
            Filter.Tendsto.eventually_lt (htend_eval pR j₀) (htend_eval pL j₀) hlt_RL
          have hev_ge12 : ∀ᶠ n in atTop, g (xn n).1 p₂ j₀ ≤ g (xn n).1 p₁ j₀ := by
            filter_upwards [hev_lt] with n hn
            have hxn_good : IsGoodOn Jqr (g (xn n).1) j₀ := hxnE n
            rcases (isGoodOn_iff.mp hxn_good).1 with hsm | hsa
            · exact absurd (hsm hpL hpR hpLR) (not_lt.mpr hn.le)
            · exact (hsa hp₁ hp₂ hp12).le
          have hge12 : g y p₂ j₀ ≤ g y p₁ j₀ :=
            le_of_tendsto_of_tendsto (htend_eval p₂ j₀) (htend_eval p₁ j₀) hev_ge12
          exact lt_of_le_of_ne hge12 (fun heq ↦ hp12.ne' (hinj_j₀ hp₂ hp₁ heq))
      let pL := DoubleArrow.mkRight ⟨q, hq, hqr.trans_le hr⟩
      let pR := DoubleArrow.mkLeft ⟨r, hq.trans_lt hqr, hr⟩
      have hpLR : pL < pR := DoubleArrow.mkRight_lt_mkLeft hq hqr hr
      have himg_lt : (oiso.symm pL).1 < (oiso.symm pR).1 := oiso.symm.strictMono hpLR
      have hL_side : (oiso.symm pL).1.side = true := by
        rcases eq_or_lt_of_le hq with hq0 | hqpos
        · have hpL_bot : pL = ⊥ := DoubleArrow.ext_pi_side (Subtype.ext hq0.symm) rfl
          have hmin_vk : oiso.symm ⊥ = ⟨DoubleArrow.mkRight ⟨(Vk ik).a, (Vk ik).ha,
              (Vk ik).hab.trans_le (Vk ik).hb⟩,
              Set.left_mem_Icc.mpr
                (DoubleArrow.mkRight_lt_mkLeft (Vk ik).ha (Vk ik).hab (Vk ik).hb).le⟩ := by
            apply oiso.injective
            rw [oiso.apply_symm_apply]
            apply le_antisymm bot_le
            rw [← oiso.apply_symm_apply ⊥]
            exact oiso.monotone (oiso.symm ⊥).2.1
          rw [hpL_bot, hmin_vk]
          rfl
        · by_contra hns
          have hfalse : (oiso.symm pL).1.side = false := Bool.eq_false_iff.mpr hns
          let pL' := DoubleArrow.mkLeft ⟨q, hqpos, hqr.le.trans hr⟩
          have hpL'_lt : pL' < pL := DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)
          have hlt' : (oiso.symm pL').1 < (oiso.symm pL).1 := oiso.symm.strictMono hpL'_lt
          have hpi_lt : ((oiso.symm pL').1.pi : ℝ) < ((oiso.symm pL).1.pi : ℝ) := by
            rcases DoubleArrow.lt_iff.mp hlt' with h1 | ⟨_, hs⟩
            · exact h1
            · rw [hfalse] at hs; cases hs' : (oiso.symm pL').1.side <;> rw [hs'] at hs <;> cases hs
          let mid : ℝ := (((oiso.symm pL').1.pi : ℝ) + ((oiso.symm pL).1.pi : ℝ)) / 2
          have hmid_gt : ((oiso.symm pL').1.pi : ℝ) < mid := by
            change ((oiso.symm pL').1.pi : ℝ) <
              (((oiso.symm pL').1.pi : ℝ) + ((oiso.symm pL).1.pi : ℝ)) / 2
            linarith
          have hmid_lt : mid < ((oiso.symm pL).1.pi : ℝ) := by
            change (((oiso.symm pL').1.pi : ℝ) + ((oiso.symm pL).1.pi : ℝ)) / 2 <
              ((oiso.symm pL).1.pi : ℝ)
            linarith
          have hmid0 : 0 < mid := lt_of_le_of_lt (oiso.symm pL').1.pi.2.1 hmid_gt
          have hmid1 : mid < 1 := lt_of_lt_of_le hmid_lt (oiso.symm pL).1.pi.2.2
          let u := DoubleArrow.mkLeft ⟨mid, hmid0, hmid1.le⟩
          have hu1 : (oiso.symm pL').1 < u := DoubleArrow.lt_iff.mpr (.inl hmid_gt)
          have hu2 : u < (oiso.symm pL).1 := DoubleArrow.lt_iff.mpr (.inl hmid_lt)
          have huVk : u ∈ (Vk ik).toSet :=
            ⟨(oiso.symm pL').2.1.trans hu1.le, hu2.le.trans (oiso.symm pL).2.2⟩
          have ho1 : pL' < oiso ⟨u, huVk⟩ := by
            rw [← oiso.apply_symm_apply pL']; exact oiso.strictMono hu1
          have ho2 : oiso ⟨u, huVk⟩ < pL := by
            rw [← oiso.apply_symm_apply pL]; exact oiso.strictMono hu2
          rcases DoubleArrow.lt_iff.mp ho1 with h1 | ⟨heq1, hs1⟩ <;>
            rcases DoubleArrow.lt_iff.mp ho2 with h2 | ⟨heq2, hs2⟩
          · exact lt_asymm h1 h2
          · have : q < ((oiso ⟨u, huVk⟩).pi : ℝ) := h1
            have : ((oiso ⟨u, huVk⟩).pi : ℝ) = q := congrArg Subtype.val heq2
            linarith
          · have : q = ((oiso ⟨u, huVk⟩).pi : ℝ) := congrArg Subtype.val heq1
            have : ((oiso ⟨u, huVk⟩).pi : ℝ) < q := h2
            linarith
          · cases hsu : (oiso ⟨u, huVk⟩).side <;> simp [pL', pL, hsu] at hs1 hs2
      have hR_side : (oiso.symm pR).1.side = false := by
        rcases lt_or_eq_of_le hr with hrlt | hr1
        · by_contra hns
          have htrue : (oiso.symm pR).1.side = true := by
            cases hs : (oiso.symm pR).1.side <;> simp_all
          let pR' := DoubleArrow.mkRight ⟨r, hq.trans hqr.le, hrlt⟩
          have hpR_lt : pR < pR' := DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)
          have hlt' : (oiso.symm pR).1 < (oiso.symm pR').1 := oiso.symm.strictMono hpR_lt
          have hpi_lt : ((oiso.symm pR).1.pi : ℝ) < ((oiso.symm pR').1.pi : ℝ) := by
            rcases DoubleArrow.lt_iff.mp hlt' with h1 | ⟨_, hs⟩
            · exact h1
            · rw [htrue] at hs; cases hs' : (oiso.symm pR').1.side <;> rw [hs'] at hs <;> cases hs
          let mid : ℝ := (((oiso.symm pR).1.pi : ℝ) + ((oiso.symm pR').1.pi : ℝ)) / 2
          have hmid_gt : ((oiso.symm pR).1.pi : ℝ) < mid := by
            change ((oiso.symm pR).1.pi : ℝ) <
              (((oiso.symm pR).1.pi : ℝ) + ((oiso.symm pR').1.pi : ℝ)) / 2
            linarith
          have hmid_lt : mid < ((oiso.symm pR').1.pi : ℝ) := by
            change (((oiso.symm pR).1.pi : ℝ) + ((oiso.symm pR').1.pi : ℝ)) / 2 <
              ((oiso.symm pR').1.pi : ℝ)
            linarith
          have hmid0 : 0 < mid := lt_of_le_of_lt (oiso.symm pR).1.pi.2.1 hmid_gt
          have hmid1 : mid < 1 := lt_of_lt_of_le hmid_lt (oiso.symm pR').1.pi.2.2
          let u := DoubleArrow.mkLeft ⟨mid, hmid0, hmid1.le⟩
          have hu1 : (oiso.symm pR).1 < u := DoubleArrow.lt_iff.mpr (.inl hmid_gt)
          have hu2 : u < (oiso.symm pR').1 := DoubleArrow.lt_iff.mpr (.inl hmid_lt)
          have huVk : u ∈ (Vk ik).toSet :=
            ⟨(oiso.symm pR).2.1.trans hu1.le, hu2.le.trans (oiso.symm pR').2.2⟩
          have ho1 : pR < oiso ⟨u, huVk⟩ := by
            rw [← oiso.apply_symm_apply pR]; exact oiso.strictMono hu1
          have ho2 : oiso ⟨u, huVk⟩ < pR' := by
            rw [← oiso.apply_symm_apply pR']; exact oiso.strictMono hu2
          rcases DoubleArrow.lt_iff.mp ho1 with h1 | ⟨heq1, hs1⟩ <;>
            rcases DoubleArrow.lt_iff.mp ho2 with h2 | ⟨heq2, hs2⟩
          · exact lt_asymm h1 h2
          · have : r < ((oiso ⟨u, huVk⟩).pi : ℝ) := h1
            have : ((oiso ⟨u, huVk⟩).pi : ℝ) = r := congrArg Subtype.val heq2
            linarith
          · have : r = ((oiso ⟨u, huVk⟩).pi : ℝ) := congrArg Subtype.val heq1
            have : ((oiso ⟨u, huVk⟩).pi : ℝ) < r := h2
            linarith
          · cases hsu : (oiso ⟨u, huVk⟩).side <;> simp [pR, pR', hsu] at hs1 hs2
        · have hpR_top : pR = ⊤ := DoubleArrow.ext_pi_side (Subtype.ext hr1) rfl
          have hmax_vk : oiso.symm ⊤ = ⟨DoubleArrow.mkLeft ⟨(Vk ik).b,
              (Vk ik).ha.trans_lt (Vk ik).hab, (Vk ik).hb⟩,
              Set.right_mem_Icc.mpr
                (DoubleArrow.mkRight_lt_mkLeft (Vk ik).ha (Vk ik).hab (Vk ik).hb).le⟩ := by
            apply oiso.injective
            rw [oiso.apply_symm_apply]
            apply le_antisymm _ le_top
            rw [← oiso.apply_symm_apply ⊤]
            exact oiso.monotone (oiso.symm ⊤).2.2
          rw [hpR_top, hmax_vk]
          rfl
      have hnew_ab : ((oiso.symm pL).1.pi : ℝ) < ((oiso.symm pR).1.pi : ℝ) := by
        rcases DoubleArrow.lt_iff.mp himg_lt with h1 | ⟨_, hs⟩
        · exact h1
        · rw [hL_side, hR_side] at hs; cases hs
      let seg_ik : ClopenSeg := ⟨(oiso.symm pL).1.pi, (oiso.symm pR).1.pi,
        (oiso.symm pL).1.pi.2.1, hnew_ab, (oiso.symm pR).1.pi.2.2⟩
      have hseg_ik_eq : seg_ik.toSet = (fun p ↦ (oiso.symm p).1) '' Jqr := by
        have hL_eq : (oiso.symm pL).1 =
            DoubleArrow.mkRight ⟨seg_ik.a, seg_ik.ha, seg_ik.hab.trans_le seg_ik.hb⟩ :=
          DoubleArrow.ext_pi_side rfl hL_side
        have hR_eq : (oiso.symm pR).1 =
            DoubleArrow.mkLeft ⟨seg_ik.b, seg_ik.ha.trans_lt seg_ik.hab, seg_ik.hb⟩ :=
          DoubleArrow.ext_pi_side rfl hR_side
        ext z
        change z ∈ DoubleArrow.clopenInterval seg_ik.a seg_ik.b seg_ik.ha seg_ik.hab seg_ik.hb ↔
          z ∈ (fun p ↦ (oiso.symm p).1) '' Jqr
        simp only [DoubleArrow.clopenInterval_def, Set.mem_Icc, Set.mem_image]
        rw [← hL_eq, ← hR_eq]
        constructor
        · rintro ⟨hz1, hz2⟩
          have hz_mem : z ∈ (Vk ik).toSet :=
            ⟨(oiso.symm pL).2.1.trans hz1, hz2.trans (oiso.symm pR).2.2⟩
          refine ⟨oiso ⟨z, hz_mem⟩, ⟨?_, ?_⟩, ?_⟩
          · have hpL_eq : DoubleArrow.mkRight ⟨q, hq, hqr.trans_le hr⟩ = oiso (oiso.symm pL) :=
              (oiso.apply_symm_apply pL).symm
            rw [hpL_eq]; exact oiso.monotone hz1
          · have hpR_eq : DoubleArrow.mkLeft ⟨r, hq.trans_lt hqr, hr⟩ = oiso (oiso.symm pR) :=
              (oiso.apply_symm_apply pR).symm
            rw [hpR_eq]; exact oiso.monotone hz2
          · exact congrArg Subtype.val (oiso.symm_apply_apply ⟨z, hz_mem⟩)
        · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
          exact ⟨oiso.symm.monotone hp1, oiso.symm.monotone hp2⟩
      let Vnext : ClopenBox m := Function.update W ik seg_ik
      have hVnext_sub_Vk : Vnext.toSet ⊆ Vk.toSet := by
        intro x hx j _
        by_cases hji : j = ik
        · subst hji
          have hj := hx ik trivial
          simp only [Vnext, Function.update_self] at hj
          rw [hseg_ik_eq] at hj
          obtain ⟨p, _, hp_eq⟩ := hj
          rw [← hp_eq]
          exact (oiso.symm p).2
        · have hjW : x j ∈ (W j).toSet := by
            simpa [Vnext, Function.update_of_ne hji] using hx j trivial
          have hupd : Function.update y₀.1 j (x j) ∈ W.toSet := by
            intro l _
            by_cases hlj : l = j
            · subst hlj; simpa using hjW
            · rw [Function.update_of_ne hlj]
              exact hy₀W l trivial
          simpa using (hW_sub hupd).2 j trivial
      let σnext : Fin m → Fin m := Function.update σk ik j₀
      have hgood_next : ∀ (i : Fin m) (hi : i.1 < k + 1) (x : Fin m → DoubleArrow),
          x ∈ Vnext.toSet →
          IsGoodOn (Vnext i).toSet (fun p ↦ h (Function.update x i p)) (σnext i) := by
        intro i hi x hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne_ik : i ≠ ik := fun h ↦ by
            have hv := congrArg Fin.val h; simp [ik] at hv; omega
          simp only [σnext, Function.update_of_ne hne_ik]
          have hsub_i : (Vnext i).toSet ⊆ (Vk i).toSet := by
            intro p hp
            have hupd : Function.update x i p ∈ Vnext.toSet := by
              intro l _
              by_cases hli : l = i
              · subst hli; simpa using hp
              · simpa [Function.update_of_ne hli] using hx l trivial
            simpa using hVnext_sub_Vk hupd i trivial
          obtain ⟨hsm, hconst⟩ := isGoodOn_iff.mp (hVk_good i hlt x (hVnext_sub_Vk hx))
          exact isGoodOn_iff.mpr ⟨hsm.elim (fun h1 ↦ Or.inl (h1.mono hsub_i))
            (fun h1 ↦ Or.inr (h1.mono hsub_i)),
            fun j hj ↦ let ⟨c, hc⟩ := hconst j hj; ⟨c, fun p hp ↦ hc p (hsub_i hp)⟩⟩
        · have hieq : i = ik := Fin.ext heq
          subst hieq
          simp only [σnext, Vnext, Function.update_self]
          have hyW : Function.update x ik (y₀.1 ik) ∈ W.toSet := by
            intro l _
            by_cases hlik : l = ik
            · subst hlik
              rw [Function.update_self]
              exact hy₀W ik trivial
            · simpa [Vnext, Function.update_of_ne hlik] using hx l trivial
          have hg_eq : g (Function.update x ik (y₀.1 ik)) = g x := by
            funext p
            simp [g]
          have hgood_x : IsGoodOn Jqr (g x) j₀ := by
            rw [← hg_eq]
            exact hclaim26 (Function.update x ik (y₀.1 ik)) hyW
          obtain ⟨hsm, hconst⟩ := isGoodOn_iff.mp hgood_x
          refine isGoodOn_iff.mpr ⟨?_, ?_⟩
          · rcases hsm with h1 | h2
            · left
              intro z₁ hz₁ z₂ hz₂ hz12
              rw [hseg_ik_eq] at hz₁ hz₂
              obtain ⟨p₁, hp₁, rfl⟩ := hz₁
              obtain ⟨p₂, hp₂, rfl⟩ := hz₂
              have hp12 : p₁ < p₂ := by
                rcases lt_trichotomy p₁ p₂ with h | rfl | h
                · exact h
                · exact absurd rfl hz12.ne
                · exfalso; exact lt_asymm hz12 (oiso.symm.strictMono h)
              exact h1 hp₁ hp₂ hp12
            · right
              intro z₁ hz₁ z₂ hz₂ hz12
              rw [hseg_ik_eq] at hz₁ hz₂
              obtain ⟨p₁, hp₁, rfl⟩ := hz₁
              obtain ⟨p₂, hp₂, rfl⟩ := hz₂
              have hp12 : p₁ < p₂ := by
                rcases lt_trichotomy p₁ p₂ with h | rfl | h
                · exact h
                · exact absurd rfl hz12.ne
                · exfalso; exact lt_asymm hz12 (oiso.symm.strictMono h)
              exact h2 hp₁ hp₂ hp12
          · intro j hj
            obtain ⟨c, hc⟩ := hconst j hj
            refine ⟨c, fun z hz ↦ ?_⟩
            rw [hseg_ik_eq] at hz
            obtain ⟨p, hp, rfl⟩ := hz
            exact hc p hp
      have hinj_next : Set.InjOn σnext {i : Fin m | i.1 < k + 1} := by
        intro i₁ hi₁ i₂ hi₂ heq
        by_contra hne
        obtain ⟨a, haV⟩ := Vnext.nonempty
        let j_star := σnext i₁
        have hj_star_eq : σnext i₂ = j_star := heq.symm
        let Φ : DoubleArrow × DoubleArrow → DoubleArrow := fun pq ↦
          h (Function.update (Function.update a i₁ pq.1) i₂ pq.2) j_star
        have hΦ_cont : ContinuousOn Φ ((Vnext i₁).toSet ×ˢ (Vnext i₂).toSet) :=
          ((continuous_apply j_star).comp h.continuous |>.comp (continuous_pi fun l ↦ by
            by_cases hli₂ : l = i₂
            · subst hli₂; simpa using continuous_snd
            · by_cases hli₁ : l = i₁
              · subst hli₁; simpa [Function.update_of_ne hli₂] using continuous_fst
              · simpa [Function.update_of_ne hli₂, Function.update_of_ne hli₁]
                  using continuous_const)).continuousOn
        have hΦ_inj : Set.InjOn Φ ((Vnext i₁).toSet ×ˢ (Vnext i₂).toSet) := by
          rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂⟩ ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩ heqΦ
          let xp := Function.update (Function.update a i₁ p₁) i₂ p₂
          let xq := Function.update (Function.update a i₁ q₁) i₂ q₂
          let xmid := Function.update (Function.update a i₁ q₁) i₂ p₂
          have hxpV : xp ∈ Vnext.toSet := by
            intro l _
            by_cases hli₂ : l = i₂
            · subst hli₂; simpa [xp] using hp₂
            · by_cases hli₁ : l = i₁
              · subst hli₁; simpa [xp, Function.update_of_ne hli₂] using hp₁
              · simpa [xp, Function.update_of_ne hli₂, Function.update_of_ne hli₁]
                  using haV l trivial
          have hxmidV : xmid ∈ Vnext.toSet := by
            intro l _
            by_cases hli₂ : l = i₂
            · subst hli₂; simpa [xmid] using hp₂
            · by_cases hli₁ : l = i₁
              · subst hli₁; simpa [xmid, Function.update_of_ne hli₂] using hq₁
              · simpa [xmid, Function.update_of_ne hli₂, Function.update_of_ne hli₁]
                  using haV l trivial
          have hxqV : xq ∈ Vnext.toSet := by
            intro l _
            by_cases hli₂ : l = i₂
            · subst hli₂; simpa [xq] using hq₂
            · by_cases hli₁ : l = i₁
              · subst hli₁; simpa [xq, Function.update_of_ne hli₂] using hq₁
              · simpa [xq, Function.update_of_ne hli₂, Function.update_of_ne hli₁]
                  using haV l trivial
          have hh_eq : h xp = h xq := by
            funext l
            by_cases hlj : l = j_star
            · subst hlj; exact heqΦ
            · obtain ⟨c₁, hc₁⟩ := (isGoodOn_iff.mp (hgood_next i₁ hi₁ xmid hxmidV)).2 l hlj
              have h1 : h xp l = h xmid l := by
                have hxp_upd : xp = Function.update xmid i₁ p₁ := by
                  funext r
                  by_cases hri₂ : r = i₂
                  · subst hri₂; simp [xp, xmid, Function.update_of_ne (Ne.symm hne)]
                  · by_cases hri₁ : r = i₁
                    · subst hri₁; simp [xp, xmid, Function.update_of_ne hri₂]
                    · simp [xp, xmid, Function.update_of_ne hri₂, Function.update_of_ne hri₁]
                have hxmid_upd : xmid = Function.update xmid i₁ q₁ := by
                  funext r
                  by_cases hri₂ : r = i₂
                  · subst hri₂; simp [xmid, Function.update_of_ne (Ne.symm hne)]
                  · by_cases hri₁ : r = i₁
                    · subst hri₁; simp [xmid, Function.update_of_ne hri₂]
                    · simp [xmid, Function.update_of_ne hri₂, Function.update_of_ne hri₁]
                rw [hxp_upd, hc₁ p₁ hp₁, hxmid_upd, hc₁ q₁ hq₁]
              have hlj₂ : l ≠ σnext i₂ := hj_star_eq ▸ hlj
              obtain ⟨c₂, hc₂⟩ := (isGoodOn_iff.mp (hgood_next i₂ hi₂ xmid hxmidV)).2 l hlj₂
              have h2 : h xmid l = h xq l := by
                have hxmid_upd : xmid = Function.update xmid i₂ p₂ := by
                  funext r
                  by_cases hri₂ : r = i₂
                  · subst hri₂; simp [xmid]
                  · simp [xmid, Function.update_of_ne hri₂]
                have hxq_upd : xq = Function.update xmid i₂ q₂ := by
                  funext r
                  by_cases hri₂ : r = i₂
                  · subst hri₂; simp [xq, xmid]
                  · simp [xq, xmid, Function.update_of_ne hri₂]
                rw [hxmid_upd, hc₂ p₂ hp₂, hxq_upd, hc₂ q₂ hq₂]
              exact h1.trans h2
          have hxp_xq : xp = xq := h.injective hh_eq
          have hpq₁ : p₁ = q₁ := by
            have := congrFun hxp_xq i₁
            simpa [xp, xq, Function.update_of_ne hne] using this
          have hpq₂ : p₂ = q₂ := by
            have := congrFun hxp_xq i₂
            simpa [xp, xq] using this
          exact Prod.ext hpq₁ hpq₂
        exact absurd (not_continuous_injective_prod_doubleArrow _ _ Φ hΦ_cont hΦ_inj) id
      exact ⟨Vnext, σnext, hVnext_sub_Vk.trans hVk_sub, hinj_next, hgood_next⟩
  obtain ⟨V, σ_fn, hV_sub, hσ_inj, hV_good⟩ := hrec m le_rfl
  have hσ_inj_all : Function.Injective σ_fn := fun i j heq ↦
    hσ_inj i.2 j.2 heq
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective σ_fn (Finite.injective_iff_bijective.mp hσ_inj_all)
  obtain ⟨x₀, hx₀V⟩ := V.nonempty
  let f : Fin m → DoubleArrow → DoubleArrow := fun j p ↦ h (Function.update x₀ j p) (σ j)
  have hf_decomp : ∀ x ∈ V.toSet, ∀ j, h x (σ j) = f j (x j) := by
    intro x hxV j
    have hstep_coord : ∀ k ≤ m,
        h (fun l ↦ if l.1 < k then (if l = j then x j else x₀ l) else x l) (σ j) = h x (σ j) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkm
        have hkm' : k < m := hkm
        let ik : Fin m := ⟨k, hkm'⟩
        by_cases hikj : ik = j
        · have heq_fn :
              (fun l : Fin m ↦ if l.1 < k + 1 then (if l = j then x j else x₀ l) else x l) =
              (fun l : Fin m ↦ if l.1 < k then (if l = j then x j else x₀ l) else x l) := by
            funext l
            by_cases hlk : l.1 < k
            · simp [hlk, Nat.lt_succ_of_lt hlk]
            · by_cases hlk1 : l.1 < k + 1
              · have hlik : l = ik := Fin.ext (by have := l.2; simp [ik]; omega)
                subst hlik
                simp [hikj]
              · simp [hlk, hlk1]
          rw [heq_fn]
          exact ih (Nat.le_of_succ_le hkm)
        · let y_prev : Fin m → DoubleArrow := fun l ↦
            if l.1 < k then (if l = j then x j else x₀ l) else x l
          have hy_prev_V : y_prev ∈ V.toSet := by
            intro l _
            simp only [y_prev]
            split_ifs with hlk hlj
            · subst hlj; exact hxV l trivial
            · exact hx₀V l trivial
            · exact hxV l trivial
          have hne_σ : σ j ≠ σ_fn ik := fun heq ↦
            hikj (σ.injective ((Equiv.ofBijective_apply _ _ ik).trans heq.symm))
          obtain ⟨c, hc⟩ := (isGoodOn_iff.mp (hV_good ik hkm' y_prev hy_prev_V)).2 (σ j) hne_σ
          have heq_cur :
              (fun l : Fin m ↦ if l.1 < k + 1 then (if l = j then x j else x₀ l) else x l) =
              Function.update y_prev ik (x₀ ik) := by
            funext l
            by_cases hlik : l = ik
            · subst hlik
              have hlt1 : ik.1 < k + 1 := by simp [ik]
              simp [y_prev, hikj, hlt1]
            · have hne_k : l.1 ≠ k := fun h ↦ hlik (Fin.ext h)
              simp only [Function.update_of_ne hlik, y_prev]
              by_cases hlk : l.1 < k
              · simp [hlk, Nat.lt_succ_of_lt hlk]
              · have hlk1 : ¬ l.1 < k + 1 := by omega
                simp [hlk, hlk1]
          have heq_prev : y_prev = Function.update y_prev ik (x ik) := by
            funext l
            by_cases hlik : l = ik
            · subst hlik
              have hnot_lt : ¬ (ik.1 < k) := by simp [ik]
              simp [y_prev, hnot_lt]
            · simp [Function.update_of_ne hlik]
          rw [heq_cur, hc (x₀ ik) (hx₀V ik trivial), ← hc (x ik) (hxV ik trivial), ← heq_prev]
          exact ih (Nat.le_of_succ_le hkm)
    have hfinal := hstep_coord m le_rfl
    have heq_m : (fun l : Fin m ↦ if l.1 < m then (if l = j then x j else x₀ l) else x l) =
        Function.update x₀ j (x j) := by
      funext l
      simp only [l.2, ↓reduceIte]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj]
    rw [heq_m] at hfinal
    exact hfinal.symm
  have hf_mono : ∀ j, StrictMonoOn (f j) (V j).toSet ∨ StrictAntiOn (f j) (V j).toSet := by
    intro j
    have hσj : σ j = σ_fn j := Equiv.ofBijective_apply _ _ j
    simpa only [f, hσj] using (isGoodOn_iff.mp (hV_good j j.2 x₀ hx₀V)).1
  have hf_cont : ∀ j, ContinuousOn (f j) (V j).toSet := fun j ↦
    ((continuous_apply (σ j)).comp h.continuous |>.comp (continuous_pi fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simpa using continuous_id'
      · simpa [Function.update_of_ne hlj] using continuous_const)).continuousOn
  obtain ⟨W, u, v, hu, huv, hv, hWV, hf_img⟩ :=
    shrink_to_clopenInterval_image h V σ f hf_cont hf_mono hf_decomp
  have hWj_sub : ∀ j, (W j).toSet ⊆ (V j).toSet := by
    obtain ⟨w₀, hw₀⟩ := W.nonempty
    intro j p hp
    have hupd : Function.update w₀ j p ∈ W.toSet := by
      intro l _
      by_cases hlj : l = j
      · subst hlj; simpa using hp
      · simpa [Function.update_of_ne hlj] using hw₀ l trivial
    simpa using hWV hupd j trivial
  refine ⟨fun j ↦ (W j).a, fun j ↦ (W j).b, fun j ↦ (W j).ha, fun j ↦ (W j).hab, fun j ↦ (W j).hb,
    u, v, hu, huv, hv, σ, f, hWV.trans hV_sub,
    fun j ↦ (hf_cont j).mono (hWj_sub j), fun j ↦ ⟨?_, ?_, ?_⟩,
    fun j ↦ (hf_mono j).elim (fun h1 ↦ Or.inl (h1.mono (hWj_sub j)))
      (fun h1 ↦ Or.inr (h1.mono (hWj_sub j))),
    fun x hx j ↦ hf_decomp x (hWV hx) j⟩
  · intro p hp
    rw [← hf_img j]
    exact ⟨p, hp, rfl⟩
  · exact ((hf_mono j).elim StrictMonoOn.injOn StrictAntiOn.injOn).mono (hWj_sub j)
  · rw [← hf_img j]
    exact Set.surjOn_image (f j) (W j).toSet


end Papers.arxiv_2208_00509

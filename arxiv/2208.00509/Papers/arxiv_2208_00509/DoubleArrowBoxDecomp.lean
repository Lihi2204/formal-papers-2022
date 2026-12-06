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
public import Papers.arxiv_2208_00509.DoubleArrowGoodBox
import Papers.arxiv_2208_00509.ClopenBoxHelpers

/-!
# Box Decomposition of Autohomeomorphisms of ${}^m\mathbb{A}$ (`Theorem 1.5` / `Theorem 2.6`)

This module proves `Theorem 1.5` / `Theorem 2.6` of `arXiv:2208.00509`: every autohomeomorphism
$h : {}^m\mathbb{A} \simeqₜ {}^m\mathbb{A}$ ($m \ge 1$) admits a pairwise disjoint sequence of
basic clopen boxes with dense union on each of which $h$ decomposes as a coordinate permutation
composed with a product of strictly monotone or strictly antitone homeomorphisms onto clopen
intervals.

## Main declarations

- `Papers.arxiv_2208_00509.theorem_2_6_autohomeo_decomposition`: global pairwise disjoint
  dense box decomposition for autohomeomorphisms of ${}^m\mathbb{A}$ (`Theorem 1.5` /
  `Theorem 2.6`).

## Source correspondence

- `main.tex` Section 1 (`lines 117–119`, `Theorem 1.5`) and Section 2 (`lines 199–228`,
  `Theorem 2.6`): `theorem_2_6_autohomeo_decomposition`.

## Formalization Notes

None (minor coordinate-index notation typos in `main.tex` lines 209–212, 223, 227 are noted in
`Papers/arxiv_2208_00509/README.md`).
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

/-- Difference of a clopen box against a list of clopen boxes as a pairwise disjoint list of
clopen boxes. -/
private noncomputable def diffBoxList {m : ℕ} :
    ClopenBox m → List (ClopenBox m) → List (ClopenBox m)
  | I, [] => [I]
  | I, K :: Ks => (diffBox I K).flatMap (fun L ↦ diffBoxList L Ks)

private lemma diffBoxList_mem_iff {m : ℕ} (I : ClopenBox m) (Ks : List (ClopenBox m))
    (x : Fin m → DoubleArrow) :
    (∃ L ∈ diffBoxList I Ks, x ∈ L.toSet) ↔ x ∈ I.toSet ∧ ∀ K ∈ Ks, x ∉ K.toSet := by
  induction Ks generalizing I with
  | nil => simp [diffBoxList]
  | cons K Ks ih =>
    simp only [diffBoxList, List.mem_flatMap, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨M, ⟨L, hL, hM⟩, hxM⟩
      have h1 := (ih L).mp ⟨M, hM, hxM⟩
      have h2 := (diffBox_mem_iff I K x).mp ⟨L, hL, h1.1⟩
      exact ⟨h2.1, h2.2, h1.2⟩
    · rintro ⟨hxI, hxK, hxKs⟩
      obtain ⟨L, hL, hxL⟩ := (diffBox_mem_iff I K x).mpr ⟨hxI, hxK⟩
      obtain ⟨M, hM, hxM⟩ := (ih L).mpr ⟨hxL, hxKs⟩
      exact ⟨M, ⟨L, hL, hM⟩, hxM⟩

private lemma diffBoxList_pw {m : ℕ} (I : ClopenBox m) (Ks : List (ClopenBox m)) :
    (diffBoxList I Ks).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) := by
  induction Ks generalizing I with
  | nil => simp [diffBoxList]
  | cons K Ks ih =>
    simp only [diffBoxList]
    rw [List.pairwise_flatMap]
    refine ⟨fun L _ ↦ ih L, ?_⟩
    exact (diffBox_pairwise_disjoint I K).imp fun {L₁ L₂} hdisj M₁ hM₁ M₂ hM₂ ↦ by
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hx₁ hx₂
      exact hdisj ((diffBoxList_mem_iff L₁ Ks x).mp ⟨M₁, hM₁, hx₁⟩).1
        ((diffBoxList_mem_iff L₂ Ks x).mp ⟨M₂, hM₂, hx₂⟩).1

private noncomputable def stableList {m : ℕ} {α : Type*} (hm : 1 ≤ m)
    (box₀ : ClopenBox m) (shrinkSub : ClopenBox m → ClopenBox m → ClopenBox m)
    (enumRB : ℕ → α) (rawOpt : α → Option (ClopenBox m)) : ℕ → List (ClopenBox m)
  | 0 => [box₀]
  | n + 1 =>
    let prev := stableList hm box₀ shrinkSub enumRB rawOpt n
    let base := match prev.reverse with
      | [] => []
      | K :: Ks => Ks.reverse ++ [(splitBox hm K).1, (splitBox hm K).2]
    match rawOpt (enumRB n) with
    | none => base
    | some I => base ++ (diffBoxList I base).map (shrinkSub I)

/-- `Theorem 1.5` / `Theorem 2.7` (`main.tex` lines 117–119, 199–228): every autohomeomorphism
$h : {}^m\mathbb{A} \simeqₜ {}^m\mathbb{A}$ ($m \ge 1$, tacit positive power since `main.tex`
writes $h^0 \times \cdots \times h^{m-1}$, $a \in {}^{m-1}\mathbb{A}$, and $\sigma = \sigma_{m-1}$)
admits a pairwise disjoint sequence of basic clopen boxes $U_n = \prod_{j \in m} I_n^j$
($n \in \mathbb{N}$) such that $\bigcup_{n \in \mathbb{N}} U_n$ is dense in ${}^m\mathbb{A}$ and
on each $U_n$, $h$ acts as a coordinate permutation composed with a product of strictly monotone or
strictly antitone homeomorphisms $g_n^j : I_n^j \simeqₜ J_n^j$ onto clopen intervals. -/
theorem theorem_2_6_autohomeo_decomposition {m : ℕ} (hm : 1 ≤ m)
    (h : (Fin m → DoubleArrow) ≃ₜ (Fin m → DoubleArrow)) :
    ∃ (a b : ℕ → Fin m → ℝ)
      (ha : ∀ n j, 0 ≤ a n j) (hab : ∀ n j, a n j < b n j) (hb : ∀ n j, b n j ≤ 1)
      (u v : ℕ → Fin m → ℝ)
      (hu : ∀ n j, 0 ≤ u n j) (huv : ∀ n j, u n j < v n j) (hv : ∀ n j, v n j ≤ 1)
      (σ : ℕ → Equiv.Perm (Fin m))
      (g : ∀ n j,
        DoubleArrow.clopenInterval (a n j) (b n j) (ha n j) (hab n j) (hb n j) ≃ₜ
        DoubleArrow.clopenInterval (u n j) (v n j) (hu n j) (huv n j) (hv n j)),
      Pairwise (fun i k ↦ Disjoint
        (Set.pi Set.univ fun j ↦
          DoubleArrow.clopenInterval (a i j) (b i j) (ha i j) (hab i j) (hb i j))
        (Set.pi Set.univ fun j ↦
          DoubleArrow.clopenInterval (a k j) (b k j) (ha k j) (hab k j) (hb k j))) ∧
      Dense (⋃ n, Set.pi Set.univ fun j ↦
        DoubleArrow.clopenInterval (a n j) (b n j) (ha n j) (hab n j) (hb n j)) ∧
      (∀ n j, StrictMono (g n j) ∨ StrictAnti (g n j)) ∧
      (∀ n, ∀ x (hx : x ∈ Set.pi Set.univ (fun j ↦
          DoubleArrow.clopenInterval (a n j) (b n j) (ha n j) (hab n j) (hb n j))),
        ∀ j, h x (σ n j) = (g n j ⟨x j, hx j trivial⟩ : DoubleArrow)) := by
  classical
  let IsDecompBox : ClopenBox m → Prop := fun B ↦
    ∃ (σ : Equiv.Perm (Fin m)) (f : Fin m → DoubleArrow → DoubleArrow),
      (∀ j, ContinuousOn (f j) (B j).toSet) ∧
      (∀ j, StrictMonoOn (f j) (B j).toSet ∨ StrictAntiOn (f j) (B j).toSet) ∧
      (∀ x ∈ B.toSet, ∀ j, h x (σ j) = f j (x j))
  let IsGoodBox : ClopenBox m → Prop := fun B ↦
    ∃ (u v : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j < v j) (hv : ∀ j, v j ≤ 1)
      (σ : Equiv.Perm (Fin m)) (f : Fin m → DoubleArrow → DoubleArrow),
      (∀ j, ContinuousOn (f j) (B j).toSet) ∧
      (∀ j, Set.BijOn (f j) (B j).toSet
        (DoubleArrow.clopenInterval (u j) (v j) (hu j) (huv j) (hv j))) ∧
      (∀ j, StrictMonoOn (f j) (B j).toSet ∨ StrictAntiOn (f j) (B j).toSet) ∧
      (∀ x ∈ B.toSet, ∀ j, h x (σ j) = f j (x j))
  have isGoodBox_decomp : ∀ {B : ClopenBox m}, IsGoodBox B → IsDecompBox B := by
    rintro B ⟨_, _, _, _, _, σ, f, hf_cont, _, hf_mono, hf_decomp⟩
    exact ⟨σ, f, hf_cont, hf_mono, hf_decomp⟩
  have isGoodBox_sub : ∀ {K B : ClopenBox m}, B.toSet ⊆ K.toSet → IsGoodBox K → IsGoodBox B := by
    rintro K B hBK ⟨u, v, hu, huv, hv, σ, f, hf_cont, hf_bij, hf_mono, hf_decomp⟩
    have hsub_j : ∀ j, (B j).toSet ⊆ (K j).toSet := by
      intro j p hp
      obtain ⟨x₀, hx₀B⟩ := B.nonempty
      have hupd : Function.update x₀ j p ∈ B.toSet := by
        intro l _
        by_cases hlj : l = j
        · subst hlj; simpa using hp
        · simpa [Function.update_of_ne hlj] using hx₀B l trivial
      simpa using hBK hupd j trivial
    have himg_clopen : ∀ j, IsClopen (f j '' (B j).toSet) := by
      intro j
      let I_K := (K j).toSet
      let I_U := DoubleArrow.clopenInterval (u j) (v j) (hu j) (huv j) (hv j)
      let g_j : I_K → I_U := fun z ↦ ⟨f j z.1, (hf_bij j).mapsTo z.2⟩
      have hg_cont : Continuous g_j :=
        ((hf_cont j).domRestrict).codRestrict (fun z ↦ (hf_bij j).mapsTo z.2)
      have hg_bij : Function.Bijective g_j :=
        ⟨fun a b hab ↦ Subtype.ext ((hf_bij j).injOn a.2 b.2 (congrArg Subtype.val hab)),
         fun w ↦ let ⟨z, hzK, hzw⟩ := (hf_bij j).surjOn w.2; ⟨⟨z, hzK⟩, Subtype.ext hzw⟩⟩
      have : CompactSpace I_K := isCompact_iff_compactSpace.mp (K j).isClopen.1.isCompact
      let homeo_j : I_K ≃ₜ I_U :=
        Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g_j hg_bij) hg_cont
      have hsub_open : IsOpen ((Subtype.val : I_K → DoubleArrow) ⁻¹' (B j).toSet) :=
        (B j).isClopen.2.preimage continuous_subtype_val
      have hsub_closed : IsClosed ((Subtype.val : I_K → DoubleArrow) ⁻¹' (B j).toSet) :=
        (B j).isClopen.1.preimage continuous_subtype_val
      have himg_eq : f j '' (B j).toSet =
          (Subtype.val : I_U → DoubleArrow) '' (homeo_j ''
            ((Subtype.val : I_K → DoubleArrow) ⁻¹' (B j).toSet)) := by
        ext y
        constructor
        · rintro ⟨z, hzB, rfl⟩
          exact ⟨homeo_j ⟨z, hsub_j j hzB⟩, ⟨⟨z, hsub_j j hzB⟩, hzB, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨⟨z, _⟩, hzB, rfl⟩, rfl⟩
          exact ⟨z, hzB, rfl⟩
      rw [himg_eq]
      have hIU_clopen : IsClopen I_U := DoubleArrow.isClopen_clopenInterval (hu j) (huv j) (hv j)
      exact ⟨hIU_clopen.1.isClosedMap_subtype_val _ (homeo_j.isClosed_image.mpr hsub_closed),
        hIU_clopen.2.isOpenMap_subtype_val _ (homeo_j.isOpen_image.mpr hsub_open)⟩
    have himg_conv : ∀ j, ∀ y₁ ∈ f j '' (B j).toSet, ∀ y₂ ∈ f j '' (B j).toSet,
        ∀ y, y₁ < y → y < y₂ → y ∈ f j '' (B j).toSet := by
      rintro j _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ y hy1 hy2
      have hyIU : y ∈ DoubleArrow.clopenInterval (u j) (v j) (hu j) (huv j) (hv j) :=
        ⟨le_trans ((hf_bij j).mapsTo (hsub_j j hz₁)).1 hy1.le,
         le_trans hy2.le ((hf_bij j).mapsTo (hsub_j j hz₂)).2⟩
      obtain ⟨z, hzK, rfl⟩ := (hf_bij j).surjOn hyIU
      refine ⟨z, ?_, rfl⟩
      rcases hf_mono j with hm | ha
      · have hz1 : z₁ < z := by
          rcases lt_trichotomy z₁ z with h | rfl | h
          · exact h
          · exact absurd rfl hy1.ne
          · exfalso; exact lt_asymm hy1 (hm hzK (hsub_j j hz₁) h)
        have hz2 : z < z₂ := by
          rcases lt_trichotomy z z₂ with h | rfl | h
          · exact h
          · exact absurd rfl hy2.ne
          · exfalso; exact lt_asymm hy2 (hm (hsub_j j hz₂) hzK h)
        exact ⟨le_trans hz₁.1 hz1.le, le_trans hz2.le hz₂.2⟩
      · have hz2 : z₂ < z := by
          rcases lt_trichotomy z₂ z with h | rfl | h
          · exact h
          · exact absurd rfl hy2.ne
          · exfalso; exact lt_asymm hy2 (ha hzK (hsub_j j hz₂) h)
        have hz1 : z < z₁ := by
          rcases lt_trichotomy z z₁ with h | rfl | h
          · exact h
          · exact absurd rfl hy1.ne
          · exfalso; exact lt_asymm hy1 (ha (hsub_j j hz₁) hzK h)
        exact ⟨le_trans hz₂.1 hz2.le, le_trans hz1.le hz₁.2⟩
    have hex_uv : ∀ j, ∃ (u' v' : ℝ) (hu' : 0 ≤ u') (huv' : u' < v') (hv' : v' ≤ 1),
        f j '' (B j).toSet = DoubleArrow.clopenInterval u' v' hu' huv' hv' := fun j ↦
      clopen_ordConnected_eq_clopenInterval (himg_clopen j) ((B j).nonempty.image (f j))
        (himg_conv j)
    choose u' v' hu' huv' hv' hf_img' using hex_uv
    refine ⟨u', v', hu', huv', hv', σ, f, fun j ↦ (hf_cont j).mono (hsub_j j),
      fun j ↦ ?_, fun j ↦ (hf_mono j).elim (fun h1 ↦ Or.inl (h1.mono (hsub_j j)))
        (fun h1 ↦ Or.inr (h1.mono (hsub_j j))),
      fun x hxB j ↦ hf_decomp x (hBK hxB) j⟩
    exact ⟨fun p hp ↦ by rw [← hf_img' j]; exact ⟨p, hp, rfl⟩,
      ((hf_mono j).elim StrictMonoOn.injOn StrictAntiOn.injOn).mono (hsub_j j),
      by rw [← hf_img' j]; exact Set.surjOn_image (f j) (B j).toSet⟩
  have isGoodBox_shrink : ∀ {B C : ClopenBox m}, C.toSet ⊆ B.toSet → IsDecompBox B →
      ∃ C' : ClopenBox m, C'.toSet ⊆ C.toSet ∧ IsGoodBox C' := by
    rintro B C hCB ⟨σ, f, hf_cont, hf_mono, hf_decomp⟩
    have hsub_j : ∀ j, (C j).toSet ⊆ (B j).toSet := by
      intro j p hp
      obtain ⟨x₀, hx₀C⟩ := C.nonempty
      have hupd : Function.update x₀ j p ∈ C.toSet := by
        intro l _
        by_cases hlj : l = j
        · subst hlj; simpa using hp
        · simpa [Function.update_of_ne hlj] using hx₀C l trivial
      simpa using hCB hupd j trivial
    have hf_contC : ∀ j, ContinuousOn (f j) (C j).toSet :=
      fun j ↦ (hf_cont j).mono (hsub_j j)
    have hf_monoC : ∀ j, StrictMonoOn (f j) (C j).toSet ∨ StrictAntiOn (f j) (C j).toSet :=
      fun j ↦ (hf_mono j).elim (fun h1 ↦ Or.inl (h1.mono (hsub_j j)))
        (fun h1 ↦ Or.inr (h1.mono (hsub_j j)))
    have hf_decompC : ∀ x ∈ C.toSet, ∀ j, h x (σ j) = f j (x j) :=
      fun x hxC j ↦ hf_decomp x (hCB hxC) j
    obtain ⟨C', u', v', hu', huv', hv', hC'C, hf_img'⟩ :=
      shrink_to_clopenInterval_image h C σ f hf_contC hf_monoC hf_decompC
    have hsub'_j : ∀ j, (C' j).toSet ⊆ (C j).toSet := by
      intro j p hp
      obtain ⟨x₀, hx₀C'⟩ := C'.nonempty
      have hupd : Function.update x₀ j p ∈ C'.toSet := by
        intro l _
        by_cases hlj : l = j
        · subst hlj; simpa using hp
        · simpa [Function.update_of_ne hlj] using hx₀C' l trivial
      simpa using hC'C hupd j trivial
    have hcont' : ∀ j, ContinuousOn (f j) (C' j).toSet :=
      fun j ↦ (hf_contC j).mono (hsub'_j j)
    have hinj' : ∀ j, Set.InjOn (f j) (C' j).toSet :=
      fun j ↦ ((hf_monoC j).elim StrictMonoOn.injOn StrictAntiOn.injOn).mono (hsub'_j j)
    have hmono' : ∀ j, StrictMonoOn (f j) (C' j).toSet ∨ StrictAntiOn (f j) (C' j).toSet :=
      fun j ↦ (hf_monoC j).elim (fun h1 ↦ Or.inl (h1.mono (hsub'_j j)))
        (fun h1 ↦ Or.inr (h1.mono (hsub'_j j)))
    have hbij' : ∀ j, Set.BijOn (f j) (C' j).toSet
        (DoubleArrow.clopenInterval (u' j) (v' j) (hu' j) (huv' j) (hv' j)) := fun j ↦
      ⟨fun p hp ↦ by rw [← hf_img' j]; exact ⟨p, hp, rfl⟩,
       hinj' j,
       by rw [← hf_img' j]; exact Set.surjOn_image (f j) (C' j).toSet⟩
    exact ⟨C', hC'C, u', v', hu', huv', hv', σ, f, hcont', hbij', hmono',
      fun x hxC' j ↦ hf_decompC x (hC'C hxC') j⟩
  let shrinkSub : ClopenBox m → ClopenBox m → ClopenBox m := fun B C ↦
    if hcond : C.toSet ⊆ B.toSet ∧ IsDecompBox B then
      (isGoodBox_shrink hcond.1 hcond.2).choose
    else C
  have hshrinkSub_sub : ∀ {B C : ClopenBox m}, C.toSet ⊆ B.toSet → IsDecompBox B →
      (shrinkSub B C).toSet ⊆ C.toSet := by
    intro B C hCB hB
    dsimp only [shrinkSub]
    split_ifs with hcond
    · exact (isGoodBox_shrink hCB hB).choose_spec.1
    · exact absurd ⟨hCB, hB⟩ hcond
  have hshrinkSub_good : ∀ {B C : ClopenBox m}, C.toSet ⊆ B.toSet → IsDecompBox B →
      IsGoodBox (shrinkSub B C) := by
    intro B C hCB hB
    dsimp only [shrinkSub]
    split_ifs with hcond
    · exact (isGoodBox_shrink hCB hB).choose_spec.2
    · exact absurd ⟨hCB, hB⟩ hcond
  let RatBox := {qr : Fin m → ℚ × ℚ // ∀ j, (0 : ℝ) ≤ (qr j).1 ∧
    ((qr j).1 : ℝ) < (qr j).2 ∧ ((qr j).2 : ℝ) ≤ 1}
  have : Nonempty RatBox :=
    ⟨⟨fun _ ↦ ((0 : ℚ), (1 : ℚ)), fun _ ↦ ⟨by simp, by norm_num, by simp⟩⟩⟩
  have : Countable RatBox := Subtype.countable
  obtain ⟨enumRB, henumRB⟩ := exists_surjective_nat RatBox
  let toBox : RatBox → ClopenBox m := fun rb j ↦
    ⟨(rb.1 j).1, (rb.1 j).2, (rb.2 j).1, (rb.2 j).2.1, (rb.2 j).2.2⟩
  let rawOpt : RatBox → Option (ClopenBox m) := fun rb ↦
    if _ : IsDecompBox (toBox rb) then some (toBox rb) else none
  obtain ⟨a₀', b₀', ha₀', hab₀', hb₀', u₀, v₀, hu₀, huv₀, hv₀, σ₀, f₀, _,
    hcont₀, hbij₀, hmono₀, hdecomp₀⟩ :=
    claim_2_6_good_on_box h (fun _ ↦ le_rfl) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
  let box₀ : ClopenBox m := fun j ↦ ⟨a₀' j, b₀' j, ha₀' j, hab₀' j, hb₀' j⟩
  have hgood₀ : IsGoodBox box₀ :=
    ⟨u₀, v₀, hu₀, huv₀, hv₀, σ₀, f₀, hcont₀, hbij₀, hmono₀, hdecomp₀⟩
  let stList := stableList hm box₀ shrinkSub enumRB rawOpt
  have hstList_succ : ∀ (n : ℕ) (K : ClopenBox m) (Ks : List (ClopenBox m)),
      (stList n).reverse = K :: Ks →
      stList (n + 1) =
        let base := Ks.reverse ++ [(splitBox hm K).1, (splitBox hm K).2]
        match rawOpt (enumRB n) with
        | none => base
        | some I => base ++ (diffBoxList I base).map (shrinkSub I) := by
    intro n K Ks hrev
    dsimp only [stList] at hrev ⊢
    rw [stableList, hrev]
  have hstable_props : ∀ n : ℕ, n + 1 ≤ (stList n).length ∧
      (stList n).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) ∧
      (∀ I ∈ stList n, IsGoodBox I) ∧
      (∀ I, rawOpt (enumRB n) = some I →
        ∃ J ∈ stList (n + 1), (I.toSet ∩ J.toSet).Nonempty) := by
    have hcore : ∀ n : ℕ, n + 1 ≤ (stList n).length ∧
        (stList n).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) ∧
        (∀ I ∈ stList n, IsGoodBox I) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by simp [stList, stableList], by simp [stList, stableList], ?_⟩
        intro I hI
        simp only [stList, stableList, List.mem_singleton] at hI
        subst hI
        exact hgood₀
      | succ n ih =>
        obtain ⟨hlen, hpw, hgood⟩ := ih
        cases hrev : (stList n).reverse with
        | nil =>
          have hlen0 : (stList n).length = 0 := by simpa using congrArg List.length hrev
          omega
        | cons K Ks =>
          have hprev_eq : stList n = Ks.reverse ++ [K] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hlen_prev : (stList n).length = Ks.length + 1 := by simp [hprev_eq]
          rw [hprev_eq] at hpw hgood
          have hKgood : IsGoodBox K := hgood K (by simp)
          have hsub1 : (splitBox hm K).1.toSet ⊆ K.toSet :=
            splitBox_union hm K ▸ Set.subset_union_left
          have hsub2 : (splitBox hm K).2.toSet ⊆ K.toSet :=
            splitBox_union hm K ▸ Set.subset_union_right
          set L₁ := (splitBox hm K).1
          set L₂ := (splitBox hm K).2
          set base := Ks.reverse ++ [L₁, L₂]
          have hbase_len : n + 2 ≤ base.length := by simp [base]; omega
          have hbase_pw : base.Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) := by
            obtain ⟨hpw_rev, _, hcross_K⟩ := List.pairwise_append.mp hpw
            refine List.pairwise_append.mpr ⟨hpw_rev, ?_, ?_⟩
            · refine List.pairwise_cons.mpr ⟨fun M hM ↦ ?_, List.pairwise_singleton _ _⟩
              simp only [List.mem_singleton] at hM
              subst hM
              exact splitBox_disjoint hm K
            · intro A hA B hB
              have hAK : Disjoint A.toSet K.toSet :=
                hcross_K A hA K (List.mem_singleton.mpr rfl)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
              rcases hB with rfl | rfl
              · exact hAK.mono_right hsub1
              · exact hAK.mono_right hsub2
          have hbase_good : ∀ M ∈ base, IsGoodBox M := by
            intro M hM
            simp only [base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
            rcases hM with hMKs | rfl | rfl
            · exact hgood M (List.mem_append_left _ hMKs)
            · exact isGoodBox_sub hsub1 hKgood
            · exact isGoodBox_sub hsub2 hKgood
          rw [hstList_succ n K Ks hrev]
          dsimp only
          cases hopt : rawOpt (enumRB n) with
          | none => exact ⟨hbase_len, hbase_pw, hbase_good⟩
          | some I =>
            have hIdecomp : IsDecompBox I := by
              simp only [rawOpt] at hopt
              split_ifs at hopt with hcond
              cases hopt
              exact hcond
            set extra := (diffBoxList I base).map (shrinkSub I)
            refine ⟨by simp; omega, ?_, ?_⟩
            · refine List.pairwise_append.mpr ⟨hbase_pw, ?_, ?_⟩
              · rw [List.pairwise_map]
                refine (diffBoxList_pw I base).imp ?_
                intro A B hAB
                by_cases hAI : A.toSet ⊆ I.toSet
                · by_cases hBI : B.toSet ⊆ I.toSet
                  · exact hAB.mono (hshrinkSub_sub hAI hIdecomp) (hshrinkSub_sub hBI hIdecomp)
                  · simp only [shrinkSub, hBI]
                    exact hAB.mono_left (hshrinkSub_sub hAI hIdecomp)
                · simp only [shrinkSub, hAI]
                  by_cases hBI : B.toSet ⊆ I.toSet
                  · exact hAB.mono_right (hshrinkSub_sub hBI hIdecomp)
                  · simp only [hBI]; exact hAB
              · intro A hA B' hB'
                obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
                have hBI : B.toSet ⊆ I.toSet := fun x hxB ↦
                  ((diffBoxList_mem_iff I base x).mp ⟨B, hB, hxB⟩).1
                have hdisj : Disjoint A.toSet B.toSet := by
                  rw [Set.disjoint_left]
                  intro x hxA hxB
                  exact ((diffBoxList_mem_iff I base x).mp ⟨B, hB, hxB⟩).2 A hA hxA
                exact hdisj.mono_right (hshrinkSub_sub hBI hIdecomp)
            · intro M hM
              rcases List.mem_append.mp hM with h1 | h2
              · exact hbase_good M h1
              · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp h2
                have hBI : B.toSet ⊆ I.toSet := fun x hxB ↦
                  ((diffBoxList_mem_iff I base x).mp ⟨B, hB, hxB⟩).1
                exact hshrinkSub_good hBI hIdecomp
    intro n
    obtain ⟨hlen, hpw, hgood⟩ := hcore n
    refine ⟨hlen, hpw, hgood, ?_⟩
    intro I hopt
    cases hrev : (stList n).reverse with
    | nil =>
      have hlen0 : (stList n).length = 0 := by simpa using congrArg List.length hrev
      omega
    | cons K Ks =>
      rw [hstList_succ n K Ks hrev]
      dsimp only
      rw [hopt]
      set base := Ks.reverse ++ [(splitBox hm K).1, (splitBox hm K).2]
      cases hdiff : diffBoxList I base with
      | nil =>
        obtain ⟨x, hxI⟩ := I.nonempty
        have hnot : ¬ (x ∈ I.toSet ∧ ∀ J ∈ base, x ∉ J.toSet) := by
          rw [← diffBoxList_mem_iff I base x, hdiff]
          simp
        push Not at hnot
        obtain ⟨J, hJ, hxJ⟩ := hnot hxI
        exact ⟨J, List.mem_append_left _ hJ, ⟨x, hxI, hxJ⟩⟩
      | cons L Ls =>
        have hLmem : L ∈ diffBoxList I base := by
          rw [hdiff]
          exact List.mem_cons_self
        have hLI : L.toSet ⊆ I.toSet := fun x hxL ↦
          ((diffBoxList_mem_iff I base x).mp ⟨L, hLmem, hxL⟩).1
        have hIdecomp : IsDecompBox I := by
          simp only [rawOpt] at hopt
          split_ifs at hopt with hcond
          cases hopt
          exact hcond
        obtain ⟨x, hxL'⟩ := (shrinkSub I L).nonempty
        have hxL : x ∈ L.toSet := hshrinkSub_sub hLI hIdecomp hxL'
        refine ⟨shrinkSub I L, List.mem_append_right _ (List.mem_map.mpr ⟨L, hLmem, rfl⟩),
          ⟨x, hLI hxL, hxL'⟩⟩
  have hstable_len_step : ∀ n : ℕ, (stList n).length ≤ (stList (n + 1)).length := by
    intro n
    have hlen_n := (hstable_props n).1
    cases hrev : (stList n).reverse with
    | nil =>
      have hlen0 : (stList n).length = 0 := by simpa using congrArg List.length hrev
      omega
    | cons K Ks =>
      have hprev_eq : stList n = Ks.reverse ++ [K] := by
        have := congrArg List.reverse hrev
        simpa using this
      rw [hstList_succ n K Ks hrev]
      dsimp only
      rw [hprev_eq]
      cases rawOpt (enumRB n) <;> simp
  have hstable_len_mono : ∀ {n k : ℕ}, n ≤ k → (stList n).length ≤ (stList k).length := by
    intro n k hnk
    induction hnk with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hstable_len_step m)
  have hstable_step : ∀ (n i : ℕ) (hi : i < (stList n).length - 1),
      (stList n)[i]'(by omega) =
      (stList (n + 1))[i]'(by have := hstable_len_step n; omega) := by
    intro n i hi
    cases hrev : (stList n).reverse with
    | nil =>
      have hlen0 : (stList n).length = 0 := by simpa using congrArg List.length hrev
      omega
    | cons K Ks =>
      have hprev_eq : stList n = Ks.reverse ++ [K] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hi_Ks : i < Ks.reverse.length := by
        rw [hprev_eq] at hi
        simp only [List.length_append, List.length_singleton] at hi
        omega
      set base := Ks.reverse ++ [(splitBox hm K).1, (splitBox hm K).2]
      have hbase_len : Ks.reverse.length + 2 = base.length := by
        dsimp only [base]
        rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
      have hbase_get : base[i]'(by omega) =
          (Ks.reverse ++ [K])[i]'(by
            simp only [List.length_append, List.length_singleton]; omega) := by
        simp only [base]
        rw [List.getElem_append_left hi_Ks, List.getElem_append_left hi_Ks]
      have hsucc := hstList_succ n K Ks hrev
      dsimp only at hsucc
      simp only [hprev_eq, hsucc]
      by_cases hnone : rawOpt (enumRB n) = none
      · simp only [hnone]
        exact hbase_get.symm
      · obtain ⟨I, hopt⟩ := Option.ne_none_iff_exists'.mp hnone
        simp only [hopt]
        have hi_base : i < base.length := by omega
        rw [List.getElem_append_left hi_base]
        exact hbase_get.symm
  have hstable_mono : ∀ (n k : ℕ) (hnk : n ≤ k) (i : ℕ) (hi : i < (stList n).length - 1),
      (stList n)[i]'(by omega) =
      (stList k)[i]'(by have := hstable_len_mono hnk; omega) := by
    intro n k hnk i hi
    induction hnk with
    | refl => rfl
    | @step m hnm ih => exact ih.trans (hstable_step m i (by have := hstable_len_mono hnm; omega))
  let box : ℕ → ClopenBox m := fun n ↦
    (stList (n + 1))[n]'(by have := (hstable_props (n + 1)).1; omega)
  have hbox_good : ∀ n : ℕ, IsGoodBox (box n) := fun n ↦
    (hstable_props (n + 1)).2.2.1 (box n) (List.getElem_mem _)
  choose u v hu huv hv σ f hf_cont hf_bij hf_mono hf_decomp using hbox_good
  let g : ∀ n j,
      DoubleArrow.clopenInterval (box n j).a (box n j).b (box n j).ha (box n j).hab
        (box n j).hb ≃ₜ
      DoubleArrow.clopenInterval (u n j) (v n j) (hu n j) (huv n j) (hv n j) :=
    fun n j ↦
      have : CompactSpace (DoubleArrow.clopenInterval (box n j).a (box n j).b
          (box n j).ha (box n j).hab (box n j).hb) :=
        isCompact_iff_compactSpace.mp
          (DoubleArrow.isClopen_clopenInterval _ _ _).1.isCompact
      Continuous.homeoOfEquivCompactToT2
        (f := (hf_bij n j).equiv (f n j))
        ((continuousOn_iff_continuous_domRestrict.mp (hf_cont n j)).codRestrict _)
  have hg_mono : ∀ n j, StrictMono (g n j) ∨ StrictAnti (g n j) := fun n j ↦ by
    rcases hf_mono n j with hsm | hsa
    · exact Or.inl fun x y hxy ↦ Subtype.coe_lt_coe.mp (hsm x.2 y.2 hxy)
    · exact Or.inr fun x y hxy ↦ Subtype.coe_lt_coe.mp (hsa x.2 y.2 hxy)
  have hg_decomp : ∀ n, ∀ x (hx : x ∈ Set.pi Set.univ (fun j ↦
      DoubleArrow.clopenInterval (box n j).a (box n j).b (box n j).ha (box n j).hab
        (box n j).hb)),
      ∀ j, h x (σ n j) = (g n j ⟨x j, hx j trivial⟩ : DoubleArrow) := fun n x hx j ↦
    hf_decomp n x hx j
  refine ⟨fun n j ↦ (box n j).a, fun n j ↦ (box n j).b,
    fun n j ↦ (box n j).ha, fun n j ↦ (box n j).hab, fun n j ↦ (box n j).hb,
    u, v, hu, huv, hv, σ, g, ?_, ?_, hg_mono, hg_decomp⟩
  · intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hpw := (hstable_props (j + 1)).2.1
    have hleni := (hstable_props (i + 1)).1
    have hlenj := (hstable_props (j + 1)).1
    have hbox_i : box i = (stList (j + 1))[i]'(by omega) :=
      hstable_mono (i + 1) (j + 1) (by omega) i (by omega)
    change Disjoint (box i).toSet (box j).toSet
    rw [hbox_i]
    exact (List.pairwise_iff_getElem.mp hpw) i j (by omega) (by omega) hlt
  · rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x₀, hx₀U⟩ := hUne
    obtain ⟨lo₀, hi₀, hlo₀, hlohi₀, hhi₀, _, hB₀U⟩ := exists_clopenBox_mem_subset hU hx₀U
    obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, _, _, _, _, _, σ₁, f₁, hsub₁, hcont₁, _, hmono₁, hdecomp₁⟩ :=
      claim_2_6_good_on_box h hlo₀ hlohi₀ hhi₀
    have hrat_j : ∀ j : Fin m, ∃ qr : ℚ × ℚ,
        ∃ (hq : (0 : ℝ) ≤ qr.1) (hqr : (qr.1 : ℝ) < qr.2) (hr : (qr.2 : ℝ) ≤ 1),
          DoubleArrow.clopenInterval qr.1 qr.2 hq hqr hr ⊆
            DoubleArrow.clopenInterval (a₁ j) (b₁ j) (ha₁ j) (hab₁ j) (hb₁ j) := fun j ↦
      let seg : ClopenSeg := ⟨a₁ j, b₁ j, ha₁ j, hab₁ j, hb₁ j⟩
      let ⟨q, r, hq, hqr, hr, hsub⟩ :=
        DoubleArrow.exists_rat_clopenInterval_subset seg.isClopen.2 seg.nonempty
      ⟨(q, r), hq, hqr, hr, hsub⟩
    choose qr hq hqr hr hsub_qr using hrat_j
    let rb : RatBox := ⟨qr, fun j ↦ ⟨hq j, hqr j, hr j⟩⟩
    have hsub_rb : (toBox rb).toSet ⊆ Set.pi Set.univ
        (fun j ↦ DoubleArrow.clopenInterval (a₁ j) (b₁ j) (ha₁ j) (hab₁ j) (hb₁ j)) :=
      fun x hx j _ ↦ hsub_qr j (hx j trivial)
    have hdecomp_rb : IsDecompBox (toBox rb) :=
      ⟨σ₁, f₁, fun j ↦ (hcont₁ j).mono (hsub_qr j),
       fun j ↦ (hmono₁ j).elim (fun h1 ↦ Or.inl (h1.mono (hsub_qr j)))
         (fun h1 ↦ Or.inr (h1.mono (hsub_qr j))),
       fun x hx j ↦ hdecomp₁ x (hsub_rb hx) j⟩
    obtain ⟨k, henum⟩ := henumRB rb
    have hopt : rawOpt (enumRB k) = some (toBox rb) := by
      dsimp only [rawOpt]
      rw [henum, dite_eq_left_of_eq_true (eq_true hdecomp_rb)]
    have hfreeze : ∀ (m idx : ℕ) (hidx : idx < (stList m).length - 1),
        (stList m)[idx]'(by omega) = box idx := by
      intro m idx hidx
      have hlen_idx := (hstable_props (idx + 1)).1
      let M := max m (idx + 1)
      have h1 := hstable_mono m M (le_max_left _ _) idx hidx
      have h2 := hstable_mono (idx + 1) M (le_max_right _ _) idx (by omega)
      exact h1.trans h2.symm
    by_contra hdisj_U
    rw [Set.not_nonempty_iff_eq_empty] at hdisj_U
    have hno_box : ∀ (n : ℕ) (w : Fin m → DoubleArrow), w ∈ (box n).toSet → w ∉ U := by
      intro n w hw hwU
      have : w ∈ U ∩ ⋃ idx, Set.pi Set.univ fun j ↦
          DoubleArrow.clopenInterval (box idx j).a (box idx j).b
            (box idx j).ha (box idx j).hab (box idx j).hb :=
        ⟨hwU, Set.mem_iUnion.mpr ⟨n, hw⟩⟩
      rw [hdisj_U] at this
      exact this
    obtain ⟨J, hJmem, z, hz_rb, hzJ⟩ := (hstable_props k).2.2.2 (toBox rb) hopt
    obtain ⟨idx₀, hidx₀_len, rfl⟩ := List.getElem_of_mem hJmem
    have hidx₀_last : idx₀ = (stList (k + 1)).length - 1 := by
      by_contra hne
      have hlt : idx₀ < (stList (k + 1)).length - 1 := by omega
      exact hno_box idx₀ z (hfreeze (k + 1) idx₀ hlt ▸ hzJ) (hB₀U (hsub₁ (hsub_rb hz_rb)))
    let L₀ := (stList (k + 1))[(stList (k + 1)).length - 1]'(by
      have := (hstable_props (k + 1)).1; omega)
    have hzL₀ : z ∈ L₀.toSet := by
      subst hidx₀_last
      exact hzJ
    let i₀ : Fin m := ⟨0, hm⟩
    let S₀ : Set DoubleArrow := (L₀ i₀).toSet ∩ ((toBox rb) i₀).toSet
    have hS₀_clopen : IsClopen S₀ := (L₀ i₀).isClopen.inter ((toBox rb) i₀).isClopen
    have hS₀_ne : S₀.Nonempty := ⟨z i₀, hzL₀ i₀ trivial, hz_rb i₀ trivial⟩
    have hS₀_conv : ∀ y₁ ∈ S₀, ∀ y₂ ∈ S₀, ∀ y, y₁ < y → y < y₂ → y ∈ S₀ := by
      intro y₁ hy₁ y₂ hy₂ y hy1 hy2
      exact ⟨⟨le_trans hy₁.1.1 hy1.le, le_trans hy2.le hy₂.1.2⟩,
        ⟨le_trans hy₁.2.1 hy1.le, le_trans hy2.le hy₂.2.2⟩⟩
    obtain ⟨a_s, b_s, ha_s, hab_s, hb_s, hS₀_eq⟩ :=
      clopen_ordConnected_eq_clopenInterval hS₀_clopen hS₀_ne hS₀_conv
    let p₁ : DoubleArrow := DoubleArrow.mkRight ⟨a_s, ha_s, hab_s.trans_le hb_s⟩
    let p₂ : DoubleArrow := DoubleArrow.mkLeft ⟨b_s, ha_s.trans_lt hab_s, hb_s⟩
    have hp₁_S₀ : p₁ ∈ S₀ := by
      rw [hS₀_eq]
      exact Set.left_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft ha_s hab_s hb_s).le
    have hp₂_S₀ : p₂ ∈ S₀ := by
      rw [hS₀_eq]
      exact Set.right_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft ha_s hab_s hb_s).le
    let z₁ : Fin m → DoubleArrow := Function.update z i₀ p₁
    let z₂ : Fin m → DoubleArrow := Function.update z i₀ p₂
    have hz₁_rb : z₁ ∈ (toBox rb).toSet := by
      intro j _
      by_cases hji : j = i₀
      · subst hji; simpa [z₁] using hp₁_S₀.2
      · simpa [z₁, Function.update_of_ne hji] using hz_rb j trivial
    have hz₂_rb : z₂ ∈ (toBox rb).toSet := by
      intro j _
      by_cases hji : j = i₀
      · subst hji; simpa [z₂] using hp₂_S₀.2
      · simpa [z₂, Function.update_of_ne hji] using hz_rb j trivial
    have hz₁_U : z₁ ∈ U := hB₀U (hsub₁ (hsub_rb hz₁_rb))
    have hz₂_U : z₂ ∈ U := hB₀U (hsub₁ (hsub_rb hz₂_rb))
    have hz₁_L₀ : z₁ ∈ L₀.toSet := by
      intro j _
      by_cases hji : j = i₀
      · subst hji; simpa [z₁] using hp₁_S₀.1
      · simpa [z₁, Function.update_of_ne hji] using hzL₀ j trivial
    have hz₂_L₀ : z₂ ∈ L₀.toSet := by
      intro j _
      by_cases hji : j = i₀
      · subst hji; simpa [z₂] using hp₂_S₀.1
      · simpa [z₂, Function.update_of_ne hji] using hzL₀ j trivial
    have hlast_prop : ∀ d : ℕ,
        let L := (stList (k + 1 + d))[(stList (k + 1 + d)).length - 1]'(by
          have := (hstable_props (k + 1 + d)).1; omega)
        z₁ ∈ L.toSet ∧ z₂ ∈ L.toSet ∧
        ((L i₀).b - (L i₀).a) * (2 : ℝ) ^ d ≤ (L₀ i₀).b - (L₀ i₀).a := by
      intro d
      induction d with
      | zero =>
        dsimp only
        exact ⟨hz₁_L₀, hz₂_L₀, by simp [L₀]⟩
      | succ d ihd =>
        dsimp only at ihd ⊢
        obtain ⟨hz₁L, hz₂L, hdiamL⟩ := ihd
        set s := k + 1 + d
        have hlen_s := (hstable_props s).1
        have hlen_s1 := (hstable_props (s + 1)).1
        have hs1 : s + 1 = k + 1 + (d + 1) := by omega
        cases hrev : (stList s).reverse with
        | nil =>
          have hlen0 : (stList s).length = 0 := by simpa using congrArg List.length hrev
          omega
        | cons K Ks =>
          have hprev_eq : stList s = Ks.reverse ++ [K] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hlast_s : (stList s)[(stList s).length - 1]'(by omega) = K := by
            simp only [hprev_eq, List.length_append, List.length_singleton, Nat.add_sub_cancel,
              List.getElem_append_right (le_rfl), Nat.sub_self, List.getElem_singleton]
          rw [hlast_s] at hz₁L hz₂L hdiamL
          have hsucc := hstList_succ s K Ks hrev
          dsimp only at hsucc
          have hidx_L1 : Ks.reverse.length < (stList (s + 1)).length - 1 := by
            rw [hsucc]
            cases rawOpt (enumRB s) <;> simp
          have hL1_at : (stList (s + 1))[Ks.reverse.length]'(by omega) = (splitBox hm K).1 := by
            cases hopt1 : rawOpt (enumRB s)
            · simp only [hsucc, hopt1]
              simp [List.getElem_append_right]
            · simp only [hsucc, hopt1]
              simp [List.getElem_append_right]
          have hnot_L1 : ∀ w, w ∈ (splitBox hm K).1.toSet → w ∉ U := by
            intro w hw hwU
            have hbox_eq : (splitBox hm K).1 = box Ks.reverse.length :=
              hL1_at.symm.trans (hfreeze (s + 1) Ks.reverse.length hidx_L1)
            exact hno_box Ks.reverse.length w (hbox_eq ▸ hw) hwU
          have hz₁_L2 : z₁ ∈ (splitBox hm K).2.toSet := by
            rw [← splitBox_union hm K] at hz₁L
            exact hz₁L.resolve_left (fun h1 ↦ hnot_L1 z₁ h1 hz₁_U)
          have hz₂_L2 : z₂ ∈ (splitBox hm K).2.toSet := by
            rw [← splitBox_union hm K] at hz₂L
            exact hz₂L.resolve_left (fun h1 ↦ hnot_L1 z₂ h1 hz₂_U)
          have hw_L2 : (((splitBox hm K).2 i₀).b - ((splitBox hm K).2 i₀).a) * 2 =
              (K i₀).b - (K i₀).a := by
            simp only [i₀, splitBox_snd_apply, splitSeg_snd_a, splitSeg_snd_b]
            ring
          cases hopt_s : rawOpt (enumRB s) with
          | none =>
            have hlast_s1 : (stList (k + 1 + (d + 1)))[(stList (k + 1 + (d + 1))).length - 1]'(by
                have := (hstable_props (k + 1 + (d + 1))).1; omega) = (splitBox hm K).2 := by
              simp only [← hs1, hsucc, hopt_s, List.length_append, List.length_cons,
                List.length_nil]
              simp [List.getElem_append_right]
            rw [hlast_s1]
            refine ⟨hz₁_L2, hz₂_L2, ?_⟩
            calc (((splitBox hm K).2 i₀).b - ((splitBox hm K).2 i₀).a) * (2 : ℝ) ^ (d + 1)
                = ((((splitBox hm K).2 i₀).b - ((splitBox hm K).2 i₀).a) * 2) * (2 : ℝ) ^ d := by
                    rw [pow_succ']; ring
              _ = ((K i₀).b - (K i₀).a) * (2 : ℝ) ^ d := by rw [hw_L2]
              _ ≤ (L₀ i₀).b - (L₀ i₀).a := hdiamL
          | some I =>
            set extra := (diffBoxList I (Ks.reverse ++ [(splitBox hm K).1, (splitBox hm K).2])).map
              (shrinkSub I)
            cases hextra : extra with
            | nil =>
              have hlast_s1 : (stList (k + 1 + (d + 1)))[(stList (k + 1 + (d + 1))).length - 1]'(by
                  have := (hstable_props (k + 1 + (d + 1))).1; omega) = (splitBox hm K).2 := by
                simp only [← hs1, hsucc, hopt_s]
                change ((Ks.reverse ++ [(splitBox hm K).1, (splitBox hm K).2]) ++ extra)[_]'_ = _
                simp [hextra, List.getElem_append_right]
              rw [hlast_s1]
              refine ⟨hz₁_L2, hz₂_L2, ?_⟩
              calc (((splitBox hm K).2 i₀).b - ((splitBox hm K).2 i₀).a) * (2 : ℝ) ^ (d + 1)
                  = ((((splitBox hm K).2 i₀).b - ((splitBox hm K).2 i₀).a) * 2) * (2 : ℝ) ^ d := by
                      rw [pow_succ']; ring
                _ = ((K i₀).b - (K i₀).a) * (2 : ℝ) ^ d := by rw [hw_L2]
                _ ≤ (L₀ i₀).b - (L₀ i₀).a := hdiamL
            | cons E Es =>
              exfalso
              have hidx_L2 : Ks.reverse.length + 1 < (stList (s + 1)).length - 1 := by
                simp only [hsucc, hopt_s]
                change Ks.reverse.length + 1 <
                  ((Ks.reverse ++ [(splitBox hm K).1, (splitBox hm K).2]) ++ extra).length - 1
                simp [hextra]
              have hL2_at : (stList (s + 1))[Ks.reverse.length + 1]'(by omega) =
                  (splitBox hm K).2 := by
                simp only [hsucc, hopt_s]
                change ((Ks.reverse ++ [(splitBox hm K).1, (splitBox hm K).2]) ++ extra)[_]'_ = _
                simp [hextra, List.getElem_append_right]
              have hbox_eq : (splitBox hm K).2 = box (Ks.reverse.length + 1) :=
                hL2_at.symm.trans (hfreeze (s + 1) (Ks.reverse.length + 1) hidx_L2)
              exact hno_box (Ks.reverse.length + 1) z₁ (hbox_eq ▸ hz₁_L2) hz₁_U
    have hba_pos : 0 < b_s - a_s := sub_pos.mpr hab_s
    obtain ⟨d, hd⟩ := exists_nat_gt (((L₀ i₀).b - (L₀ i₀).a) / (b_s - a_s))
    obtain ⟨hz₁Ld, hz₂Ld, hdiamLd⟩ := hlast_prop d
    set Ld := (stList (k + 1 + d))[(stList (k + 1 + d)).length - 1]'(by
      have := (hstable_props (k + 1 + d)).1; omega)
    have h1 : (Ld i₀).a ≤ a_s := by
      have hm1 := hz₁Ld i₀ trivial
      simp only [z₁, Function.update_self, p₁] at hm1
      rcases DoubleArrow.le_iff.mp hm1.1 with hlt | ⟨heq, _⟩
      · exact (show (Ld i₀).a < a_s from hlt).le
      · exact (congrArg Subtype.val heq).le
    have h2 : b_s ≤ (Ld i₀).b := by
      have hm2 := hz₂Ld i₀ trivial
      simp only [z₂, Function.update_self, p₂] at hm2
      rcases DoubleArrow.le_iff.mp hm2.2 with hlt | ⟨heq, _⟩
      · exact (show b_s < (Ld i₀).b from hlt).le
      · exact (congrArg Subtype.val heq).le
    have hwidth : b_s - a_s ≤ (Ld i₀).b - (Ld i₀).a := by linarith
    have h2d_gt : ((L₀ i₀).b - (L₀ i₀).a) / (b_s - a_s) < (2 : ℝ) ^ d := by
      have hd_lt : (d : ℝ) < (2 : ℝ) ^ d := by
        have : d < 2 ^ d := Nat.lt_two_pow_self
        exact_mod_cast this
      exact hd.trans hd_lt
    have hmul : ((L₀ i₀).b - (L₀ i₀).a) < (b_s - a_s) * (2 : ℝ) ^ d := by
      rw [div_lt_iff₀ hba_pos] at h2d_gt
      linarith
    have hmul2 : (b_s - a_s) * (2 : ℝ) ^ d ≤ ((Ld i₀).b - (Ld i₀).a) * (2 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hwidth (by positivity)
    linarith

end Papers.arxiv_2208_00509

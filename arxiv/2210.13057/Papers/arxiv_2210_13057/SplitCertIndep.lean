module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.SplitCert

/-!
# Section 3.1: Split-Graph Non-Independent Bottom NO-Certificate Extractor

This module implements the third `O(scan(n))` external-memory NO-certificate extractor of
Section 3.1 (`emSplitNoCertNonIndep`): given a PEO-ordered, degree-non-decreasing relabeled graph
`H` whose top `ω(H)` vertices form a clique and whose bottom `n - ω(H)` vertices contain a last
edge `(i, j)` (`i < j < n - ω(H)`), it extracts an explicit induced `2K_2` `(i, j, y, z)` in
`≤ 35 * scanIO B n` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

private abbrev NonIndepIn (W : ℕ) :=
  Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W

private abbrev NonIndepMid (W : ℕ) :=
  (Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W) ×
    (Fin W × Fin W × Fin W × Fin W)

private def emNoIndepPre {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (NonIndepIn W) (NonIndepMid W) :=
  let ex := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let gen := emGenerate (W := W) (M := M) (B := B) (by omega) (rangeGenStep (W := W))
  let tsDiff := emTwoStream (W := W) (M := M) (B := B) hF (dynFindDiffSkipStep (W := W))
  let s1 : EMProg W M B (NonIndepIn W) (NonIndepIn W) :=
    (EMProg.pure fun inp =>
        let (_, _, n, k, _, _, b4, _, _, _, _) := inp
        (inp, (b4, k, finOfNat W (n.val - k.val)))).comp
      ((gen.first (NonIndepIn W)).comp (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B (NonIndepIn W) (NonIndepIn W × Fin W) :=
    (EMProg.pure fun inp =>
        let (pH, eH, _, _, _, j, _, b5, _, _, _) := inp
        (inp, (pH, eH, j, b5))).comp (ex.first (NonIndepIn W))
  let s3 : EMProg W M B (NonIndepIn W × Fin W) (NonIndepMid W) :=
    (EMProg.pure fun (inp, dJ) =>
        let (pH, eH, _, k, i, j, b4, b5, b6, b7, b8) := inp
        (((pH, eH, i, j), (b4, b5, b6, b7), (b8, k, dJ)), (pH, eH, i, b6))).comp
      ((ex.first _).comp
        (EMProg.pure fun (((pH, eH, i, j), (b4, b5, b6, b7), (b8, k, dJ)), dI) =>
          ((pH, eH, i, j), (b4, b5, b6, b7), (b8, k, dJ, dI))))
  let s4 : EMProg W M B (NonIndepMid W) (NonIndepMid W) :=
    (EMProg.pure fun st =>
        let (_, (b4, b5, _, b7), (_, k, dJ, _)) := st
        (st, (b4, finOfNat W (numBlocks B k.val), b5, finOfNat W (numBlocks B dJ.val), b7,
          ((none : Option (Fin W)), (none : Option (Fin W)))))).comp
      ((tsDiff.first (NonIndepMid W)).comp
        (EMProg.pure fun (((pH, eH, i, j), (b4, b5, b6, b7), (b8, _, dJ, dI)), ((_, optY), _)) =>
          ((pH, eH, i, j), (b4, b5, b6, b7), (b8, optY.getD ⟨0, NeZero.pos W⟩, dJ, dI))))
  s1.comp (s2.comp (s3.comp s4))

private def emNoIndepPost {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (NonIndepMid W) (SplitCert W) :=
  let ex := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let tsUnion := emTwoStream (W := W) (M := M) (B := B) hF (sortedUnionStep (W := W))
  let tsDiff := emTwoStream (W := W) (M := M) (B := B) hF (dynFindDiffSkipStep (W := W))
  let Mid2 := (Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W)
  let s5 : EMProg W M B (NonIndepMid W) (Mid2 × Fin W) :=
    (EMProg.pure fun ((pH, eH, i, j), (b4, b5, b6, b7), (b8, y, dJ, dI)) =>
        (((pH, eH, i, j), (b4, b7, b8, y)),
          (b5, finOfNat W (numBlocks B dJ.val), b6, finOfNat W (numBlocks B dI.val), b7, ()))).comp
      ((tsUnion.first Mid2).comp (EMProg.pure fun (st, (_, lenU)) => (st, lenU)))
  let s6 : EMProg W M B (Mid2 × Fin W)
      ((Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) × Fin W) :=
    (EMProg.pure fun (((pH, eH, i, j), (b4, b7, b8, y)), lenU) =>
        ((i, j, b4, b7, b8, y, lenU), (pH, eH, y, b8))).comp
      (ex.first (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W))
  let s7 : EMProg W M B ((Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) × Fin W)
      (SplitCert W) :=
    (EMProg.pure fun ((i, j, b4, b7, b8, y, lenU), dY) =>
        ((i, j, y), (b8, finOfNat W (numBlocks B dY.val), b7, finOfNat W (numBlocks B lenU.val),
          b4, ((none : Option (Fin W)), (none : Option (Fin W)))))).comp
      ((tsDiff.first (Fin W × Fin W × Fin W)).comp
        (EMProg.pure fun ((i, j, y), ((_, optZ), _)) =>
          SplitCert.no2K2 i j y (optZ.getD ⟨0, NeZero.pos W⟩)))
  s5.comp (s6.comp s7)

/-- First-order EM program extracting `2K_2` `(i, j, y, z)` when `i < j < n - k` has `H.Adj i j`
and `{i + 1, ..., n - k - 1}` is independent, using 5 scratch slots `(b4, b5, b6, b7, b8)` in
`≤ 35 * scanIO B n` I/Os. Input: `(ptrH, edgeH, n, k, i, j, b4, b5, b6, b7, b8)`. -/
def emSplitNoCertNonIndep {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B
      (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)
      (SplitCert W) :=
  (emNoIndepPre (W := W) (M := M) (B := B) hF).comp (emNoIndepPost (W := W) (M := M) (B := B) hF)

private theorem emNoIndepPre_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hpeo : H.IsPerfectElimination (Equiv.refl (Fin n)))
    (hnW : 3 * n + 2 * H.edgeFinset.card + 1 < W)
    {ptrH edgeH b4 b5 b6 b7 b8 : Fin W}
    (i j y₀ : Fin n) (hij : i < j) (hj : j.val < n - H.cliqueNum) (hadj_ij : H.Adj i j)
    (hy₀_ge : n - H.cliqueNum ≤ y₀.val) (hny₀j : ¬ H.Adj y₀ j)
    (hdisj :
      let S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
      (∀ b ∈ ([b4, b5, b6, b7, b8] : List (Fin W)),
        (b.val + S ≤ ptrH.val ∨ ptrH.val + numBlocks B (n + 1) ≤ b.val) ∧
        (b.val + S ≤ edgeH.val ∨ edgeH.val + numBlocks B (2 * H.edgeFinset.card) ≤ b.val)) ∧
      ([b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun a b =>
        a.val + S ≤ b.val ∨ b.val + S ≤ a.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B H cfg.disk ptrH.val edgeH.val) :
    ∃ (y : Fin n) (cfg₄ : EMConfig W (M / B)) (io₁ : ℕ),
      (emNoIndepPre (W := W) (M := M) (B := B) hF).Run
        (ptrH, edgeH, ⟨n, by omega⟩, ⟨H.cliqueNum, by have := cliqueNum_le_n H; omega⟩,
          ⟨i.val, by omega⟩, ⟨j.val, by omega⟩, b4, b5, b6, b7, b8) cfg
        ((ptrH, edgeH, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩),
          (b4, b5, b6, b7),
          (b8, ⟨y.val, by omega⟩,
            ⟨H.degree j, by have := H.degree_lt_card_verts j; simp at this; omega⟩,
            ⟨H.degree i, by have := H.degree_lt_card_verts i; simp at this; omega⟩))
        cfg₄ io₁ ∧
      io₁ ≤ 16 * scanIO B n ∧
      n - H.cliqueNum ≤ y.val ∧ ¬ H.Adj y j ∧ ¬ H.Adj y i ∧
      AdjRowRep W B H cfg₄.disk ptrH.val edgeH.val ∧
      DiskSlice cfg₄.disk B b5.val (adjElemList W H j) ∧
      DiskSlice cfg₄.disk B b6.val (adjElemList W H i) ∧
      (∀ a,
        (∀ b ∈ ([b4, b5, b6] : List (Fin W)),
          a < b.val ∨ b.val + numBlocks B (3 * n + 2 * H.edgeFinset.card + 1) ≤ a) →
        cfg₄.disk a = cfg.disk a) := by
  set k := H.cliqueNum
  have hk_le : k ≤ n := cliqueNum_le_n H
  dsimp only at hdisj
  set S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
  rcases hdisj with ⟨hdisj_pe, hdisj_pw⟩
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (2 * n) ≤ S := numBlocks_mono (by omega)
  have hS_m : numBlocks B (2 * H.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hdeg_le : ∀ v : Fin n, H.degree v ≤ n := fun v => by
    have := H.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; omega
  have hnb_deg : ∀ v : Fin n, numBlocks B (H.degree v) ≤ S := fun v =>
    (numBlocks_mono (hdeg_le v)).trans hS_n
  have hnb_k : numBlocks B k ≤ S := (numBlocks_mono hk_le).trans hS_n
  have hpw45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b5 (by simp)
  have hpw46 : b4.val + S ≤ b6.val ∨ b6.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b6 (by simp)
  have hpw47 : b4.val + S ≤ b7.val ∨ b7.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b7 (by simp)
  have hpw56 : b5.val + S ≤ b6.val ∨ b6.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).1 b6 (by simp)
  have hpw57 : b5.val + S ≤ b7.val ∨ b7.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).1 b7 (by simp)
  have hrep_frame : ∀ {d₁ d₂ : ℕ → List (EMElem W)} {b : Fin W}
      (hb : b ∈ ([b4, b5, b6, b7, b8] : List (Fin W))) (hlen : ℕ), numBlocks B hlen ≤ S →
      (∀ a, a < b.val ∨ b.val + numBlocks B hlen ≤ a → d₂ a = d₁ a) →
      AdjRowRep W B H d₁ ptrH.val edgeH.val → AdjRowRep W B H d₂ ptrH.val edgeH.val := by
    intro d₁ d₂ b hb hlen hle hout hr
    have ⟨hp, he⟩ := hdisj_pe b hb
    refine ⟨hr.1.frame_unchanged fun r hr' => hout _ ?_,
      hr.2.frame_unchanged fun r hr' => hout _ ?_⟩
    · rw [ptrArray_length] at hr'; rcases hp with h | h <;> [right; left] <;> omega
    · rw [edgeArray_length] at hr'; rcases he with h | h <;> [right; left] <;> omega
  -- Step 1: generate K = [n - k .. n - 1] at b4
  obtain ⟨cfg₁, hrun₁, hdsK₁, hout₁⟩ := emGenerate_run hB (by omega) (rangeGenStep (W := W))
    (outBase := b4) (len := k) (by omega) ⟨n - k, by omega⟩ cfg hwf
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ := hrep_frame (by simp) _ hnb_k hout₁ hrep
  have hK_eq : (genList (rangeGenStep (W := W)) k ⟨n - k, by omega⟩).2 =
      (List.range k).map fun r => mkElem W (n - k + r) 0 0 0 := by
    have hgen : ∀ (m s : ℕ) (hs : s + m < W),
        (genList (rangeGenStep (W := W)) m ⟨s, by omega⟩).2 =
          (List.range m).map fun r => mkElem W (s + r) 0 0 0 := by
      intro m; induction m with
      | zero => intro s _; simp [genList_zero]
      | succ m' ih =>
          intro s hs; simp only [genList_succ, rangeGenStep_eval]
          have hfn : finOfNat W (s + 1) = ⟨s + 1, by omega⟩ := by
            ext; exact finOfNat_val (by omega)
          rw [hfn, ih (s + 1) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1; apply List.map_congr_left; intro r _; simp [Nat.add_assoc, Nat.add_comm 1 r]
    exact hgen k (n - k) (by omega)
  set listK := (List.range k).map fun r => mkElem W (n - k + r) 0 0 0
  rw [hK_eq] at hdsK₁
  have hlenK : listK.length = k := by simp [listK]
  have hpwK : listK.Pairwise fun a b => a.f0.val < b.f0.val := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [listK, List.getElem_map, List.getElem_range, mkElem_eq_mk]
    simp only [listK, List.length_map, List.length_range] at ha hb
    rw [finOfNat_val (by omega), finOfNat_val (by omega)]; omega
  -- Step 2: extract N(j) -> b5
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdsJ₂, hout₂⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (outBase := b5) j
      (by have he := (hdisj_pe b5 (by simp)).2; have := hS_m
          rcases he with h | h <;> [left; right] <;> omega)
      hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hrep₂ := hrep_frame (by simp) _ (hnb_deg j) hout₂ hrep₁
  have hdsK₂ : DiskSlice cfg₂.disk B b4.val listK :=
    hdsK₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [hlenK] at hr; have := hnb_deg j; rcases hpw45 with h | h <;> [left; right] <;> omega)
  -- Step 3: extract N(i) -> b6
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdsI₃, hout₃⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (outBase := b6) i
      (by have he := (hdisj_pe b6 (by simp)).2; have := hS_m
          rcases he with h | h <;> [left; right] <;> omega)
      hwf₂ hrep₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hrep₃ := hrep_frame (by simp) _ (hnb_deg i) hout₃ hrep₂
  have hdsK₃ : DiskSlice cfg₃.disk B b4.val listK :=
    hdsK₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [hlenK] at hr; have := hnb_deg i; rcases hpw46 with h | h <;> [left; right] <;> omega)
  have hdsJ₃ : DiskSlice cfg₃.disk B b5.val (adjElemList W H j) :=
    hdsJ₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [adjElemList_length] at hr; have := hnb_deg j; have := hnb_deg i
      rcases hpw56 with h | h <;> [left; right] <;> omega)
  -- Step 4: find y ∈ K \ N(j)
  have hlenJ := adjElemList_length W H j
  have hpwJ := adjElemList_pairwise (W := W) (by omega) H j
  have hspecY := runTwoStream_dynFindDiffSkip_spec (none : Option (Fin W)) listK
    (adjElemList W H j) hpwK hpwJ
  obtain ⟨cfg₄, hrun₄, _, hout₄⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
    (baseL := b4) (baseR := b5) (outBase := b7) (xs := listK) (ys := adjElemList W H j)
    (by rw [hlenK, hlenJ]; have := hdeg_le j; omega)
    (by rw [hlenK, hlenJ]; have := hdeg_le j
        have := (numBlocks_mono (B := B) (show k + H.degree j ≤ 2 * n by omega)).trans hS_2n
        have := hnb_k; rcases hpw47 with h | h <;> [right; left] <;> omega)
    (by rw [hlenK, hlenJ]; have := hdeg_le j
        have := (numBlocks_mono (B := B) (show k + H.degree j ≤ 2 * n by omega)).trans hS_2n
        have := hnb_deg j; rcases hpw57 with h | h <;> [right; left] <;> omega)
    (none, none) cfg₃ hwf₃ hdsK₃ hdsJ₃
  have hout4_nil : (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
      listK (adjElemList W H j)).2 = [] := hspecY.1
  have hdisk₄ : cfg₄.disk = cfg₃.disk := by
    funext a; exact hout₄ a (by rw [hout4_nil, List.length_nil, numBlocks_zero]; omega)
  set optY := (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
    listK (adjElemList W H j)).1.2
  have hexY : ∃ yF, optY = some yF := by
    cases hy : optY with
    | some yF => exact ⟨yF, rfl⟩
    | none =>
        exfalso
        have hy₀_mem : mkElem W y₀.val 0 0 0 ∈ listK := by
          simp only [listK, List.mem_map, List.mem_range]
          refine ⟨y₀.val - (n - k), by have := y₀.isLt; omega, ?_⟩
          have heq : n - k + (y₀.val - (n - k)) = y₀.val := by omega
          rw [heq]
        obtain ⟨ey, hey, hfy⟩ := hspecY.2.2.2 hy _ hy₀_mem (by simp)
        obtain ⟨u, hju, rfl⟩ := (mem_adjElemList_elem_iff H j ey).mp hey
        have huy₀ : u = y₀ := Fin.ext (by
          have h := congrArg Fin.val hfy
          simpa only [mkElem_eq_mk,
            finOfNat_val (by omega : u.val < W),
            finOfNat_val (by omega : y₀.val < W)] using h)
        exact hny₀j (huy₀ ▸ hju.symm)
  obtain ⟨yF, hyF_eq⟩ := hexY
  obtain ⟨_, ⟨ey, heyK, hyFeq⟩, hnot_yJ⟩ := hspecY.2.2.1 yF hyF_eq
  simp only [listK, List.mem_map, List.mem_range] at heyK
  obtain ⟨ry, hry_lt, rfl⟩ := heyK
  let y : Fin n := ⟨n - k + ry, by omega⟩
  have hy_val : y.val = yF.val := by
    rw [← hyFeq]; simp [y, finOfNat_val (by omega : n - k + ry < W)]
  have hyF_eq_fin : yF = ⟨y.val, by omega⟩ := Fin.ext hy_val.symm
  have hnyj : ¬ H.Adj y j := fun hyj =>
    hnot_yJ (mkElem W y.val 0 0 0) ((mem_adjElemList_elem_iff H j _).mpr ⟨y, hyj.symm, rfl⟩)
      hyFeq
  have hnyi : ¬ H.Adj y i := fun hyi => by
    have hiy : i < y := Fin.lt_def.mpr (by dsimp only [y]; omega)
    have hjy : j < y := Fin.lt_def.mpr (by dsimp only [y]; omega)
    exact hnyj (((SimpleGraph.isPerfectElimination_iff.mp hpeo) hij hiy hjy.ne hadj_ij
      hyi.symm).symm)
  have hscan1 : 1 ≤ scanIO B n := one_le_scanIO B n
  have hnb_le_s : ∀ len ≤ n, numBlocks B len ≤ scanIO B n := fun len hle =>
    (numBlocks_mono hle).trans (numBlocks_le_scanIO B n)
  have hio₁ : numBlocks B k + (io₂ + (io₃ + (numBlocks B k + numBlocks B (H.degree j)))) ≤
      16 * scanIO B n := by
    have := scanIO_mono (B := B) (hdeg_le j); have := scanIO_mono (B := B) (hdeg_le i)
    have := hnb_le_s k hk_le; have := hnb_le_s (H.degree j) (hdeg_le j); omega
  have hfn_nb : ∀ len (hle : len ≤ n), finOfNat W (numBlocks B len) =
      ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have hrun₄' := hrun₄
  simp only [hlenK, hlenJ, hout4_nil, List.length_nil, numBlocks_zero, Nat.add_zero] at hrun₄'
  refine ⟨y, cfg₄, _, ?_, hio₁, by dsimp only [y]; omega, hnyj, hnyi,
    by rw [hdisk₄]; exact hrep₃, by rw [hdisk₄]; exact hdsJ₃, by rw [hdisk₄]; exact hdsI₃,
    fun a ha => ?_⟩
  · dsimp only [emNoIndepPre]
    let inp0 : NonIndepIn W := (ptrH, edgeH, ⟨n, by omega⟩, ⟨k, by omega⟩,
      ⟨i.val, by omega⟩, ⟨j.val, by omega⟩, b4, b5, b6, b7, b8)
    let dJF : Fin W := ⟨H.degree j, by have := hdeg_le j; omega⟩
    let dIF : Fin W := ⟨H.degree i, by have := hdeg_le i; omega⟩
    let mid3 : NonIndepMid W := ((ptrH, edgeH, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩),
      (b4, b5, b6, b7), (b8, ⟨k, by omega⟩, dJF, dIF))
    have hfn_nk : finOfNat W (n - k) = ⟨n - k, by omega⟩ := by
      ext; exact finOfNat_val (by omega)
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp0) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B k)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp0]
      rw [hfn_nk]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp0, dJF)) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        exact EMProg.run_first _ hrun₂
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := mid3) ?_ ?_
        · rw [← Nat.zero_add io₃]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simpa only [Nat.add_zero] using
            EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃) (EMProg.run_pure _ _ cfg₃)
        · rw [← Nat.zero_add (numBlocks B k + numBlocks B (H.degree j))]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          simp only [mid3, dJF, hfn_nb k hk_le, hfn_nb (H.degree j) (hdeg_le j)]
          dsimp only [optY] at hyF_eq
          have hc4 := EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄') (by
            simpa only [mid3, hyF_eq, hyF_eq_fin, Option.getD_some] using
              EMProg.run_pure (W := W) (M := M) (B := B)
                (fun p : NonIndepMid W × ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                  ((p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2),
                    (p.1.2.1.1, p.1.2.1.2.1, p.1.2.1.2.2.1, p.1.2.1.2.2.2),
                    (p.1.2.2.1, p.2.1.2.getD ⟨0, NeZero.pos W⟩, p.1.2.2.2.2.1, p.1.2.2.2.2.2)))
                (mid3, ((runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
                  listK (adjElemList W H j)).1, ⟨0, NeZero.pos W⟩)) cfg₄)
          rwa [Nat.add_zero] at hc4
  · rw [hdisk₄,
      hout₃ a (by have hb := ha b6 (by simp); have := hnb_deg i
                  rcases hb with h | h <;> [left; right] <;> omega),
      hout₂ a (by have hb := ha b5 (by simp); have := hnb_deg j
                  rcases hb with h | h <;> [left; right] <;> omega),
      hout₁ a (by have hb := ha b4 (by simp); have := hnb_k
                  rcases hb with h | h <;> [left; right] <;> omega)]

private theorem emNoIndepPost_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hnW : 3 * n + 2 * H.edgeFinset.card + 1 < W)
    {ptrH edgeH b4 b5 b6 b7 b8 : Fin W}
    (i j y w : Fin n) (hadj_ij : H.Adj i j) (hnyj : ¬ H.Adj y j) (hnyi : ¬ H.Adj y i)
    (hyw : H.Adj y w) (hnwj : ¬ H.Adj w j) (hnwi : ¬ H.Adj w i)
    (hdisj :
      let S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
      (∀ b ∈ ([b4, b5, b6, b7, b8] : List (Fin W)),
        (b.val + S ≤ ptrH.val ∨ ptrH.val + numBlocks B (n + 1) ≤ b.val) ∧
        (b.val + S ≤ edgeH.val ∨ edgeH.val + numBlocks B (2 * H.edgeFinset.card) ≤ b.val)) ∧
      ([b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun a b =>
        a.val + S ≤ b.val ∨ b.val + S ≤ a.val)
    {cfg₄ : EMConfig W (M / B)} (hwf₄ : cfg₄.WellFormed B)
    (hrep₄ : AdjRowRep W B H cfg₄.disk ptrH.val edgeH.val)
    (hdsJ₄ : DiskSlice cfg₄.disk B b5.val (adjElemList W H j))
    (hdsI₄ : DiskSlice cfg₄.disk B b6.val (adjElemList W H i)) :
    ∃ (cert : SplitCert W) (cfg₇ : EMConfig W (M / B)) (io₂ : ℕ),
      (emNoIndepPost (W := W) (M := M) (B := B) hF).Run
        ((ptrH, edgeH, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩),
          (b4, b5, b6, b7),
          (b8, ⟨y.val, by omega⟩,
            ⟨H.degree j, by have := H.degree_lt_card_verts j; simp at this; omega⟩,
            ⟨H.degree i, by have := H.degree_lt_card_verts i; simp at this; omega⟩))
        cfg₄ cert cfg₇ io₂ ∧
      io₂ ≤ 19 * scanIO B n ∧
      cert.IsValidNoCert H ∧
      (∀ a,
        (∀ b ∈ ([b7, b8] : List (Fin W)),
          a < b.val ∨ b.val + numBlocks B (3 * n + 2 * H.edgeFinset.card + 1) ≤ a) →
        cfg₇.disk a = cfg₄.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
  rcases hdisj with ⟨hdisj_pe, hdisj_pw⟩
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (2 * n) ≤ S := numBlocks_mono (by omega)
  have hS_3n : numBlocks B (3 * n) ≤ S := numBlocks_mono (by omega)
  have hS_m : numBlocks B (2 * H.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hdeg_le : ∀ v : Fin n, H.degree v ≤ n := fun v => by
    have := H.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; omega
  have hnb_deg : ∀ v : Fin n, numBlocks B (H.degree v) ≤ S := fun v =>
    (numBlocks_mono (hdeg_le v)).trans hS_n
  have hpw47 : b4.val + S ≤ b7.val ∨ b7.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b7 (by simp)
  have hpw48 : b4.val + S ≤ b8.val ∨ b8.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b8 (by simp)
  have hpw57 : b5.val + S ≤ b7.val ∨ b7.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).1 b7 (by simp)
  have hpw67 : b6.val + S ≤ b7.val ∨ b7.val + S ≤ b6.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp hdisj_pw).2).2).1 b7 (by simp)
  have hpw78 : b7.val + S ≤ b8.val ∨ b8.val + S ≤ b7.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).2).2).1 b8 (by simp)
  -- Step 5: compute U_ij = N(j) ∪ N(i) at b7
  have hlenJ := adjElemList_length W H j
  have hlenI := adjElemList_length W H i
  have hpwJ := adjElemList_pairwise (W := W) (by omega) H j
  have hpwI := adjElemList_pairwise (W := W) (by omega) H i
  have hspecU := runTwoStream_sortedUnion_spec (adjElemList W H j) (adjElemList W H i) hpwJ hpwI
  set listU := (runTwoStream (sortedUnionStep (W := W)) ()
    (adjElemList W H j) (adjElemList W H i)).2
  have hlenU_le : listU.length ≤ 2 * n := by
    have hnd : (listU.map (·.f0)).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact hspecU.1.imp fun {a b} hab h => by rw [h] at hab; omega
    have hsub : (listU.map (·.f0)).toFinset ⊆
        ((adjElemList W H j).map (·.f0)).toFinset ∪ ((adjElemList W H i).map (·.f0)).toFinset := by
      intro u hu
      rw [List.mem_toFinset, List.mem_map] at hu
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, List.mem_map, List.mem_map]
      exact (hspecU.2 u).mp hu
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
    have hcU := Finset.card_union_le
      ((adjElemList W H j).map (·.f0)).toFinset ((adjElemList W H i).map (·.f0)).toFinset
    have hcJ := List.toFinset_card_le ((adjElemList W H j).map (·.f0))
    have hcI := List.toFinset_card_le ((adjElemList W H i).map (·.f0))
    rw [List.length_map, hlenJ] at hcJ; rw [List.length_map, hlenI] at hcI
    have := hdeg_le j; have := hdeg_le i; omega
  have hnbU : numBlocks B listU.length ≤ S := (numBlocks_mono hlenU_le).trans hS_2n
  obtain ⟨cfg₅, hrun₅, hdsU₅, hout₅⟩ := emTwoStream_run hB hF (sortedUnionStep (W := W))
    (baseL := b5) (baseR := b6) (outBase := b7)
    (xs := adjElemList W H j) (ys := adjElemList W H i)
    (by rw [hlenJ, hlenI]; have := hdeg_le j; have := hdeg_le i; omega)
    (by rw [hlenJ, hlenI]; have := hdeg_le j; have := hdeg_le i
        have := (numBlocks_mono (B := B)
          (show H.degree j + H.degree i ≤ 2 * n by omega)).trans hS_2n
        have := hnb_deg j; rcases hpw57 with h | h <;> [right; left] <;> omega)
    (by rw [hlenJ, hlenI]; have := hdeg_le j; have := hdeg_le i
        have := (numBlocks_mono (B := B)
          (show H.degree j + H.degree i ≤ 2 * n by omega)).trans hS_2n
        have := hnb_deg i; rcases hpw67 with h | h <;> [right; left] <;> omega)
    () cfg₄ hwf₄ hdsJ₄ hdsI₄
  change DiskSlice cfg₅.disk B b7.val listU at hdsU₅
  change ∀ a, a < b7.val ∨ b7.val + numBlocks B listU.length ≤ a → cfg₅.disk a = cfg₄.disk a
    at hout₅
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  have hrep₅ : AdjRowRep W B H cfg₅.disk ptrH.val edgeH.val := by
    have ⟨hp, he⟩ := hdisj_pe b7 (by simp)
    refine ⟨hrep₄.1.frame_unchanged fun r hr => hout₅ _ (by
        rw [ptrArray_length] at hr; rcases hp with h | h <;> [right; left] <;> omega),
      hrep₄.2.frame_unchanged fun r hr => hout₅ _ (by
        rw [edgeArray_length] at hr; rcases he with h | h <;> [right; left] <;> omega)⟩
  -- Step 6: extract N(y) at b8
  obtain ⟨cfg₆, io₆, hrun₆, hio₆, hdsY₆, hout₆⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (outBase := b8) y
      (by have he := (hdisj_pe b8 (by simp)).2; have := hS_m
          rcases he with h | h <;> [left; right] <;> omega)
      hwf₅ hrep₅
  have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
  have hdsU₆ : DiskSlice cfg₆.disk B b7.val listU :=
    hdsU₅.frame_unchanged fun r hr => hout₆ _ (by
      have := hnb_deg y; have := hnbU; rcases hpw78 with h | h <;> [left; right] <;> omega)
  -- Step 7: find z ∈ N(y) \ U_ij
  have hlenY := adjElemList_length W H y
  have hpwY := adjElemList_pairwise (W := W) (by omega) H y
  have hspecZ := runTwoStream_dynFindDiffSkip_spec (none : Option (Fin W))
    (adjElemList W H y) listU hpwY hspecU.1
  obtain ⟨cfg₇, hrun₇, _, hout₇⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
    (baseL := b8) (baseR := b7) (outBase := b4)
    (xs := adjElemList W H y) (ys := listU)
    (by rw [hlenY]; have := hdeg_le y; omega)
    (by rw [hlenY]; have := hdeg_le y
        have := (numBlocks_mono (B := B)
          (show H.degree y + listU.length ≤ 3 * n by omega)).trans hS_3n
        have := hnb_deg y; rcases hpw48 with h | h <;> [left; right] <;> omega)
    (by rw [hlenY]; have := hdeg_le y
        have := (numBlocks_mono (B := B)
          (show H.degree y + listU.length ≤ 3 * n by omega)).trans hS_3n
        have := hnbU; rcases hpw47 with h | h <;> [left; right] <;> omega)
    (none, none) cfg₆ hwf₆ hdsY₆ hdsU₆
  have hout7_nil : (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
      (adjElemList W H y) listU).2 = [] := hspecZ.1
  have hdisk₇ : cfg₇.disk = cfg₆.disk := by
    funext a; exact hout₇ a (by rw [hout7_nil, List.length_nil, numBlocks_zero]; omega)
  set optZ := (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
    (adjElemList W H y) listU).1.2
  have hexZ : ∃ zF, optZ = some zF := by
    cases hz : optZ with
    | some zF => exact ⟨zF, rfl⟩
    | none =>
        exfalso
        obtain ⟨eu, heu, hfw⟩ := hspecZ.2.2.2 hz _
          ((mem_adjElemList_elem_iff H y _).mpr ⟨w, hyw, rfl⟩) (by simp)
        rcases (hspecU.2 _).mp ⟨eu, heu, hfw⟩ with ⟨ej, hej, hfj⟩ | ⟨ei, hei, hfi⟩
        · obtain ⟨u, hju, rfl⟩ := (mem_adjElemList_elem_iff H j ej).mp hej
          have huw : u = w := Fin.ext (by
            have h := congrArg Fin.val hfj
            simpa only [mkElem_eq_mk,
              finOfNat_val (by omega : u.val < W),
              finOfNat_val (by omega : w.val < W)] using h)
          exact hnwj (huw ▸ hju.symm)
        · obtain ⟨u, hiu, rfl⟩ := (mem_adjElemList_elem_iff H i ei).mp hei
          have huw : u = w := Fin.ext (by
            have h := congrArg Fin.val hfi
            simpa only [mkElem_eq_mk,
              finOfNat_val (by omega : u.val < W),
              finOfNat_val (by omega : w.val < W)] using h)
          exact hnwi (huw ▸ hiu.symm)
  obtain ⟨zF, hzF_eq⟩ := hexZ
  obtain ⟨_, ⟨ez, hezY, hzFeq⟩, hnot_zU⟩ := hspecZ.2.2.1 zF hzF_eq
  obtain ⟨z, hyz, rfl⟩ := (mem_adjElemList_elem_iff H y ez).mp hezY
  have hz_val : z.val = zF.val := by
    rw [← hzFeq]; simp [finOfNat_val (by omega : z.val < W)]
  have hnzj : ¬ H.Adj z j := fun hzj => by
    obtain ⟨e, he, hfe⟩ := (hspecU.2 zF).mpr (Or.inl
      ⟨mkElem W z.val 0 0 0, (mem_adjElemList_elem_iff H j _).mpr ⟨z, hzj.symm, rfl⟩, hzFeq⟩)
    exact hnot_zU e he hfe
  have hnzi : ¬ H.Adj z i := fun hzi => by
    obtain ⟨e, he, hfe⟩ := (hspecU.2 zF).mpr (Or.inr
      ⟨mkElem W z.val 0 0 0, (mem_adjElemList_elem_iff H i _).mpr ⟨z, hzi.symm, rfl⟩, hzFeq⟩)
    exact hnot_zU e he hfe
  have hnb_2n_le : numBlocks B (2 * n) ≤ 2 * scanIO B n := by
    have h2 : numBlocks B (2 * n) ≤ 2 * numBlocks B n := by
      rw [two_mul, two_mul]; exact numBlocks_add_le hB
    have := numBlocks_le_scanIO B n; omega
  have hscan1 : 1 ≤ scanIO B n := one_le_scanIO B n
  have hnb_le_s : ∀ len ≤ n, numBlocks B len ≤ scanIO B n := fun len hle =>
    (numBlocks_mono hle).trans (numBlocks_le_scanIO B n)
  have hio₂ : (numBlocks B (H.degree j) + numBlocks B (H.degree i) + numBlocks B listU.length) +
      (io₆ + (numBlocks B (H.degree y) + numBlocks B listU.length)) ≤ 19 * scanIO B n := by
    have := scanIO_mono (B := B) (hdeg_le y)
    have := hnb_le_s (H.degree j) (hdeg_le j); have := hnb_le_s (H.degree i) (hdeg_le i)
    have := hnb_le_s (H.degree y) (hdeg_le y)
    have := (numBlocks_mono (B := B) hlenU_le).trans hnb_2n_le; omega
  have hfn_nb : ∀ len (hle : len ≤ 2 * n), finOfNat W (numBlocks B len) =
      ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have hrun₅' := hrun₅; simp only [hlenJ, hlenI] at hrun₅'
  have hrun₇' := hrun₇
  simp only [hlenY, hout7_nil, List.length_nil, numBlocks_zero, Nat.add_zero] at hrun₇'
  refine ⟨SplitCert.no2K2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨y.val, by omega⟩ zF, cfg₇, _,
    ?_, hio₂, ?_, fun a ha => ?_⟩
  · dsimp only [emNoIndepPost]
    let dJF : Fin W := ⟨H.degree j, by have := hdeg_le j; omega⟩
    let dIF : Fin W := ⟨H.degree i, by have := hdeg_le i; omega⟩
    let dYF : Fin W := ⟨H.degree y, by have := hdeg_le y; omega⟩
    let lenUF : Fin W := ⟨listU.length, by omega⟩
    let mid5 := ((ptrH, edgeH, (⟨i.val, by omega⟩ : Fin W), (⟨j.val, by omega⟩ : Fin W)),
      (b4, b7, b8, (⟨y.val, by omega⟩ : Fin W)))
    refine EMProg.run_comp hwf₄ (cfg₁ := cfg₅) (c := (mid5, lenUF)) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B (H.degree j) + numBlocks B (H.degree i) +
        numBlocks B listU.length)]
      refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
      simp only [mid5,
        hfn_nb (H.degree j) (by have := hdeg_le j; omega),
        hfn_nb (H.degree i) (by have := hdeg_le i; omega)]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf₄ (EMProg.run_first _ hrun₅') (EMProg.run_pure _ _ cfg₅)
    · refine EMProg.run_comp hwf₅ (cfg₁ := cfg₆)
          (c := ((⟨i.val, by omega⟩, ⟨j.val, by omega⟩, b4, b7, b8, ⟨y.val, by omega⟩, lenUF),
            dYF)) ?_ ?_
      · rw [← Nat.zero_add io₆]
        refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
        exact EMProg.run_first _ hrun₆
      · rw [← Nat.zero_add (numBlocks B (H.degree y) + numBlocks B listU.length)]
        refine EMProg.run_comp hwf₆ (EMProg.run_pure _ _ cfg₆) ?_
        simp only [dYF, lenUF,
          hfn_nb (H.degree y) (by have := hdeg_le y; omega),
          hfn_nb listU.length hlenU_le]
        dsimp only [optZ] at hzF_eq
        have hc7 := EMProg.run_comp hwf₆ (EMProg.run_first _ hrun₇') (by
          simpa only [hzF_eq, Option.getD_some] using
            EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : (Fin W × Fin W × Fin W) ×
                  ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                SplitCert.no2K2 p.1.1 p.1.2.1 p.1.2.2
                  (p.2.1.2.getD ⟨0, NeZero.pos W⟩))
              ((⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ⟨y.val, by omega⟩),
                ((runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
                  (adjElemList W H y) listU).1, ⟨0, NeZero.pos W⟩)) cfg₇)
        rwa [Nat.add_zero] at hc7
  · refine ⟨i.isLt, j.isLt, y.isLt, by omega, ?_⟩
    have hzf : (⟨zF.val, by omega⟩ : Fin n) = z := Fin.ext hz_val.symm
    simp only [Fin.eta, hzf]
    exact ⟨hadj_ij, hyz, fun h => hnyi h.symm, fun h => hnzi h.symm,
      fun h => hnyj h.symm, fun h => hnzj h.symm⟩
  · rw [hdisk₇,
      hout₆ a (by have hb := ha b8 (by simp); have := hnb_deg y
                  rcases hb with h | h <;> [left; right] <;> omega),
      hout₅ a (by have hb := ha b7 (by simp); have := hnbU
                  rcases hb with h | h <;> [left; right] <;> omega)]

theorem emSplitNoCertNonIndep_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hpeo : H.IsPerfectElimination (Equiv.refl (Fin n)))
    (hdeg : IsNonDecreasingDeg H (Equiv.refl (Fin n)))
    (hKclq : H.IsClique {v : Fin n | n - H.cliqueNum ≤ v.val})
    (hnW : 3 * n + 2 * H.edgeFinset.card + 1 < W)
    {ptrH edgeH b4 b5 b6 b7 b8 : Fin W}
    (i j : Fin n) (hij : i < j) (hj : j.val < n - H.cliqueNum) (hadj_ij : H.Adj i j)
    (hrest : H.IsIndepSet {v : Fin n | i < v ∧ v.val < n - H.cliqueNum})
    (hdisj :
      let S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
      (∀ b ∈ ([b4, b5, b6, b7, b8] : List (Fin W)),
        (b.val + S ≤ ptrH.val ∨ ptrH.val + numBlocks B (n + 1) ≤ b.val) ∧
        (b.val + S ≤ edgeH.val ∨ edgeH.val + numBlocks B (2 * H.edgeFinset.card) ≤ b.val)) ∧
      ([b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun a b =>
        a.val + S ≤ b.val ∨ b.val + S ≤ a.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B H cfg.disk ptrH.val edgeH.val) :
    ∃ cert cfg' io,
      (emSplitNoCertNonIndep (W := W) (M := M) (B := B) hF).Run
        (ptrH, edgeH, ⟨n, by omega⟩, ⟨H.cliqueNum, by have := cliqueNum_le_n H; omega⟩,
          ⟨i.val, by omega⟩, ⟨j.val, by omega⟩, b4, b5, b6, b7, b8) cfg cert cfg' io ∧
      io ≤ 35 * scanIO B n ∧
      cert.IsValidNoCert H ∧
      (∀ a,
        (∀ b ∈ ([b4, b5, b6, b7, b8] : List (Fin W)),
          a < b.val ∨ b.val + numBlocks B (3 * n + 2 * H.edgeFinset.card + 1) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  obtain ⟨y₀, z₀, hy₀_ge, hny₀j, hny₀i, hy₀z₀, hnz₀j, hnz₀i, _⟩ :=
    nonIndep_bottom_twoK2 (σ := Equiv.refl (Fin n)) hpeo hdeg hKclq hij hj hadj_ij hrest
  dsimp only [Equiv.refl_symm, Equiv.refl_apply] at hy₀_ge hny₀j hny₀i hnz₀j hnz₀i
  obtain ⟨y, cfg₄, io₁, hrun₁, hio₁, hy_ge, hnyj, hnyi, hrep₄, hdsJ₄, hdsI₄, hout₁⟩ :=
    emNoIndepPre_run hB hF H hpeo hnW i j y₀ hij hj hadj_ij hy₀_ge hny₀j hdisj hwf hrep
  have hwf₄ : cfg₄.WellFormed B := hrun₁.wellFormed hwf
  have hwit : ∃ w : Fin n, H.Adj y w ∧ ¬ H.Adj w j ∧ ¬ H.Adj w i := by
    by_cases hyy : y = y₀
    · exact ⟨z₀, hyy ▸ hy₀z₀, hnz₀j, hnz₀i⟩
    · exact ⟨y₀, hKclq hy_ge hy₀_ge hyy, hny₀j, hny₀i⟩
  obtain ⟨w, hyw, hnwj, hnwi⟩ := hwit
  obtain ⟨cert, cfg₇, io₂, hrun₂, hio₂, hval, hout₂⟩ :=
    emNoIndepPost_run hB hF H hnW i j y w hadj_ij hnyj hnyi hyw hnwj hnwi hdisj hwf₄
      hrep₄ hdsJ₄ hdsI₄
  refine ⟨cert, cfg₇, io₁ + io₂, EMProg.run_comp hwf hrun₁ hrun₂, by omega, hval, fun a ha => ?_⟩
  rw [hout₂ a (fun b hb => ha b (by simp at hb ⊢; tauto)),
    hout₁ a (fun b hb => ha b (by simp at hb ⊢; tauto))]

end Papers.arxiv_2210_13057

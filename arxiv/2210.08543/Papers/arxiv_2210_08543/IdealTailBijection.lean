module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.FirstHitPrefixes

/-!
# Tail-Ray Decoding and Encoding Bijection (`arXiv:2210.08543`)

Lean 4 formalization of the measurable tail-ray coding bijection between ideal numberings in
`prefixCyl p.1.2 ∩ IdealNumberingSeq I` and offset lattice sequences in
`offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p)` hitting every ray infinitely often,
together with chain-frequency / empirical-frequency equivalence, under standard Lean axioms.

## Main declarations
- **Ray coding maps**: `tailRayProj`, `tailRayProj_eq_of_rayProj`, `decodeTail`,
  `decodeTail_apply`, `decodeTail_shiftTail`, `encodeSeq`, `encodeSeq_lt`,
  `encodeSeq_mem_prefixCyl`, `encodeSeq_add`, `measurable_decodeTail`, `measurable_encodeSeq`.
- **Bijection and frequency equivalence**: `decodeTail_mem_of_mem_idealNumberingSeq`,
  `encodeSeq_decodeTail_eq`, `encodeSeq_mem_idealNumberingSeq`, `decodeTail_encodeSeq_eq`,
  `hasChainFreq_rayChain_iff_empFreq`, `prependPrefix_mem_idealNumberingSeq_iff`.

## Formalization notes
Uses the non-strict `offsetLatticeSequences` repair documented in `LatticeSequences.lean`
(`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Tail-ray decoding and encoding bijection -/

section TailRayBijection

/-- Totalized ray projection mapping `x : Fin d → ℕ` to `(RayIndex I)ᵒᵈ`. -/
def tailRayProj {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (x : Fin d → ℕ) : (RayIndex I)ᵒᵈ :=
  match rayProj I x with
  | some c => OrderDual.toDual c
  | none => OrderDual.toDual (Classical.arbitrary (RayIndex I))

/-- If `x ∈ I.1 \ overlapLowerSet I`, `tailRayProj I x` recovers its unique ray. -/
theorem tailRayProj_eq_of_rayProj {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {x : Fin d → ℕ} {c : RayIndex I} (h : rayProj I x = some c) :
    tailRayProj I x = OrderDual.toDual c := by
  rw [tailRayProj, h]

/-- Evaluating `tailRayProj I` on an `insertCoord` point outside `overlapLowerSet I`. -/
theorem tailRayProj_insertCoord_of_notMem_overlap {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (c : RayIndex I) {k : ℕ} (hnot : insertCoord c.1.1 k c.2.1 ∉ overlapLowerSet I) :
    tailRayProj I (insertCoord c.1.1 k c.2.1) = OrderDual.toDual c :=
  tailRayProj_eq_of_rayProj (rayProj_insertCoord_of_notMem_overlap I c hnot)

/-- Decoding a sequence `x : ℕ → Fin d → ℕ` past prefix length `N` into ray indices in
`(RayIndex I)ᵒᵈ`. -/
def decodeTail {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (N : ℕ)
    (x : ℕ → Fin d → ℕ) : ℕ → (RayIndex I)ᵒᵈ :=
  fun m ↦ tailRayProj I (x (N + m))

/-- Evaluation of `decodeTail`. -/
@[simp, grind =]
theorem decodeTail_apply {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (N : ℕ)
    (x : ℕ → Fin d → ℕ) (m : ℕ) :
    decodeTail I N x m = tailRayProj I (x (N + m)) := by rfl

/-- Shifting a decoded tail matches decoding from the sum of offsets. -/
theorem decodeTail_shiftTail {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (N m : ℕ)
    (x : ℕ → Fin d → ℕ) :
    shiftTail m (decodeTail I N x) = decodeTail I 0 (shiftTail (N + m) x) := by
  funext k; simp [shiftTail_apply, Nat.add_assoc]

/-- Encoding a ray sequence `r : ℕ → (RayIndex I)ᵒᵈ` onto `prefixCyl p.1.2`. -/
def encodeSeq {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    (r : ℕ → (RayIndex I)ᵒᵈ) : ℕ → Fin d → ℕ :=
  fun k ↦
    if hk : k < p.1.1 then p.1.2 ⟨k, hk⟩
    else
      let m := k - p.1.1
      let c := OrderDual.ofDual (r m)
      insertCoord c.1.1 (firstHitOffset I p (r m) + prefixCount r m (r m)) c.2.1

/-- `encodeSeq` agrees with `p.1.2` below prefix length `p.1.1`. -/
@[simp]
theorem encodeSeq_lt {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    (r : ℕ → (RayIndex I)ᵒᵈ) {k : ℕ} (hk : k < p.1.1) :
    encodeSeq I p r k = p.1.2 ⟨k, hk⟩ := by
  simp [encodeSeq, hk]

/-- `encodeSeq` lands inside `prefixCyl p.1.2`. -/
theorem encodeSeq_mem_prefixCyl {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    (r : ℕ → (RayIndex I)ᵒᵈ) : encodeSeq I p r ∈ prefixCyl p.1.2 :=
  mem_prefixCyl.mpr fun i ↦ by rw [encodeSeq_lt I p r i.isLt]

/-- `encodeSeq` evaluation beyond `p.1.1`. -/
@[simp]
theorem encodeSeq_add {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    (r : ℕ → (RayIndex I)ᵒᵈ) (m : ℕ) :
    encodeSeq I p r (p.1.1 + m) =
      let c := OrderDual.ofDual (r m)
      insertCoord c.1.1 (firstHitOffset I p (r m) + prefixCount r m (r m)) c.2.1 := by
  rw [encodeSeq]
  split_ifs with h
  · omega
  · exact congrArg (fun t : ℕ ↦ let c := OrderDual.ofDual (r t)
      insertCoord c.1.1 (firstHitOffset I p (r t) + prefixCount r t (r t)) c.2.1)
      (Nat.add_sub_cancel_left p.1.1 m)

/-- Measurability of `decodeTail I N`. -/
theorem measurable_decodeTail {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (N : ℕ)
    [MeasurableSpace (RayIndex I)ᵒᵈ] :
    Measurable (decodeTail I N) := by
  refine Measurable.of_eval fun m ↦ ?_
  have ht : Measurable (tailRayProj I : (Fin d → ℕ) → (RayIndex I)ᵒᵈ) :=
    Measurable.of_discrete
  exact ht.comp (measurable_pi_apply (N + m))

/-- Measurability of `encodeSeq I p`. -/
theorem measurable_encodeSeq {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    [MeasurableSpace (RayIndex I)ᵒᵈ] [DiscreteMeasurableSpace (RayIndex I)ᵒᵈ] :
    Measurable (encodeSeq I p) := by
  classical
  refine Measurable.of_eval fun k ↦ ?_
  by_cases hk : k < p.1.1
  · have hfn : (fun r : ℕ → (RayIndex I)ᵒᵈ ↦ encodeSeq I p r k) = fun _ ↦ p.1.2 ⟨k, hk⟩ :=
      funext fun r ↦ encodeSeq_lt I p r hk
    rw [hfn]; exact measurable_const
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hk)
    have hfn : (fun r : ℕ → (RayIndex I)ᵒᵈ ↦ encodeSeq I p r k) = fun r ↦
        let c := OrderDual.ofDual (r m)
        insertCoord c.1.1 (firstHitOffset I p (r m) + prefixCount r m (r m)) c.2.1 :=
      funext fun r ↦ by rw [hm, encodeSeq_add]
    rw [hfn]
    let g : (Fin (m + 1) → (RayIndex I)ᵒᵈ) → Fin d → ℕ := fun u ↦
      let c := OrderDual.ofDual (u (Fin.last m))
      let cnt := ((Finset.univ : Finset (Fin m)).filter fun j ↦
        u j.castSucc = u (Fin.last m)).card
      insertCoord c.1.1 (firstHitOffset I p (u (Fin.last m)) + cnt) c.2.1
    have hcomp : (fun r : ℕ → (RayIndex I)ᵒᵈ ↦
        let c := OrderDual.ofDual (r m)
        insertCoord c.1.1 (firstHitOffset I p (r m) + prefixCount r m (r m)) c.2.1) =
        fun r ↦ g (fun i : Fin (m + 1) ↦ r i) := by
      funext r; dsimp only [g]
      have hcnt : prefixCount r m (r m) =
          ((Finset.univ : Finset (Fin m)).filter fun j : Fin m ↦
            r (j : ℕ) = r m).card := by
        rw [prefixCount_def]
        exact Finset.card_bij (fun a ha ↦ ⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩)
          (fun _ ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h ↦ congrArg Fin.val h) fun j hj ↦
          ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,
            (Finset.mem_filter.mp hj).2⟩, Fin.eta _ _⟩
      simp [hcnt]
    rw [hcomp]
    have hg : Measurable g := Measurable.of_discrete
    have hproj : Measurable (fun (r : ℕ → (RayIndex I)ᵒᵈ) (i : Fin (m + 1)) ↦ r i) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    exact hg.comp hproj

/-- For `x ∈ prefixCyl p.1.2 ∩ IdealNumberingSeq I`, `decodeTail I p.1.1 x` belongs to
`offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p)` and hits every ray infinitely
often. -/
theorem decodeTail_mem_of_mem_idealNumberingSeq {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {p : FirstHitCode I} {x : ℕ → Fin d → ℕ} (hcyl : x ∈ prefixCyl p.1.2)
    (hx : x ∈ IdealNumberingSeq I) :
    decodeTail I p.1.1 x ∈ offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p) ∧
      ∀ d' : (RayIndex I)ᵒᵈ, Set.Infinite { m : ℕ | decodeTail I p.1.1 x m = d' } := by
  classical
  obtain ⟨ψ, rfl⟩ := (mem_idealNumberingSeq).mp hx
  let N := p.1.1
  let r := decodeTail I N ψ.val
  have hy_notG : ∀ m : ℕ, ψ.val (N + m) ∉ firstHitIdeal p := fun m hmem ↦ by
    obtain ⟨i, hi⟩ := mem_firstHitIdeal.mp hmem
    have heq := ψ.val_injective ((mem_prefixCyl.mp hcyl i).trans hi)
    have hilt := i.isLt; omega
  have hy_ray : ∀ m : ℕ, ∃ c : RayIndex I,
      rayProj I (ψ.val (N + m)) = some c ∧ r m = OrderDual.toDual c := fun m ↦ by
    have hI := ψ.val_mem (N + m)
    have hnotO : ψ.val (N + m) ∉ overlapLowerSet I := fun hO ↦
      hy_notG m (overlapLowerSet_le_firstHitIdeal p hO)
    obtain ⟨c, hc, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hI hnotO
    have hrp : rayProj I (ψ.val (N + m)) = some c :=
      (rayProj_eq_some_iff I _ c).mpr ⟨hI, hnotO, hc⟩
    exact ⟨c, hrp, tailRayProj_eq_of_rayProj hrp⟩
  have hprefix_len : ∀ n (c : RayIndex I),
      rayPrefixLen I (ψ.prefixFinLowerSet (N + n)) c =
        firstHitOffset I p (OrderDual.toDual c) + prefixCount r n (OrderDual.toDual c) := by
    intro n c
    let H := ψ.prefixFinLowerSet (N + n)
    have hset : { k : ℕ | insertCoord c.1.1 k c.2.1 ∈ H } =
        { k : ℕ | insertCoord c.1.1 k c.2.1 ∈ firstHitIdeal p } ∪
          (fun m : ℕ ↦ (ψ.val (N + m)) c.1.1) ''
            { m : ℕ | m < n ∧ r m = OrderDual.toDual c } := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, H,
        IdealNumbering.mem_prefixFinLowerSet, mem_firstHitIdeal]
      constructor
      · rintro ⟨j, hj, hjk⟩
        rcases lt_or_ge j N with hjN | hjN
        · exact Or.inl ⟨⟨j, hjN⟩, (mem_prefixCyl.mp hcyl ⟨j, hjN⟩).symm.trans hjk⟩
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjN
          refine Or.inr ⟨m, ⟨by omega, ?_⟩, ?_⟩
          · obtain ⟨c', hrc', hrc_eq⟩ := hy_ray m
            have hc_mem : ψ.val (N + m) ∈ rayChain I c := mem_rayChain.mpr ⟨k, hjk⟩
            have hnotO : ψ.val (N + m) ∉ overlapLowerSet I := fun hO ↦
              hy_notG m (overlapLowerSet_le_firstHitIdeal p hO)
            have hc_eq := (existsUnique_rayChain_of_mem_sdiff_overlap I
              (ψ.val_mem (N + m)) hnotO).unique hc_mem (mem_rayChain_of_rayProj_eq_some hrc')
            simpa [← hc_eq] using hrc_eq
          · rw [hjk, insertCoord_apply_self]
      · rintro (⟨i, hi⟩ | ⟨m, ⟨hm, hrm⟩, hmk⟩)
        · exact ⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_add_right N n),
            (mem_prefixCyl.mp hcyl i).trans hi⟩
        · obtain ⟨c', hrc', hrc_eq⟩ := hy_ray m
          have hc_eq : c' = c := OrderDual.toDual.injective (hrc_eq.symm.trans hrm)
          subst hc_eq
          obtain ⟨k', hk'⟩ := mem_rayChain.mp (mem_rayChain_of_rayProj_eq_some hrc')
          have hk_eq : k' = k := by
            have := congrFun hk'.symm c'.1.1; simpa [insertCoord_apply_self] using this.trans hmk
          exact ⟨N + m, by omega, by rwa [← hk_eq]⟩
    have hfin1 : { k : ℕ | insertCoord c.1.1 k c.2.1 ∈ firstHitIdeal p }.Finite :=
      finite_rayPrefixSet I (firstHitIdeal p) c
    have hfin2 : ((fun m : ℕ ↦ (ψ.val (N + m)) c.1.1) ''
        { m : ℕ | m < n ∧ r m = OrderDual.toDual c }).Finite :=
      ((Set.finite_lt_nat n).subset (t := { m : ℕ | m < n ∧ r m = OrderDual.toDual c })
        fun _ hm ↦ hm.1).image _
    have hdisj : Disjoint { k : ℕ | insertCoord c.1.1 k c.2.1 ∈ firstHitIdeal p }
        ((fun m : ℕ ↦ (ψ.val (N + m)) c.1.1) ''
          { m : ℕ | m < n ∧ r m = OrderDual.toDual c }) := by
      rw [Set.disjoint_left]
      rintro k hk1 ⟨m, ⟨_, hrm⟩, hmk⟩
      obtain ⟨c', hrc', hrc_eq⟩ := hy_ray m
      have hc_eq : c' = c := OrderDual.toDual.injective (hrc_eq.symm.trans hrm)
      subst hc_eq
      obtain ⟨k', hk'⟩ := mem_rayChain.mp (mem_rayChain_of_rayProj_eq_some hrc')
      have hk_eq : k' = k := by
        have := congrFun hk'.symm c'.1.1; simpa [insertCoord_apply_self] using this.trans hmk
      exact hy_notG m (by rwa [hk', hk_eq])
    have hinj_on : Set.InjOn (fun m : ℕ ↦ (ψ.val (N + m)) c.1.1)
        { m : ℕ | m < n ∧ r m = OrderDual.toDual c } := by
      rintro m₁ hm₁ m₂ hm₂ heq
      obtain ⟨c₁, hrc₁, hrc_eq₁⟩ := hy_ray m₁
      obtain ⟨c₂, hrc₂, hrc_eq₂⟩ := hy_ray m₂
      have hc₁ : c₁ = c := OrderDual.toDual.injective (hrc_eq₁.symm.trans hm₁.2)
      have hc₂ : c₂ = c := OrderDual.toDual.injective (hrc_eq₂.symm.trans hm₂.2)
      obtain ⟨k₁, hk₁⟩ := mem_rayChain.mp (mem_rayChain_of_rayProj_eq_some hrc₁)
      obtain ⟨k₂, hk₂⟩ := mem_rayChain.mp (mem_rayChain_of_rayProj_eq_some hrc₂)
      rw [hc₁] at hk₁; rw [hc₂] at hk₂
      have hk_eq : k₁ = k₂ := by
        have h1 : (ψ.val (N + m₁)) c.1.1 = k₁ := by rw [hk₁, insertCoord_apply_self]
        have h2 : (ψ.val (N + m₂)) c.1.1 = k₂ := by rw [hk₂, insertCoord_apply_self]
        dsimp only at heq; omega
      have hψ := ψ.val_injective (hk₁.trans (hk_eq ▸ hk₂.symm))
      omega
    have hcard_img : hfin2.toFinset.card = prefixCount r n (OrderDual.toDual c) := by
      rw [prefixCount_def]
      let S_m := (Finset.range n).filter fun m ↦ r m = OrderDual.toDual c
      have hS_eq : hfin2.toFinset = S_m.image fun m ↦ (ψ.val (N + m)) c.1.1 := by
        ext k
        simp only [Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_image, S_m,
          Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨m, hm, hmk⟩ ↦ ⟨m, hm, hmk⟩, fun ⟨m, hm, hmk⟩ ↦ ⟨m, hm, hmk⟩⟩
      rw [hS_eq, Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦ by
        simp only [Finset.coe_filter, Finset.mem_range, S_m, Set.mem_ofPred_eq] at hm₁ hm₂
        exact hinj_on hm₁ hm₂ heq]
    rw [rayPrefixLen_def, firstHitOffset_def, rayPrefixLen_def, ← hcard_img]
    have htofin : (finite_rayPrefixSet I H c).toFinset = hfin1.toFinset ∪ hfin2.toFinset := by
      ext k; simp only [Set.Finite.mem_toFinset, Finset.mem_union]
      exact Set.ext_iff.mp hset k
    rw [htofin, Finset.card_union_of_disjoint
      (by simpa [Finset.disjoint_left, Set.disjoint_left] using hdisj)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [mem_offsetLatticeSequences, isOffsetLatticeSeq_iff]
    intro a b hba n
    have hle : rayPrefixLen I (ψ.prefixFinLowerSet (N + n)) (OrderDual.ofDual b) ≤
        rayPrefixLen I (ψ.prefixFinLowerSet (N + n)) (OrderDual.ofDual a) :=
      rayPrefixLen_antitone I (ψ.prefixFinLowerSet (N + n)) hba.le
    rw [hprefix_len n (OrderDual.ofDual b), hprefix_len n (OrderDual.ofDual a),
      OrderDual.toDual_ofDual, OrderDual.toDual_ofDual] at hle
    dsimp only [r, N] at hle
    omega
  · intro d'
    let c := OrderDual.ofDual d'
    let L := firstHitOffset I p d'
    let f : ℕ → ℕ := fun j ↦ (ψ.toEquiv.symm ⟨insertCoord c.1.1 (L + j) c.2.1,
      rayChain_subset_ideal I c (insertCoord_mem_rayChain I c _)⟩) - N
    have hf_ge : ∀ j : ℕ, N ≤ ψ.toEquiv.symm ⟨insertCoord c.1.1 (L + j) c.2.1,
        rayChain_subset_ideal I c (insertCoord_mem_rayChain I c _)⟩ := fun j ↦ by
      by_contra! hlt
      have hval_lt := mem_prefixCyl.mp hcyl ⟨_, hlt⟩
      rw [IdealNumbering.val_def] at hval_lt
      have hsub_val : (ψ (ψ.toEquiv.symm ⟨insertCoord c.1.1 (L + j) c.2.1,
          rayChain_subset_ideal I c (insertCoord_mem_rayChain I c _)⟩) : Fin d → ℕ) =
          insertCoord c.1.1 (L + j) c.2.1 :=
        congrArg Subtype.val (ψ.toEquiv.apply_symm_apply _)
      have hmem : insertCoord c.1.1 (L + j) c.2.1 ∈ firstHitIdeal p :=
        mem_firstHitIdeal.mpr ⟨⟨_, hlt⟩, hval_lt.symm.trans hsub_val⟩
      have hlt_L := (insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c (L + j)).mp hmem
      dsimp only [L, c] at hlt_L; rw [firstHitOffset_def] at hlt_L; omega
    have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
      have h1 := hf_ge j₁; have h2 := hf_ge j₂
      dsimp only [f] at heq
      have heq' : ψ.toEquiv.symm ⟨insertCoord c.1.1 (L + j₁) c.2.1,
          rayChain_subset_ideal I c (insertCoord_mem_rayChain I c _)⟩ =
          ψ.toEquiv.symm ⟨insertCoord c.1.1 (L + j₂) c.2.1,
          rayChain_subset_ideal I c (insertCoord_mem_rayChain I c _)⟩ := by omega
      have hval := congrArg (fun x ↦ (ψ x : Fin d → ℕ)) heq'
      simp only [IdealNumbering.apply_symm] at hval
      have hj := (insertCoord_eq_iff c.1.1).mp hval |>.1
      omega
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro m ⟨j, rfl⟩
    have hge := hf_ge j
    have hadd : N + f j = ψ.toEquiv.symm ⟨insertCoord c.1.1 (L + j) c.2.1,
        rayChain_subset_ideal I c (insertCoord_mem_rayChain I c _)⟩ := Nat.add_sub_of_le hge
    have hval : ψ.val (N + f j) = insertCoord c.1.1 (L + j) c.2.1 := by
      rw [hadd, IdealNumbering.val_def]; simp
    have hnotO : ψ.val (N + f j) ∉ overlapLowerSet I := fun hO ↦
      hy_notG (f j) (overlapLowerSet_le_firstHitIdeal p hO)
    have hrp := rayProj_insertCoord_of_notMem_overlap I c (k := L + j) (hval ▸ hnotO)
    exact tailRayProj_eq_of_rayProj (hval ▸ hrp)

/-- Decoding after encoding recovers `x` on `prefixCyl p.1.2 ∩ IdealNumberingSeq I`. -/
theorem encodeSeq_decodeTail_eq {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {p : FirstHitCode I} {x : ℕ → Fin d → ℕ} (hcyl : x ∈ prefixCyl p.1.2)
    (hx : x ∈ IdealNumberingSeq I) :
    encodeSeq I p (decodeTail I p.1.1 x) = x := by
  classical
  obtain ⟨ψ, rfl⟩ := (mem_idealNumberingSeq).mp hx
  let N := p.1.1
  let r := decodeTail I N ψ.val
  have hy_notG : ∀ m : ℕ, ψ.val (N + m) ∉ firstHitIdeal p := fun m hmem ↦ by
    obtain ⟨i, hi⟩ := mem_firstHitIdeal.mp hmem
    have heq := ψ.val_injective ((mem_prefixCyl.mp hcyl i).trans hi)
    have hilt := i.isLt; omega
  funext k
  rcases lt_or_ge k N with hk | hk
  · rw [encodeSeq_lt I p r hk]; exact (mem_prefixCyl.mp hcyl ⟨k, hk⟩).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [encodeSeq_add]
    have hI := ψ.val_mem (N + m)
    have hnotO : ψ.val (N + m) ∉ overlapLowerSet I := fun hO ↦
      hy_notG m (overlapLowerSet_le_firstHitIdeal p hO)
    obtain ⟨c, hc_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hI hnotO
    have hrp : rayProj I (ψ.val (N + m)) = some c :=
      (rayProj_eq_some_iff I _ c).mpr ⟨hI, hnotO, hc_ray⟩
    have hrm : r m = OrderDual.toDual c := tailRayProj_eq_of_rayProj hrp
    obtain ⟨k₀, hk₀⟩ := mem_rayChain.mp hc_ray
    have hL_le : firstHitOffset I p (r m) ≤ k₀ := by
      by_contra! hlt
      rw [hrm, firstHitOffset_def, OrderDual.ofDual_toDual] at hlt
      have hmem : insertCoord c.1.1 k₀ c.2.1 ∈ firstHitIdeal p :=
        (insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c k₀).mpr hlt
      exact hy_notG m (hk₀ ▸ hmem)
    have hcnt_eq : prefixCount r m (r m) = k₀ - firstHitOffset I p (r m) := by
      rw [prefixCount_def, hrm, ← Nat.card_Ico (firstHitOffset I p (OrderDual.toDual c)) k₀]
      refine Finset.card_bij (fun q _ ↦ (ψ.val (N + q)) c.1.1)
        (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun j hj ↦ ?_)
      · obtain ⟨hqm, hrq⟩ := Finset.mem_filter.mp hq
        have hqm' : q < m := Finset.mem_range.mp hqm
        have hnotO_q : ψ.val (N + q) ∉ overlapLowerSet I := fun hO ↦
          hy_notG q (overlapLowerSet_le_firstHitIdeal p hO)
        obtain ⟨c', hc'_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I
          (ψ.val_mem (N + q)) hnotO_q
        have hrp_q : rayProj I (ψ.val (N + q)) = some c' :=
          (rayProj_eq_some_iff I _ c').mpr ⟨ψ.val_mem (N + q), hnotO_q, hc'_ray⟩
        have hc'_eq : c' = c := by
          have := (tailRayProj_eq_of_rayProj hrp_q).symm.trans hrq
          simpa using this
        subst hc'_eq
        obtain ⟨j, hj_eq⟩ := mem_rayChain.mp hc'_ray
        have hj_val : (ψ.val (N + q)) c'.1.1 = j := by rw [hj_eq, insertCoord_apply_self]
        rw [hj_val, Finset.mem_Ico]
        refine ⟨?_, ?_⟩
        · by_contra! hlt
          rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hlt
          exact hy_notG q (hj_eq ▸ (insertCoord_mem_iff_lt_rayPrefixLen I
            (firstHitIdeal p) c' j).mpr hlt)
        · by_contra! hle
          have hle_pt : ψ.val (N + m) ≤ ψ.val (N + q) := by
            rw [hk₀, hj_eq]; exact insertCoord_monotone c'.1.1 hle le_rfl
          rcases eq_or_lt_of_le hle_pt with heq | hlt
          · have := ψ.val_injective heq; omega
          · have hlt_idx := ψ.strictMono_symm
              (Subtype.coe_lt_coe.mp (by simpa only [IdealNumbering.val_def] using hlt))
            simp only [IdealNumbering.symm_apply] at hlt_idx; omega
      · obtain ⟨_, hrq₁⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨_, hrq₂⟩ := Finset.mem_filter.mp hq₂
        have getRay : ∀ q, r q = OrderDual.toDual c →
            ψ.val (N + q) = insertCoord c.1.1 ((ψ.val (N + q)) c.1.1) c.2.1 := fun q hrq ↦ by
          have hnotO_q : ψ.val (N + q) ∉ overlapLowerSet I := fun hO ↦
            hy_notG q (overlapLowerSet_le_firstHitIdeal p hO)
          obtain ⟨c', hc'_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I
            (ψ.val_mem (N + q)) hnotO_q
          have hrp_q : rayProj I (ψ.val (N + q)) = some c' :=
            (rayProj_eq_some_iff I _ c').mpr ⟨ψ.val_mem (N + q), hnotO_q, hc'_ray⟩
          have hc'_eq : c' = c :=
            OrderDual.toDual.injective ((tailRayProj_eq_of_rayProj hrp_q).symm.trans hrq)
          subst hc'_eq
          obtain ⟨j, hj⟩ := mem_rayChain.mp hc'_ray
          have hj_val : (ψ.val (N + q)) c'.1.1 = j := by rw [hj, insertCoord_apply_self]
          rwa [hj_val]
        have hψ := ψ.val_injective ((getRay q₁ hrq₁).trans (heq ▸ (getRay q₂ hrq₂).symm))
        omega
      · obtain ⟨hLj, hjk₀⟩ := Finset.mem_Ico.mp hj
        let z := insertCoord c.1.1 j c.2.1
        have hzI : z ∈ I.1 := rayChain_subset_ideal I c (insertCoord_mem_rayChain I c j)
        let n := ψ.toEquiv.symm ⟨z, hzI⟩
        have hnz : ψ.val n = z := by simp [n, IdealNumbering.val_def]
        have hn_ge : N ≤ n := by
          by_contra! hlt
          have hval_n := mem_prefixCyl.mp hcyl ⟨n, hlt⟩
          have hmem : z ∈ firstHitIdeal p := mem_firstHitIdeal.mpr
            ⟨⟨n, hlt⟩, hval_n.symm.trans hnz⟩
          rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hLj
          exact hLj.not_gt ((insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c j).mp hmem)
        have hn_lt : n < N + m := by
          have hlt_pt : ψ.val n < ψ.val (N + m) := by
            rw [hnz, hk₀]; exact insertCoord_strictMono_left c.1.1 c.2.1 hjk₀
          have h := ψ.strictMono_symm
            (Subtype.coe_lt_coe.mp (by simpa only [IdealNumbering.val_def] using hlt_pt))
          simpa [n] using h
        let q := n - N
        have hq_val : ψ.val (N + q) = z := by rwa [Nat.add_sub_of_le hn_ge]
        have hnotO_q : z ∉ overlapLowerSet I := fun hO ↦
          hy_notG q (hq_val ▸ overlapLowerSet_le_firstHitIdeal p hO)
        have hrq : r q = OrderDual.toDual c := by
          dsimp only [r]; rw [decodeTail_apply, hq_val]
          exact tailRayProj_eq_of_rayProj (rayProj_insertCoord_of_notMem_overlap I c hnotO_q)
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrq⟩,
          by rw [hq_val]; simp [z]⟩
    have hsum_k : firstHitOffset I p (r m) + prefixCount r m (r m) = k₀ := by
      rw [hcnt_eq]; exact Nat.add_sub_of_le (hrm ▸ hL_le)
    dsimp only [N, r] at hrm hsum_k ⊢
    rw [hsum_k, hrm, OrderDual.ofDual_toDual, ← hk₀]

/-- `encodeSeq` maps sequences in `offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p)`
hitting every ray infinitely often into `IdealNumberingSeq I`. -/
theorem encodeSeq_mem_idealNumberingSeq {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {p : FirstHitCode I} {r : ℕ → (RayIndex I)ᵒᵈ}
    (hr_lat : r ∈ offsetLatticeSequences (RayIndex I)ᵒᵈ (firstHitOffset I p))
    (hr_inf : ∀ d' : (RayIndex I)ᵒᵈ, Set.Infinite { m : ℕ | r m = d' }) :
    encodeSeq I p r ∈ IdealNumberingSeq I := by
  classical
  let N := p.1.1
  let x := encodeSeq I p r
  rw [mem_idealNumberingSeq_iff]
  have hx_mem : ∀ n : ℕ, x n ∈ I.1 := fun n ↦ by
    rcases lt_or_ge n N with hn | hn
    · dsimp only [x, N]; rw [encodeSeq_lt I p r hn]
      exact ((isFirstHitPrefix_iff I p.1.2).mp p.2).1 ⟨n, hn⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      dsimp only [x, N]; rw [encodeSeq_add]
      exact rayChain_subset_ideal I (OrderDual.ofDual (r m)) (insertCoord_mem_rayChain _ _ _)
  have hx_notG : ∀ m : ℕ, x (N + m) ∉ firstHitIdeal p := fun m hmem ↦ by
    dsimp only [x, N] at hmem; rw [encodeSeq_add] at hmem
    have hlt := (insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p)
      (OrderDual.ofDual (r m)) _).mp hmem
    rw [← firstHitOffset_def I p (r m)] at hlt
    omega
  have hx_notO : ∀ m : ℕ, x (N + m) ∉ overlapLowerSet I := fun m hO ↦
    hx_notG m (overlapLowerSet_le_firstHitIdeal p hO)
  have hx_ray : ∀ m : ℕ, rayProj I (x (N + m)) = some (OrderDual.ofDual (r m)) := fun m ↦ by
    have hnotO := hx_notO m
    dsimp only [x, N] at hnotO ⊢; rw [encodeSeq_add] at hnotO ⊢
    exact rayProj_insertCoord_of_notMem_overlap I (OrderDual.ofDual (r m)) hnotO
  have hx_inj : ∀ n₁ n₂ : ℕ, n₁ ≠ n₂ → x n₁ ≠ x n₂ := fun n₁ n₂ hne heq ↦ by
    rcases lt_or_ge n₁ N with h1 | h1 <;> rcases lt_or_ge n₂ N with h2 | h2
    · dsimp only [x, N] at heq; rw [encodeSeq_lt I p r h1, encodeSeq_lt I p r h2] at heq
      have hidx := ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.1 heq
      exact hne (congrArg Fin.val hidx)
    · obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le h2
      have hmem : x (N + m₂) ∈ firstHitIdeal p := by
        rw [← heq]; dsimp only [x, N]; rw [encodeSeq_lt I p r h1]
        exact mem_firstHitIdeal.mpr ⟨⟨n₁, h1⟩, rfl⟩
      exact hx_notG m₂ hmem
    · obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hmem : x (N + m₁) ∈ firstHitIdeal p := by
        rw [heq]; dsimp only [x, N]; rw [encodeSeq_lt I p r h2]
        exact mem_firstHitIdeal.mpr ⟨⟨n₂, h2⟩, rfl⟩
      exact hx_notG m₁ hmem
    · obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le h2
      have hray_eq : OrderDual.ofDual (r m₁) = OrderDual.ofDual (r m₂) := by
        have := (hx_ray m₁).symm.trans (heq ▸ hx_ray m₂); exact Option.some.inj this
      have hrm_eq : r m₁ = r m₂ := OrderDual.ofDual.injective hray_eq
      dsimp only [x, N] at heq; rw [encodeSeq_add, encodeSeq_add, hrm_eq] at heq
      have hcnt_eq := ((insertCoord_eq_iff (OrderDual.ofDual (r m₂)).1.1).mp heq).1
      have hm_lt : m₁ < m₂ ∨ m₂ < m₁ := by omega
      rcases hm_lt with hlt | hlt
      · have hstep : prefixCount r (m₁ + 1) (r m₁) = prefixCount r m₁ (r m₁) + 1 := by
          rw [prefixCount_succ]; simp
        have hsucc : prefixCount r m₁ (r m₂) + 1 ≤ prefixCount r m₂ (r m₂) := by
          rw [← hrm_eq, ← hstep]
          exact prefixCount_mono r hlt _
        omega
      · have hstep : prefixCount r (m₂ + 1) (r m₂) = prefixCount r m₂ (r m₂) + 1 := by
          rw [prefixCount_succ]; simp
        have hsucc : prefixCount r m₂ (r m₂) + 1 ≤ prefixCount r m₁ (r m₂) := by
          rw [← hstep]
          exact prefixCount_mono r hlt _
        omega
  have hx_surj : ∀ z : I.1, ∃ n : ℕ, x n = z.1 := by
    rintro ⟨z, hzI⟩
    by_cases hzG : z ∈ firstHitIdeal p
    · obtain ⟨i, hi⟩ := mem_firstHitIdeal.mp hzG
      exact ⟨i.1, by dsimp only [x, N]; rw [encodeSeq_lt I p r i.isLt]; exact hi⟩
    · have hzO : z ∉ overlapLowerSet I := fun hO ↦ hzG (overlapLowerSet_le_firstHitIdeal p hO)
      obtain ⟨c, hc_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hzI hzO
      obtain ⟨k, rfl⟩ := mem_rayChain.mp hc_ray
      have hL_le : firstHitOffset I p (OrderDual.toDual c) ≤ k := by
        by_contra! hlt
        rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hlt
        exact hzG ((insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c k).mpr hlt)
      let j := k - firstHitOffset I p (OrderDual.toDual c)
      let S := { m : ℕ | r m = OrderDual.toDual c }
      have hS_inf : S.Infinite := hr_inf (OrderDual.toDual c)
      have hbij_j : ∃ m ∈ S, prefixCount r m (OrderDual.toDual c) = j := by
        clear hzI hzG hzO hc_ray hL_le
        induction j with
        | zero =>
          obtain ⟨m₀, hm₀⟩ := hS_inf.nonempty
          let M := Nat.find (⟨m₀, hm₀⟩ : ∃ m, m ∈ S)
          have hM_mem : M ∈ S := Nat.find_spec (⟨m₀, hm₀⟩ : ∃ m, m ∈ S)
          refine ⟨M, hM_mem, ?_⟩
          rw [prefixCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m hm hm_eq
          exact Nat.find_min (⟨m₀, hm₀⟩ : ∃ m, m ∈ S) (Finset.mem_range.mp hm) hm_eq
        | succ j ih =>
          obtain ⟨m₁, hm₁, hcnt₁⟩ := ih
          have hex : ∃ m > m₁, m ∈ S := by
            by_contra! hle
            exact hS_inf ((Set.finite_le_nat m₁).subset fun m (hm : m ∈ S) ↦
              not_lt.mp fun hgt ↦ hle m hgt hm)
          let M := Nat.find hex
          have hM_spec := Nat.find_spec hex
          have hcnt_M : prefixCount r M (OrderDual.toDual c) = j + 1 := by
            have hm₁_lt : m₁ + 1 ≤ M := hM_spec.1
            have hm₁_r : r m₁ = OrderDual.toDual c := hm₁
            have hstep : prefixCount r (m₁ + 1) (OrderDual.toDual c) =
                prefixCount r m₁ (OrderDual.toDual c) + 1 := by
              rw [prefixCount_succ, hm₁_r]; simp
            rw [← hcnt₁, ← hstep]
            have heq_f : (Finset.range M).filter (fun s ↦ r s = OrderDual.toDual c) =
                (Finset.range (m₁ + 1)).filter (fun s ↦ r s = OrderDual.toDual c) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_range]
              refine ⟨fun ⟨hsM, hrs⟩ ↦ ⟨?_, hrs⟩, fun ⟨hs1, hrs⟩ ↦ ⟨by omega, hrs⟩⟩
              by_contra! hgt
              exact (Nat.find_min hex hsM) ⟨hgt, hrs⟩
            rw [prefixCount_def, prefixCount_def, heq_f]
          exact ⟨M, hM_spec.2, hcnt_M⟩
      obtain ⟨m, hmS, hcnt_m⟩ := hbij_j
      have hmS' : r m = OrderDual.toDual c := hmS
      refine ⟨N + m, ?_⟩
      dsimp only [x, N]; rw [encodeSeq_add, hmS', OrderDual.ofDual_toDual, hcnt_m,
        show firstHitOffset I p (OrderDual.toDual c) + j = k by omega]
  have hx_mono : ∀ n₁ n₂ : ℕ, x n₁ < x n₂ → n₁ < n₂ := fun n₁ n₂ hlt ↦ by
    rcases lt_or_ge n₁ N with h1 | h1 <;> rcases lt_or_ge n₂ N with h2 | h2
    · dsimp only [x, N] at hlt; rw [encodeSeq_lt I p r h1, encodeSeq_lt I p r h2] at hlt
      exact ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.1 hlt
    · omega
    · obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hmem : x n₂ ∈ firstHitIdeal p := by
        dsimp only [x, N]; rw [encodeSeq_lt I p r h2]
        exact mem_firstHitIdeal.mpr ⟨⟨n₂, h2⟩, rfl⟩
      exact absurd ((firstHitIdeal p).mem_of_le hlt.le hmem) (hx_notG m₁)
    · obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨m₂, rfl⟩ := Nat.exists_eq_add_of_le h2
      have hc_le : OrderDual.ofDual (r m₁) ≤ OrderDual.ofDual (r m₂) :=
        rayProj_le_of_le (hx_ray m₁) (hx_ray m₂) hlt.le
      have hfst : (OrderDual.ofDual (r m₁)).1 = (OrderDual.ofDual (r m₂)).1 :=
        rayIndex_fst_eq_of_le hc_le
      let c₁ := OrderDual.ofDual (r m₁)
      let c₂ := OrderDual.ofDual (r m₂)
      have hk_le : firstHitOffset I p (r m₁) + prefixCount r m₁ (r m₁) ≤
          firstHitOffset I p (r m₂) + prefixCount r m₂ (r m₂) := by
        have hcoord := hlt.le c₁.1.1
        have h1' : x (N + m₁) c₁.1.1 = firstHitOffset I p (r m₁) + prefixCount r m₁ (r m₁) := by
          dsimp only [x, N, c₁]; rw [encodeSeq_add, insertCoord_apply_self]
        have h2' : x (N + m₂) c₁.1.1 = firstHitOffset I p (r m₂) + prefixCount r m₂ (r m₂) := by
          have hc_eq : c₂.1.1 = c₁.1.1 := congrArg Subtype.val hfst.symm
          dsimp only [x, N]; rw [encodeSeq_add]
          dsimp only; rw [← hc_eq, insertCoord_apply_self]
        rw [h1', h2'] at hcoord; exact hcoord
      rcases eq_or_lt_of_le hc_le with heq | hc_lt
      · have hr_eq : r m₁ = r m₂ := OrderDual.ofDual.injective heq
        have hk_lt : firstHitOffset I p (r m₁) + prefixCount r m₁ (r m₁) <
            firstHitOffset I p (r m₂) + prefixCount r m₂ (r m₂) := by
          rcases lt_or_eq_of_le hk_le with h | heq_k
          · exact h
          · exfalso; apply hlt.ne
            dsimp only [x, N]; rw [encodeSeq_add, encodeSeq_add]
            rw [hr_eq] at heq_k ⊢; rw [heq_k]
        rw [hr_eq] at hk_lt
        by_contra! hm_ge
        have hm_le : m₂ ≤ m₁ := by omega
        have := prefixCount_mono r hm_le (r m₂)
        omega
      · have hdual_lt : r m₂ < r m₁ := hc_lt
        by_contra! hm_ge
        have hm_le : m₂ ≤ m₁ := by omega
        rcases hm_le.eq_or_lt with rfl | hm_lt
        · exact absurd rfl hdual_lt.ne
        · have hlat := (isOffsetLatticeSeq_iff _ _).mp (mem_offsetLatticeSequences.mp hr_lat)
            hdual_lt m₁
          have hstep_eq : prefixCount r (m₂ + 1) (r m₂) = prefixCount r m₂ (r m₂) + 1 := by
            rw [prefixCount_succ]; simp
          have hstep : prefixCount r m₂ (r m₂) + 1 ≤ prefixCount r m₁ (r m₂) := by
            rw [← hstep_eq]
            exact prefixCount_mono r hm_lt _
          omega
  exact ⟨hx_mem, hx_surj, hx_inj, hx_mono⟩

/-- Decoding after encoding always recovers `r`. -/
theorem decodeTail_encodeSeq_eq {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {p : FirstHitCode I} {r : ℕ → (RayIndex I)ᵒᵈ} :
    decodeTail I p.1.1 (encodeSeq I p r) = r := by
  funext m
  simp only [decodeTail_apply, encodeSeq_add]
  let c := OrderDual.ofDual (r m)
  have hnotG : insertCoord c.1.1 (firstHitOffset I p (r m) + prefixCount r m (r m)) c.2.1 ∉
      firstHitIdeal p := by
    intro hmem
    have hlt := (insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c _).mp hmem
    rw [← firstHitOffset_def I p (r m)] at hlt
    omega
  have hnotO : insertCoord c.1.1 (firstHitOffset I p (r m) + prefixCount r m (r m)) c.2.1 ∉
      overlapLowerSet I := fun hO ↦ hnotG (overlapLowerSet_le_firstHitIdeal p hO)
  rw [tailRayProj_eq_of_rayProj (rayProj_insertCoord_of_notMem_overlap I c hnotO)]
  exact OrderDual.toDual_ofDual _

/-- Along `x ∈ prefixCyl p.1.2 ∩ IdealNumberingSeq I`, the chain frequency of `rayChain I c` in
`x` matches the empirical frequency of `OrderDual.toDual c` in `decodeTail I p.1.1 x`. -/
theorem hasChainFreq_rayChain_iff_empFreq {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {p : FirstHitCode I} {x : ℕ → Fin d → ℕ} (hcyl : x ∈ prefixCyl p.1.2)
    (hx : x ∈ IdealNumberingSeq I) (c : RayIndex I) (r_val : ℝ) :
    HasChainFreq x (rayChain I c) r_val ↔
      Tendsto (fun n : ℕ ↦ (prefixCount (decodeTail I p.1.1 x) n (OrderDual.toDual c) : ℝ) / n)
        atTop (𝓝 r_val) := by
  classical
  have heq_pre : x = prependPrefix p.1.2 (shiftTail p.1.1 x) :=
    (prependPrefix_shiftTail_eq hcyl).symm
  conv_lhs => rw [heq_pre, hasChainFreq_prependPrefix_iff]
  have hchain_eq : ∀ n : ℕ,
      chainPrefixCount (shiftTail p.1.1 x) n (rayChain I c) =
        prefixCount (decodeTail I p.1.1 x) n (OrderDual.toDual c) := fun n ↦ by
    rw [chainPrefixCount_def, prefixCount_def]
    congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]
    apply and_congr_right; intro _
    have hxI : x (p.1.1 + m) ∈ I.1 := by
      obtain ⟨ψ, rfl⟩ := (mem_idealNumberingSeq).mp hx; exact ψ.val_mem _
    have hxG : x (p.1.1 + m) ∉ firstHitIdeal p := fun hmem ↦ by
      obtain ⟨ψ, rfl⟩ := (mem_idealNumberingSeq).mp hx
      obtain ⟨i, hi⟩ := mem_firstHitIdeal.mp hmem
      have heq := ψ.val_injective ((mem_prefixCyl.mp hcyl i).trans hi)
      have hilt := i.isLt; omega
    have hxO : x (p.1.1 + m) ∉ overlapLowerSet I := fun hO ↦
      hxG (overlapLowerSet_le_firstHitIdeal p hO)
    obtain ⟨c', hc'_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hxI hxO
    have hrp : rayProj I (x (p.1.1 + m)) = some c' :=
      (rayProj_eq_some_iff I _ c').mpr ⟨hxI, hxO, hc'_ray⟩
    simp only [shiftTail_apply, decodeTail_apply, tailRayProj_eq_of_rayProj hrp,
      OrderDual.toDual_inj]
    constructor
    · intro hm_ray
      exact (existsUnique_rayChain_of_mem_sdiff_overlap I hxI hxO).unique hc'_ray hm_ray
    · rintro rfl; exact hc'_ray
  simp only [hasChainFreq_iff, hchain_eq]

/-- Characterization of `prependPrefix W t ∈ IdealNumberingSeq I` for an injective
order-preserving prefix `W` whose range is a lower set `H ⊆ I.1`. -/
theorem prependPrefix_mem_idealNumberingSeq_iff {P : Type*} [PartialOrder P] {I : LowerSet P}
    {M : ℕ} {W : Fin M → P} {H : Set P} (hWI : ∀ i : Fin M, W i ∈ I)
    (hWinj : Function.Injective W) (hWrange : Set.range W = H) (hHlow : IsLowerSet H)
    (hWmono : ∀ ⦃i₁ i₂ : Fin M⦄, W i₁ < W i₂ → i₁ < i₂) (t : ℕ → P) :
    prependPrefix W t ∈ IdealNumberingSeq I ↔
      (∀ k, t k ∈ (I : Set P) \ H) ∧ (∀ z ∈ (I : Set P) \ H, ∃ k, t k = z) ∧
        Function.Injective t ∧ (∀ ⦃k₁ k₂⦄, t k₁ < t k₂ → k₁ < k₂) := by
  rw [mem_idealNumberingSeq_iff]
  constructor
  · rintro ⟨hmem, hsurj, hinj, hmono⟩
    refine ⟨fun k ↦ ⟨by simpa using hmem (M + k), fun hkH ↦ ?_⟩,
      fun z ⟨hzI, hzH⟩ ↦ ?_, fun k₁ k₂ heq ↦ ?_, fun k₁ k₂ hlt ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hWrange ▸ hkH
      have h0 : prependPrefix W t (M + k) = prependPrefix W t i := by
        rw [prependPrefix_add, prependPrefix_fin]; exact hi.symm
      have := by_contra fun hne : M + k ≠ i.1 ↦ hinj _ _ hne h0
      have := i.isLt; omega
    · obtain ⟨n, hn⟩ := hsurj ⟨z, hzI⟩
      rcases lt_or_ge n M with hn_lt | hn_ge
      · exact absurd (hWrange ▸ ⟨⟨n, hn_lt⟩, by simpa [prependPrefix_of_lt _ _ hn_lt] using hn⟩)
          hzH
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn_ge
        exact ⟨k, by simpa using hn⟩
    · have h0 : prependPrefix W t (M + k₁) = prependPrefix W t (M + k₂) := by simpa using heq
      by_contra! hne
      exact hinj _ _ (by omega) h0
    · have hlt' : prependPrefix W t (M + k₁) < prependPrefix W t (M + k₂) := by simpa using hlt
      have := hmono _ _ hlt'; omega
  · rintro ⟨ht_mem, ht_surj, ht_inj, ht_mono⟩
    refine ⟨fun n ↦ ?_, fun ⟨z, hzI⟩ ↦ ?_, fun n₁ n₂ hne heq ↦ ?_, fun n₁ n₂ hlt ↦ ?_⟩
    · rcases lt_or_ge n M with hn | hn
      · simp only [prependPrefix_of_lt W t hn]; exact hWI ⟨n, hn⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        simpa using (ht_mem k).1
    · by_cases hzH : z ∈ H
      · obtain ⟨i, hi⟩ := hWrange ▸ hzH
        exact ⟨i.1, by simpa [prependPrefix_of_lt W t i.isLt] using hi⟩
      · obtain ⟨k, hk⟩ := ht_surj z ⟨hzI, hzH⟩
        exact ⟨M + k, by simpa using hk⟩
    · rcases lt_or_ge n₁ M with h1 | h1 <;> rcases lt_or_ge n₂ M with h2 | h2
      · simp only [prependPrefix_of_lt W t h1, prependPrefix_of_lt W t h2] at heq
        exact hne (congrArg Fin.val (hWinj heq))
      · obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le h2
        simp only [prependPrefix_of_lt W t h1, prependPrefix_add] at heq
        exact absurd (hWrange ▸ ⟨⟨n₁, h1⟩, heq⟩) (ht_mem k₂).2
      · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le h1
        simp only [prependPrefix_add, prependPrefix_of_lt W t h2] at heq
        exact absurd (hWrange ▸ ⟨⟨n₂, h2⟩, heq.symm⟩) (ht_mem k₁).2
      · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le h1
        obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le h2
        simp only [prependPrefix_add] at heq
        exact hne (congrArg (M + ·) (ht_inj heq))
    · rcases lt_or_ge n₁ M with h1 | h1 <;> rcases lt_or_ge n₂ M with h2 | h2
      · simp only [prependPrefix_of_lt W t h1, prependPrefix_of_lt W t h2] at hlt
        exact hWmono hlt
      · omega
      · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le h1
        simp only [prependPrefix_add, prependPrefix_of_lt W t h2] at hlt
        have hmemH : W ⟨n₂, h2⟩ ∈ H := hWrange ▸ ⟨⟨n₂, h2⟩, rfl⟩
        exact absurd (hHlow hlt.le hmemH) (ht_mem k₁).2
      · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le h1
        obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le h2
        simp only [prependPrefix_add] at hlt
        exact Nat.add_lt_add_left (ht_mono hlt) M

end TailRayBijection

end Papers.arxiv_2210_08543

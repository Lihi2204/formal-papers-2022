module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaorong He, Zhongqiang Yang, Dongsheng
   Zhao, "Quasiexact posets and the moderate meet-continuity", arXiv:2211.14707v2,
   https://arxiv.org/abs/2211.14707, DOI: https://doi.org/10.46298/entics.10383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.ScottProduct
public import Papers.arxiv_2211_14707.Quasiexact

/-!
# Johnstone's Dcpo as a Non-Sober, Non-Quasicontinuous Weak Domain

This module formalizes Example 3.16 of Zhaorong He, Zhongqiang Yang,
and Dongsheng Zhao, *Quasiexact posets and the moderate meet-continuity* (ENTICS, 2023), on the
canonical carrier `Topology.JohnstoneDcpo`, under standard Lean axioms.

## Main declarations

- `JohnstonePoset`: re-export of `Topology.JohnstoneDcpo`
  ($\mathbb{J} = \mathbb{N} \times (\mathbb{N} \cup \{\omega\})$).
- `johnstone_weakWayBelowIio_coe`, `johnstone_weakWayBelowIio_top`,
  `johnstone_isLUB_weakWayBelow_coe`, `johnstone_isLUB_weakWayBelow_top`: characterization of
  $\dda_w(m, n) = \da(m, n)$ and $\dda_w(m, \omega) = \{(m, n) : n \in \mathbb{N}\}$ and their
  suprema.
- `johnstone_isDirectedComplete`, `johnstone_isExact`, `johnstone_isWeaklyIncreasing`,
  `johnstone_isWeakDomain`, `johnstone_isQuasiexact`: $\mathbb{J}$ is a weak domain (hence a
  quasiexact dcpo with $\ll_w$ weakly increasing).
- `johnstone_not_quasiSober_withScott`, `johnstone_not_isQuasicontinuous`: the Scott space
  $\Sigma(\mathbb{J})$ is not sober, so $\mathbb{J}$ is not quasicontinuous.

## Source correspondence

- Section 3 (`\label{Johnstone space}`, Example 3.16):
  `JohnstonePoset`, `johnstone_weakWayBelowIio_coe`, `johnstone_weakWayBelowIio_top`,
  `johnstone_isLUB_weakWayBelow_coe`, `johnstone_isLUB_weakWayBelow_top`,
  `johnstone_isDirectedComplete`, `johnstone_isExact`, `johnstone_isWeaklyIncreasing`,
  `johnstone_isWeakDomain`, `johnstone_isQuasiexact`, `johnstone_not_quasiSober_withScott`,
  `johnstone_not_isQuasicontinuous`.
-/

public section

namespace Papers.arxiv_2211_14707

open Set Order Topology PaperLib PaperLib.Order

namespace JohnstonePoset

private lemma col_chain_directedOn (m : ℕ) :
    DirectedOn (· ≤ ·) {p : JohnstonePoset | ∃ n : ℕ, p = ⟨m, WithTop.some n⟩} := by
  rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
  exact ⟨⟨m, WithTop.some (max n₁ n₂)⟩, ⟨max n₁ n₂, rfl⟩,
    Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left n₁ n₂)⟩,
    Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right n₁ n₂)⟩⟩

private lemma col_chain_isLUB (m : ℕ) :
    IsLUB {p : JohnstonePoset | ∃ n : ℕ, p = ⟨m, WithTop.some n⟩} ⟨m, ⊤⟩ := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact Or.inl ⟨rfl, le_top⟩, fun u hu ↦ ?_⟩
  rcases u with ⟨b, w⟩
  cases w with
  | top =>
    rcases hu ⟨b + 1, rfl⟩ with ⟨hmb, _⟩ | ⟨_, hle⟩
    · exact Or.inl ⟨hmb, le_rfl⟩
    · exact False.elim ((Nat.lt_succ_self b).not_ge (WithTop.coe_le_coe.mp hle))
  | coe r =>
    rcases hu ⟨r + 1, rfl⟩ with ⟨_, hle⟩ | ⟨h_top, _⟩
    · exact False.elim ((Nat.lt_succ_self r).not_ge (WithTop.coe_le_coe.mp hle))
    · exact False.elim (WithTop.coe_ne_top h_top)

private lemma weakWayBelow_coe_self (m n : ℕ) :
    WeakWayBelow (⟨m, WithTop.some n⟩ : JohnstonePoset) ⟨m, WithTop.some n⟩ := by
  classical
  intro D hDne _ hDlub
  by_cases hmem : (⟨m, WithTop.some n⟩ : JohnstonePoset) ∈ D
  · exact ⟨⟨m, WithTop.some n⟩, hmem, le_rfl⟩
  · have hn_pos : 0 < n := by
      obtain ⟨d, hdD⟩ := hDne
      rcases d with ⟨df, ds⟩
      rcases hDlub.1 hdD with ⟨hdf, hds⟩ | ⟨htop_n, _⟩
      · cases ds with
        | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hds))
        | coe k =>
          have hkn : k ≤ n := WithTop.coe_le_coe.mp hds
          by_contra hn0
          apply hmem
          have h_eq : (⟨df, WithTop.some k⟩ : JohnstonePoset) = ⟨m, WithTop.some n⟩ := by
            congr; omega
          exact h_eq ▸ hdD
      · exact False.elim (WithTop.coe_ne_top htop_n)
    have hle : (⟨m, WithTop.some n⟩ : JohnstonePoset) ≤ ⟨m, WithTop.some (n - 1)⟩ :=
      hDlub.2 fun d hdD ↦ by
        rcases hDlub.1 hdD with ⟨hdf, hds⟩ | ⟨htop_n, _⟩
        · rcases d with ⟨df, ds⟩
          cases ds with
          | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hds))
          | coe k =>
            have hkn : k < n := lt_of_le_of_ne (WithTop.coe_le_coe.mp hds) fun h ↦ by
              apply hmem
              have hd_eq : (⟨df, WithTop.some k⟩ : JohnstonePoset) = ⟨m, WithTop.some n⟩ := by
                congr
              exact hd_eq ▸ hdD
            exact Or.inl ⟨hdf, WithTop.coe_le_coe.mpr (Nat.le_sub_one_of_lt hkn)⟩
        · exact False.elim (WithTop.coe_ne_top htop_n)
    rcases hle with ⟨_, hnn⟩ | ⟨htop_n, _⟩
    · have : n ≤ n - 1 := WithTop.coe_le_coe.mp hnn
      omega
    · exact False.elim (WithTop.coe_ne_top htop_n)

private lemma weakWayBelow_coe_top (m n : ℕ) :
    WeakWayBelow (⟨m, WithTop.some n⟩ : JohnstonePoset) ⟨m, ⊤⟩ := by
  classical
  intro D _ _ hDlub
  by_cases hmem : (⟨m, ⊤⟩ : JohnstonePoset) ∈ D
  · exact ⟨⟨m, ⊤⟩, hmem, Or.inl ⟨rfl, le_top⟩⟩
  · by_contra! hmiss
    have hle : (⟨m, ⊤⟩ : JohnstonePoset) ≤ ⟨max m n + 1, ⊤⟩ := hDlub.2 fun d hdD ↦ by
      refine Or.inr ⟨rfl, ?_⟩
      rcases hDlub.1 hdD with ⟨hdf, _⟩ | ⟨_, hd_m⟩
      · rcases d with ⟨df, ds⟩
        cases ds with
        | top =>
          apply False.elim (hmem _)
          have hd_eq : (⟨df, ⊤⟩ : JohnstonePoset) = ⟨m, ⊤⟩ := by congr
          exact hd_eq ▸ hdD
        | coe k =>
          have hkn : k ≤ n := by
            by_contra hnk
            have hnk' : n ≤ k := Nat.le_of_not_ge hnk
            exact hmiss ⟨df, WithTop.some k⟩ hdD
              (Or.inl ⟨hdf.symm, WithTop.coe_le_coe.mpr hnk'⟩)
          exact WithTop.coe_le_coe.mpr (hkn.trans ((le_max_right m n).trans (Nat.le_succ _)))
      · exact hd_m.trans
          (WithTop.coe_le_coe.mpr ((le_max_left m n).trans (Nat.le_succ _)))
    rcases hle with ⟨hm_eq, _⟩ | ⟨_, htop_le⟩
    · dsimp only at hm_eq
      have : m ≤ max m n := le_max_left m n
      omega
    · exact WithTop.coe_ne_top (top_le_iff.mp htop_le)

end JohnstonePoset

/-- In `JohnstonePoset`,
`Order.weakWayBelowIio ⟨m, WithTop.some n⟩ = Set.Iic ⟨m, WithTop.some n⟩`. -/
theorem johnstone_weakWayBelowIio_coe (m n : ℕ) :
    Order.weakWayBelowIio (⟨m, WithTop.some n⟩ : JohnstonePoset) =
      Set.Iic ⟨m, WithTop.some n⟩ := by
  ext p
  simp only [Order.mem_weakWayBelowIio_iff, mem_Iic]
  exact ⟨fun h ↦ h.le, fun h ↦ (JohnstonePoset.weakWayBelow_coe_self m n).mono_left h⟩

/-- In `JohnstonePoset`, `Order.weakWayBelowIio ⟨m, ⊤⟩ = {⟨m, WithTop.some n⟩ | n : ℕ}`. -/
theorem johnstone_weakWayBelowIio_top (m : ℕ) :
    Order.weakWayBelowIio (⟨m, ⊤⟩ : JohnstonePoset) =
      {p : JohnstonePoset | ∃ n : ℕ, p = ⟨m, WithTop.some n⟩} := by
  ext p
  simp only [Order.mem_weakWayBelowIio_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hDm_ne : {q : JohnstonePoset | ∃ n : ℕ, q = ⟨m, WithTop.some n⟩}.Nonempty :=
      ⟨⟨m, WithTop.some 0⟩, ⟨0, rfl⟩⟩
    obtain ⟨_, ⟨k, rfl⟩, hpk⟩ := (Order.weakWayBelow_iff.mp h)
      hDm_ne (JohnstonePoset.col_chain_directedOn m) (JohnstonePoset.col_chain_isLUB m)
    rcases hpk with ⟨hpf, hps⟩ | ⟨htop_k, _⟩
    · rcases p with ⟨pf, ps⟩
      cases ps with
      | top => exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hps))
      | coe n =>
        dsimp only at hpf
        subst hpf
        exact ⟨n, rfl⟩
    · exact False.elim (WithTop.coe_ne_top htop_k)
  · rintro ⟨n, rfl⟩
    exact JohnstonePoset.weakWayBelow_coe_top m n

/-- In `JohnstonePoset`, `⟨m, WithTop.some n⟩` is the least upper bound of
`Order.weakWayBelowIio ⟨m, WithTop.some n⟩`. -/
theorem johnstone_isLUB_weakWayBelow_coe (m n : ℕ) :
    IsLUB (Order.weakWayBelowIio (⟨m, WithTop.some n⟩ : JohnstonePoset)) ⟨m, WithTop.some n⟩ := by
  rw [johnstone_weakWayBelowIio_coe]
  exact isLUB_Iic

/-- In `JohnstonePoset`, `⟨m, ⊤⟩` is the least upper bound of
`Order.weakWayBelowIio ⟨m, ⊤⟩`. -/
theorem johnstone_isLUB_weakWayBelow_top (m : ℕ) :
    IsLUB (Order.weakWayBelowIio (⟨m, ⊤⟩ : JohnstonePoset)) ⟨m, ⊤⟩ := by
  rw [johnstone_weakWayBelowIio_top]
  exact JohnstonePoset.col_chain_isLUB m

/-- `JohnstonePoset` is a directed-complete partial order. -/
theorem johnstone_isDirectedComplete : Order.IsDirectedComplete JohnstonePoset :=
  inferInstance

/-- `JohnstonePoset` is an exact poset. -/
theorem johnstone_isExact : Order.IsExact JohnstonePoset where
  nonempty_weakWayBelow p := by
    rcases p with ⟨m, w⟩
    cases w with
    | top => rw [johnstone_weakWayBelowIio_top]; exact ⟨⟨m, WithTop.some 0⟩, ⟨0, rfl⟩⟩
    | coe n => rw [johnstone_weakWayBelowIio_coe]; exact ⟨⟨m, WithTop.some n⟩, mem_Iic.mpr le_rfl⟩
  directedOn_weakWayBelow p := by
    rcases p with ⟨m, w⟩
    cases w with
    | top => rw [johnstone_weakWayBelowIio_top]; exact JohnstonePoset.col_chain_directedOn m
    | coe n =>
      rw [johnstone_weakWayBelowIio_coe]
      exact fun _ ha _ hb ↦ ⟨⟨m, WithTop.some n⟩, mem_Iic.mpr le_rfl, ha, hb⟩
  isLUB_weakWayBelow p := by
    rcases p with ⟨m, w⟩
    cases w with
    | top => exact johnstone_isLUB_weakWayBelow_top m
    | coe n => exact johnstone_isLUB_weakWayBelow_coe m n

/-- The weak way-below relation on `JohnstonePoset` is weakly increasing. -/
theorem johnstone_isWeaklyIncreasing : Order.IsWeaklyIncreasing JohnstonePoset where
  weakWayBelow_of_le_of_weakWayBelow x y z u hxy hyz hzu := by
    rcases z with ⟨m, w⟩
    cases w with
    | top =>
      have huz : u = ⟨m, ⊤⟩ := by
        rcases hzu.le with ⟨hmf, hms⟩ | ⟨_, hmu⟩
        · cases u; exact Topology.JohnstoneDcpo.ext hmf.symm (top_le_iff.mp hms)
        · exact False.elim (WithTop.coe_ne_top (top_le_iff.mp hmu))
      subst huz
      have hmem : (⟨m, ⊤⟩ : JohnstonePoset) ∈ Order.weakWayBelowIio ⟨m, ⊤⟩ := hzu
      rw [johnstone_weakWayBelowIio_top] at hmem
      obtain ⟨n, hn⟩ := hmem
      exact absurd (congrArg Topology.JohnstoneDcpo.snd hn) WithTop.coe_ne_top.symm
    | coe n =>
      rw [← Order.mem_weakWayBelowIio_iff, johnstone_weakWayBelowIio_coe]
      exact hxy.le.trans hyz

/-- `JohnstonePoset` is a weak domain. -/
theorem johnstone_isWeakDomain : Order.IsWeakDomain JohnstonePoset :=
  { toIsDirectedComplete := johnstone_isDirectedComplete
    toIsExact := johnstone_isExact
    toIsWeaklyIncreasing := johnstone_isWeaklyIncreasing }

/-- `JohnstonePoset` is quasiexact. -/
theorem johnstone_isQuasiexact : IsQuasiexact JohnstonePoset :=
  let _ : Order.IsWeakDomain JohnstonePoset := johnstone_isWeakDomain
  IsQuasiexact.of_isWeakDomain JohnstonePoset

/-- The Scott topology on `JohnstonePoset` is not quasi-sober: the entire space `Set.univ` is
irreducible yet has no generic point. -/
theorem johnstone_not_quasiSober_withScott :
    ¬ QuasiSober (Topology.WithScott JohnstonePoset) := by
  intro hQS
  have hIrr : IsIrreducible (univ : Set (Topology.WithScott JohnstonePoset)) := by
    refine ⟨⟨Topology.WithScott.toScott ⟨0, WithTop.some 0⟩, trivial⟩,
      fun U V hU hV ⟨p, _, hpU⟩ ⟨q, _, hqV⟩ ↦ ?_⟩
    have hUup : IsUpperSet U := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hU
    have hVup : IsUpperSet V := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hV
    let p₀ : JohnstonePoset := Topology.WithScott.ofScott p
    let q₀ : JohnstonePoset := Topology.WithScott.ofScott q
    have hp_top : Topology.WithScott.toScott (⟨p₀.fst, ⊤⟩ : JohnstonePoset) ∈ U :=
      hUup (Or.inl ⟨rfl, le_top⟩ : p ≤ Topology.WithScott.toScott ⟨p₀.fst, ⊤⟩) hpU
    have hq_top : Topology.WithScott.toScott (⟨q₀.fst, ⊤⟩ : JohnstonePoset) ∈ V :=
      hVup (Or.inl ⟨rfl, le_top⟩ : q ≤ Topology.WithScott.toScott ⟨q₀.fst, ⊤⟩) hqV
    let tS : TopologicalSpace (Topology.WithScott JohnstonePoset) := inferInstance
    have hIS : @Topology.IsScott (Topology.WithScott JohnstonePoset) univ _ tS := ⟨rfl⟩
    have h_hit_col : ∀ {W : Set (Topology.WithScott JohnstonePoset)}, IsOpen W → ∀ f : ℕ,
        Topology.WithScott.toScott (⟨f, ⊤⟩ : JohnstonePoset) ∈ W →
        ∃ m : ℕ, Topology.WithScott.toScott (⟨f, WithTop.some m⟩ : JohnstonePoset) ∈ W := by
      intro W hW f hfW
      let Df : Set (Topology.WithScott JohnstonePoset) :=
        Topology.WithScott.toScott '' {r : JohnstonePoset | ∃ n : ℕ, r = ⟨f, WithTop.some n⟩}
      have hDf_ne : Df.Nonempty := ⟨_, ⟨⟨f, WithTop.some 0⟩, ⟨0, rfl⟩, rfl⟩⟩
      have hDf_dir : DirectedOn (· ≤ ·) Df :=
        directedOn_image.mpr (JohnstonePoset.col_chain_directedOn f)
      have hDf_lub : IsLUB Df (Topology.WithScott.toScott ⟨f, ⊤⟩) :=
        ⟨by rintro _ ⟨r, hr, rfl⟩; exact (JohnstonePoset.col_chain_isLUB f).1 hr,
         fun u hu ↦ (JohnstonePoset.col_chain_isLUB f).2 fun r hr ↦ hu ⟨r, hr, rfl⟩⟩
      obtain ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, hmW⟩ :=
        ((@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
          (Topology.WithScott JohnstonePoset) univ _ tS W hIS).mp hW).2
          (mem_univ Df) hDf_ne hDf_dir hDf_lub hfW
      exact ⟨m, hmW⟩
    obtain ⟨m, hmU⟩ := h_hit_col hU p₀.fst hp_top
    obtain ⟨n, hnV⟩ := h_hit_col hV q₀.fst hq_top
    let w : Topology.WithScott JohnstonePoset := Topology.WithScott.toScott ⟨max m n, ⊤⟩
    have hmw : Topology.WithScott.toScott (⟨p₀.fst, WithTop.some m⟩ : JohnstonePoset) ≤ w :=
      (Or.inr ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left m n)⟩ :
        (⟨p₀.fst, WithTop.some m⟩ : JohnstonePoset) ≤ ⟨max m n, ⊤⟩)
    have hnw : Topology.WithScott.toScott (⟨q₀.fst, WithTop.some n⟩ : JohnstonePoset) ≤ w :=
      (Or.inr ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right m n)⟩ :
        (⟨q₀.fst, WithTop.some n⟩ : JohnstonePoset) ≤ ⟨max m n, ⊤⟩)
    exact ⟨w, trivial, hUup hmw hmU, hVup hnw hnV⟩
  obtain ⟨x, hx⟩ := @QuasiSober.sober (Topology.WithScott JohnstonePoset) _ hQS univ
    hIrr isClosed_univ
  rw [isGenericPoint_def, Topology.IsScott.closure_singleton] at hx
  let x₀ : JohnstonePoset := Topology.WithScott.ofScott x
  have hmem : Topology.WithScott.toScott (⟨x₀.fst + 1, ⊤⟩ : JohnstonePoset) ∈ Iic x :=
    hx.symm ▸ mem_univ _
  rcases hmem with ⟨hfst, _⟩ | ⟨_, htop_le⟩
  · exact Nat.not_succ_le_self x₀.fst (le_of_eq hfst)
  · exact WithTop.coe_ne_top (top_le_iff.mp htop_le)

/-- `JohnstonePoset` is not quasicontinuous: any finite set `F` with
`Order.SetWayBelow F {⟨0, WithTop.some 0⟩}` must contain an element with first coordinate `m`
for every `m : ℕ`, which is impossible for finite `F`. -/
theorem johnstone_not_isQuasicontinuous :
    ¬ Order.IsQuasicontinuous JohnstonePoset := by
  intro hQC
  obtain ⟨ℱ, ⟨F, hF⟩, hFprop, _, _⟩ :=
    (Order.isQuasicontinuous_iff.mp hQC) (⟨0, WithTop.some 0⟩ : JohnstonePoset)
  obtain ⟨_, hFfin, hFwb⟩ := hFprop F hF
  have huniv : (univ : Set ℕ) ⊆ Topology.JohnstoneDcpo.fst '' F := by
    intro m _
    have hDm_ne : {q : JohnstonePoset | ∃ n : ℕ, q = ⟨m, WithTop.some n⟩}.Nonempty :=
      ⟨⟨m, WithTop.some 0⟩, ⟨0, rfl⟩⟩
    have hle0 : (⟨0, WithTop.some 0⟩ : JohnstonePoset) ≤ ⟨m, ⊤⟩ :=
      Or.inr ⟨rfl, WithTop.coe_le_coe.mpr (Nat.zero_le m)⟩
    obtain ⟨_, ⟨n, rfl⟩, hmn⟩ := hFwb ⟨m, ⊤⟩ hDm_ne (JohnstonePoset.col_chain_directedOn m)
      (JohnstonePoset.col_chain_isLUB m) ⟨⟨0, WithTop.some 0⟩, rfl, hle0⟩
    obtain ⟨f, hfF, hfm⟩ := mem_upperClosure.mp hmn
    rcases hfm with ⟨hffst, _⟩ | ⟨htop_n, _⟩
    · exact ⟨f, hfF, hffst⟩
    · exact False.elim (WithTop.coe_ne_top htop_n)
  exact Set.infinite_univ ((hFfin.image Topology.JohnstoneDcpo.fst).subset huniv)

end Papers.arxiv_2211_14707

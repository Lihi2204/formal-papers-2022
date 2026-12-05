module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornALCHOIQ
public import Papers.arxiv_2203_09361.HornALCHOIQAPI
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFoundedSet

/-!
# Soundness of Horn-ALCHOIQ Query Filtration

This module proves that every non-`bad` filtration match in the 3-colored canonical model `C_O`
lifts into every first-order model `I` of `s ∪ T` (`ucqMatchCO_sound`).
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Soundness of Filtration: `UCQMatchCO → EntailsUCQ` -/

private theorem roleTr_target_anon_roles {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {s : State} {O' : Finset ℕ}
    {j : Fin T.roles.length} {x : COElem T.concepts.length T.roles.length} {R Y c}
    (h1 : RoleTr T s O' j x (.anon R Y c))
    (h2 : ¬ RoleTr T s O' (T.invFin j) (.anon R Y c) x) :
    SatFact T s O' (.roles R x.node (.anon Y)) ∧ j ∈ R := by
  cases h1 with
  | named_to_anon _ hR _ hj => exact ⟨hR, hj⟩
  | anon_to_anon_inc _ hS _ hj _ => exact ⟨hS, hj⟩
  | anon_to_anon_same _ hS _ hj _ => exact ⟨hS, hj⟩
  | anon_to_named_inv hprev hr hnz =>
    rw [T.invFin_invFin hwf] at h2
    exact False.elim (h2 (RoleTr.anon_to_named hprev hr hnz))

private theorem roleTr_target_named_inv {T : HornALCHOIQTBox} {hwf : T.WellFormed}
    {s : State} {O' : Finset ℕ} {j : Fin T.roles.length}
    {x : COElem T.concepts.length T.roles.length} {u}
    (h : RoleTr T s O' j x (.named u)) :
    RoleTr T s O' (T.invFin j) (.named u) x := by
  cases h with
  | named_named hu hr hv => exact RoleTr.named_named_inv hu hr hv
  | named_named_inv hu hr hv =>
    rw [T.invFin_invFin hwf]; exact RoleTr.named_named hu hr hv
  | anon_to_named hprev hr hnz => exact RoleTr.anon_to_named_inv hprev hr hnz

private theorem roleTr_both_sound {Δ : Type*} [Nonempty Δ] (T : HornALCHOIQTBox)
    (hwf : T.WellFormed) (s : State) (O' : Finset ℕ) (I : Interpretation Δ)
    (hs : I.satisfiesState s) (hT : I.satisfiesTBox T.toTBox)
    {j : Fin T.roles.length} {x y : COElem T.concepts.length T.roles.length}
    (h1 : RoleTr T s O' j x y) (h2 : RoleTr T s O' (T.invFin j) y x)
    {dx dy : Δ} (hdx : Realizes T I x.node dx) (hdy : Realizes T I y.node dy) :
    I.interp (rolePred (T.roles.get j)) [dx, dy] := by
  obtain ⟨hinv, _⟩ := (satisfies_hornALCHOIQ_iff I T).mp hT
  cases x with
  | named u =>
    cases y with
    | named v =>
      cases h1 with
      | named_named hu hr hv =>
        obtain ⟨x0, hx0⟩ := satFact_sound T hwf s O' I hs hT hu
        obtain ⟨y0, hy0⟩ := satFact_sound T hwf s O' I hs hT hv
        obtain ⟨_, hrel⟩ := satFact_sound T hwf s O' I hs hT hr
        obtain ⟨y', hy', hxy'⟩ := hrel dx hdx
        have hy_eq : y' = dy := ((hy0 y').mp hy').trans ((hy0 dy).mp hdy).symm
        rwa [← hy_eq]
      | named_named_inv hu hr hv =>
        obtain ⟨x0, hx0⟩ := satFact_sound T hwf s O' I hs hT hu
        obtain ⟨y0, hy0⟩ := satFact_sound T hwf s O' I hs hT hv
        obtain ⟨_, hrel⟩ := satFact_sound T hwf s O' I hs hT hr
        obtain ⟨x', hx', hyx'⟩ := hrel dy hdy
        have hx_eq : x' = dx := ((hy0 x').mp hx').trans ((hy0 dx).mp hdx).symm
        subst hx_eq
        rw [T.get_invFin hwf]
        exact hinv _ (List.get_mem _ _) dy x' hyx'
    | anon R Y c =>
      generalize hj' : T.invFin j = j' at h2
      cases h2 with
      | anon_to_named _ hr hnz =>
        obtain ⟨x0, hx0⟩ := satFact_sound T hwf s O' I hs hT hnz
        obtain ⟨_, hrel⟩ := satFact_sound T hwf s O' I hs hT hr
        obtain ⟨x', hx', hyx'⟩ := hrel dy hdy
        have hx_eq : x' = dx := ((hx0 x').mp hx').trans ((hx0 dx).mp hdx).symm
        subst hx_eq
        rw [← hj'] at hyx'
        have h := hinv _ (List.get_mem _ _) dy x' hyx'
        rw [T.get_invFin hwf, invRole_invRole] at h
        exact h
  | anon R X c =>
    cases y with
    | named v =>
      cases h1 with
      | anon_to_named _ hr hnz =>
        obtain ⟨y0, hy0⟩ := satFact_sound T hwf s O' I hs hT hnz
        obtain ⟨_, hrel⟩ := satFact_sound T hwf s O' I hs hT hr
        obtain ⟨y', hy', hxy'⟩ := hrel dx hdx
        have hy_eq : y' = dy := ((hy0 y').mp hy').trans ((hy0 dy).mp hdy).symm
        rwa [← hy_eq]
    | anon R₂ X₂ c₂ =>
      exact False.elim (roleTr_anon_asymm h1 h2)

private theorem filtReach_trans {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} {cq : CQ}
    {V : Fin cq.terms.length → COElem T.concepts.length T.roles.length}
    {a b c : Fin cq.terms.length}
    (h1 : FiltReach T s O' cq V a b) (h2 : FiltReach T s O' cq V b c) :
    FiltReach T s O' cq V a c := by
  induction h2 generalizing a with
  | base he => exact FiltReach.step h1 he
  | eq_r _ heq ih => exact FiltReach.eq_r (ih h1) heq
  | eq_l _ heq ih => exact ih (FiltReach.eq_r h1 (FiltEqual.symm heq))
  | step _ he ih => exact FiltReach.step (ih h1) he

/-- **Soundness of Horn-ALCHOIQ Filtration**: every `UCQMatchCO` witnesses open-world entailment
in every model `I` of `s ∪ T`. -/
theorem ucqMatchCO_sound (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (s : State) (O' : Finset ℕ) (θ : ℕ → ℕ) (uq : UCQ)
    (hmatch : UCQMatchCO T s O' θ uq) :
    EntailsUCQ s T.toTBox θ uq := by
  intro Δ hne I hs hT
  rcases hmatch with hbot | ⟨cq, hcq, V, ⟨hVfree, hVact, hVatoms⟩, hnbad⟩
  · exact False.elim (satFact_sound T hwf s O' I hs hT hbot)
  · refine ⟨cq, hcq, ?_⟩
    classical
    -- Acyclicity and `COEq` compatibility from `¬ FiltBad`
    have hno_cyc : ∀ i, ¬ FiltReach T s O' cq V i i := fun i hi => hnbad (Or.inl ⟨i, hi⟩)
    have heq_co : ∀ i j, FiltEqual T s O' cq V i j → COEq T s O' (V i) (V j) := by
      intro i j hij
      by_contra hne_co
      exact hnbad (Or.inr (Or.inl ⟨i, j, hij, hne_co⟩))
    -- Every vertex `i` has well-founded ancestor relation `FiltReach · i`
    have hwf_reach :
        WellFounded (fun a b : Fin cq.terms.length => FiltReach T s O' cq V a b) := by
      have : IsTrans (Fin cq.terms.length) (fun a b => FiltReach T s O' cq V a b) :=
        ⟨fun _ _ _ h1 h2 => filtReach_trans h1 h2⟩
      have : Std.Irrefl (fun a b : Fin cq.terms.length => FiltReach T s O' cq V a b) :=
        ⟨fun i h => hno_cyc i h⟩
      exact Finite.wellFounded_of_trans_of_irrefl _
    -- Every active `COElem` is inhabited in `I`
    have hinhab : ∀ i : Fin cq.terms.length, ∃ d : Δ, Realizes T I (V i).node d := by
      intro i
      have hact := hVact i
      cases hVi : V i with
      | named u =>
        rw [hVi] at hact
        obtain ⟨x0, hx0⟩ := satFact_sound T hwf s O' I hs hT hact
        exact ⟨x0, (hx0 x0).mpr rfl⟩
      | anon R Y c =>
        rw [hVi] at hact
        obtain ⟨r0, y, hy⟩ := hact
        cases hy with
        | named_to_anon _ hR _ _ =>
          exact satFact_sound T hwf s O' I hs hT (SatFact.roles_active_r hR)
        | anon_to_anon_inc _ hS _ _ _ =>
          exact satFact_sound T hwf s O' I hs hT (SatFact.roles_active_r hS)
        | anon_to_anon_same _ hS _ _ _ =>
          exact satFact_sound T hwf s O' I hs hT (SatFact.roles_active_r hS)
        | anon_to_named_inv _ hr _ =>
          exact (satFact_sound T hwf s O' I hs hT hr).1
    -- Pick a canonical representative per `FiltEqual`-class
    let rep (i : Fin cq.terms.length) : Fin cq.terms.length :=
      (Finset.univ.filter fun j => FiltEqual T s O' cq V i j).min'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, FiltEqual.refl i⟩⟩
    have hrep_eq : ∀ i, FiltEqual T s O' cq V i (rep i) := fun i =>
      (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    have hrep_congr : ∀ i j, FiltEqual T s O' cq V i j → rep i = rep j := by
      intro i j hij
      dsimp only [rep]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => FiltEqual.trans (FiltEqual.symm hij) h, fun h => FiltEqual.trans hij h⟩
    -- Any incoming edge into `j` forces `V j = .anon R Y c` with `roles R (V i).node (.anon Y)`
    have hedge_anon : ∀ {i j}, FiltEdge T s O' cq V i j →
        ∃ R Y c, V j = .anon R Y c ∧ SatFact T s O' (.roles R (V i).node (.anon Y)) := by
      intro i j ⟨r, t₁, t₂, jr, _, _, hdir⟩
      rcases hdir with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
      · cases hVj : V j with
        | named u =>
          rw [hVj] at h1 h2
          exact False.elim (h2 (roleTr_target_named_inv (hwf := hwf) h1))
        | anon R Y c =>
          rw [hVj] at h1 h2
          exact ⟨R, Y, c, rfl, (roleTr_target_anon_roles hwf h1 h2).1⟩
      · cases hVj : V j with
        | named u =>
          rw [hVj] at h1 h2
          have h := roleTr_target_named_inv (hwf := hwf) h1
          rw [T.invFin_invFin hwf] at h
          exact False.elim (h2 h)
        | anon R Y c =>
          rw [hVj] at h1 h2
          have h2' : ¬ RoleTr T s O' (T.invFin (T.invFin jr)) (.anon R Y c) (V i) := by
            rwa [T.invFin_invFin hwf]
          exact ⟨R, Y, c, rfl, (roleTr_target_anon_roles hwf h1 h2').1⟩
    -- Well-founded recursion `μ : Fin cq.terms.length → Δ` invariant under `FiltEqual`
    let stepChoice (j : Fin cq.terms.length) (rec : ∀ p, FiltReach T s O' cq V p j → Δ) : Δ :=
      if hex : ∃ p i', FiltEqual T s O' cq V i' (rep j) ∧ FiltEdge T s O' cq V p i' then
        let p := Classical.choose hex
        let i' := Classical.choose (Classical.choose_spec hex)
        let hpi := Classical.choose_spec (Classical.choose_spec hex)
        have hreach : FiltReach T s O' cq V p j :=
          FiltReach.eq_r (FiltReach.eq_r (FiltReach.base hpi.2) hpi.1) (FiltEqual.symm (hrep_eq j))
        let dp := rec p hreach
        let hR_ex := hedge_anon hpi.2
        let R := Classical.choose hR_ex
        let Y := Classical.choose (Classical.choose_spec hR_ex)
        let c := Classical.choose (Classical.choose_spec (Classical.choose_spec hR_ex))
        let hRspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hR_ex))
        if hdp : Realizes T I (V p).node dp then
          Classical.choose ((satFact_sound T hwf s O' I hs hT hRspec.2).2 dp hdp)
        else Classical.choose (hinhab (rep j))
      else
        Classical.choose (hinhab (rep j))
    let μ : Fin cq.terms.length → Δ := hwf_reach.fix stepChoice
    have hμ_unfold : ∀ j, μ j = stepChoice j (fun p _ => μ p) := fun j =>
      WellFounded.fix_eq hwf_reach stepChoice j
    -- `μ` depends only on `rep j` (hence invariant under `FiltEqual`)
    let stepBody (r : Fin cq.terms.length) (f : Fin cq.terms.length → Δ) : Δ :=
      if hex : ∃ p i', FiltEqual T s O' cq V i' r ∧ FiltEdge T s O' cq V p i' then
        let p := Classical.choose hex
        let hpi := Classical.choose_spec (Classical.choose_spec hex)
        let hR_ex := hedge_anon hpi.2
        let hRspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hR_ex))
        if hdp : Realizes T I (V p).node (f p) then
          Classical.choose ((satFact_sound T hwf s O' I hs hT hRspec.2).2 (f p) hdp)
        else Classical.choose (hinhab r)
      else
        Classical.choose (hinhab r)
    have hμ_rep : ∀ j₁ j₂, FiltEqual T s O' cq V j₁ j₂ → μ j₁ = μ j₂ := by
      intro j₁ j₂ h12
      have hre : rep j₁ = rep j₂ := hrep_congr j₁ j₂ h12
      rw [hμ_unfold j₁, hμ_unfold j₂]
      change stepBody (rep j₁) μ = stepBody (rep j₂) μ
      rw [hre]
    -- Helper: `COEq` transfers `Realizes`
    have hco_real : ∀ {a b : Fin cq.terms.length} {d : Δ},
        COEq T s O' (V a) (V b) → Realizes T I (V a).node d → Realizes T I (V b).node d := by
      intro a b d hco hda
      cases hVa : V a with
      | named u =>
        cases hVb : V b with
        | named v =>
          rw [hVa, hVb] at hco; rw [hVa] at hda
          rcases hco with rfl | hequv
          · exact hda
          · obtain ⟨x0, hu, hv⟩ := satFact_sound T hwf s O' I hs hT hequv
            exact (hv d).mpr ((hu d).mp hda)
        | anon _ _ _ => rw [hVa, hVb] at hco; exact False.elim hco
      | anon R X c =>
        cases hVb : V b with
        | named _ => rw [hVa, hVb] at hco; exact False.elim hco
        | anon R' X' c' =>
          rw [hVa, hVb] at hco; rw [hVa] at hda
          rcases hco with ⟨rfl, rfl, rfl⟩
          exact hda
    -- Prove by well-founded induction that `Realizes T I (V j).node (μ j)` and every incoming
    -- edge `(p, j)` realizes all roles in `R`.
    have hμ_spec : ∀ j : Fin cq.terms.length, Realizes T I (V j).node (μ j) ∧
        ∀ p, FiltEdge T s O' cq V p j →
          ∀ {R Y c}, V j = .anon R Y c →
            ∀ k ∈ R, I.interp (rolePred (T.roles.get k)) [μ p, μ j] := by
      intro j
      induction j using hwf_reach.induction with
      | h j ih =>
        rw [hμ_unfold j]
        dsimp only [stepChoice]
        by_cases hex : ∃ p i', FiltEqual T s O' cq V i' (rep j) ∧ FiltEdge T s O' cq V p i'
        · simp only [hex, ↓reduceDIte]
          set p := Classical.choose hex
          set i' := Classical.choose (Classical.choose_spec hex)
          have hpi : FiltEqual T s O' cq V i' (rep j) ∧ FiltEdge T s O' cq V p i' :=
            Classical.choose_spec (Classical.choose_spec hex)
          have hreach : FiltReach T s O' cq V p j :=
            FiltReach.eq_r (FiltReach.eq_r (FiltReach.base hpi.2) hpi.1)
              (FiltEqual.symm (hrep_eq j))
          have hdp : Realizes T I (V p).node (μ p) := (ih p hreach).1
          split_ifs with hdp'
          swap
          · exact False.elim (hdp' hdp)
          set hR_ex := hedge_anon hpi.2
          set R0 := Classical.choose hR_ex
          set Y0 := Classical.choose (Classical.choose_spec hR_ex)
          set c0 := Classical.choose (Classical.choose_spec (Classical.choose_spec hR_ex))
          have hRspec :
              V i' = .anon R0 Y0 c0 ∧ SatFact T s O' (.roles R0 (V p).node (.anon Y0)) :=
            Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hR_ex))
          have hch := Classical.choose_spec
            ((satFact_sound T hwf s O' I hs hT hRspec.2).2 (μ p) hdp)
          have hco_ij : COEq T s O' (V i') (V j) :=
            heq_co i' j (FiltEqual.trans hpi.1 (FiltEqual.symm (hrep_eq j)))
          have hVj_eq : V j = .anon R0 Y0 c0 := by
            cases hVj : V j with
            | named _ => rw [hRspec.1, hVj] at hco_ij; exact False.elim hco_ij
            | anon R' Y' c' =>
              rw [hRspec.1, hVj] at hco_ij; rcases hco_ij with ⟨rfl, rfl, rfl⟩; rfl
          refine ⟨by rw [hVj_eq]; exact hch.1, fun q hqj R Y c hVj' k hk => ?_⟩
          rw [hVj_eq] at hVj'
          cases hVj'
          have hqp : FiltEqual T s O' cq V q p :=
            FiltEqual.eq_child hqj hpi.2 (FiltEqual.trans (hrep_eq j) (FiltEqual.symm hpi.1))
          rw [hμ_rep q p hqp]
          exact hch.2 k hk
        · simp only [hex, ↓reduceDIte]
          refine ⟨?_, fun q hqj => False.elim (hex ⟨q, j, hrep_eq j, hqj⟩)⟩
          have hreal_rep := Classical.choose_spec (hinhab (rep j))
          exact hco_real (heq_co (rep j) j (FiltEqual.symm (hrep_eq j))) hreal_rep
    -- Build valuation `ν : ℕ → Δ` agreeing with `θ` on free vars and `μ` on all query terms.
    let ν : ℕ → Δ := fun v =>
      if h : ∃ idx : Fin cq.terms.length, cq.terms.get idx = .var v then
        μ (Classical.choose h)
      else I.const (θ v)
    have hν_free : ∀ v, v ∉ cq.exVars → ν v = I.const (θ v) := by
      intro v hv
      dsimp only [ν]
      split_ifs with h
      · set idx := Classical.choose h
        have hidx : cq.terms.get idx = .var v := Classical.choose_spec h
        have hVidx := hVfree idx
        rw [hidx] at hVidx
        have hreal := (hμ_spec idx).1
        rw [hVidx hv] at hreal
        exact hreal
      · rfl
    have hν_term : ∀ (idx : Fin cq.terms.length), (cq.terms.get idx).evalOW I ν = μ idx := by
      intro idx
      cases ht : cq.terms.get idx with
      | const c =>
        simp only [Term.evalOW_eq2]
        have hVidx := hVfree idx
        rw [ht] at hVidx
        have hreal := (hμ_spec idx).1
        rw [hVidx] at hreal
        exact hreal.symm
      | var v =>
        simp only [Term.evalOW_eq1, ν]
        have hex : ∃ idx' : Fin cq.terms.length, cq.terms.get idx' = .var v := ⟨idx, ht⟩
        simp only [hex, ↓reduceDIte]
        have hidx' : cq.terms.get (Classical.choose hex) = .var v := Classical.choose_spec hex
        have hnodup : cq.terms.Nodup := List.nodup_dedup _
        have heq_idx : Classical.choose hex = idx := hnodup.get_inj_iff.mp (hidx'.trans ht.symm)
        rw [heq_idx]
    refine ⟨ν, hν_free, fun a ha => ?_⟩
    have hat := hVatoms a ha
    cases a with
    | top _ => trivial
    | bot _ => exact hat
    | concept c t =>
      obtain ⟨idx, ic, hidx, hic, hco⟩ := hat
      simp only [CQAtom.evalOW_eq3, ← hidx, hν_term idx, ← T.get_cIdx hic]
      have hreal := (hμ_spec idx).1
      cases hVi : V idx with
      | named u =>
        rw [hVi] at hco hreal
        exact (satFact_sound T hwf s O' I hs hT hco.2).2 (μ idx) hreal
      | anon R Y col =>
        rw [hVi] at hco hreal
        exact (satFact_sound T hwf s O' I hs hT hco.2).2 (μ idx) hreal
    | role r t₁ t₂ =>
      obtain ⟨idx₁, idx₂, jr, h1, h2, hjr, hrco⟩ := hat
      simp only [CQAtom.evalOW_eq4, ← h1, ← h2, hν_term idx₁, hν_term idx₂, ← T.get_rIdx hjr]
      have hreal₁ := (hμ_spec idx₁).1
      have hreal₂ := (hμ_spec idx₂).1
      rcases hrco with htr | htr_inv
      · by_cases hback : RoleTr T s O' (T.invFin jr) (V idx₂) (V idx₁)
        · exact roleTr_both_sound T hwf s O' I hs hT htr hback hreal₁ hreal₂
        · have hedge : FiltEdge T s O' cq V idx₁ idx₂ :=
            ⟨r, t₁, t₂, jr, ha, hjr, Or.inl ⟨h1, h2, htr, hback⟩⟩
          cases hV2 : V idx₂ with
          | named u =>
            rw [hV2] at htr hback
            exact False.elim (hback (roleTr_target_named_inv (hwf := hwf) htr))
          | anon R Y c =>
            rw [hV2] at htr hback
            have hjR := (roleTr_target_anon_roles hwf htr hback).2
            exact (hμ_spec idx₂).2 idx₁ hedge hV2 jr hjR
      · by_cases hfwd : RoleTr T s O' jr (V idx₁) (V idx₂)
        · exact roleTr_both_sound T hwf s O' I hs hT hfwd htr_inv hreal₁ hreal₂
        · have hedge : FiltEdge T s O' cq V idx₂ idx₁ :=
            ⟨r, t₁, t₂, jr, ha, hjr, Or.inr ⟨h1, h2, htr_inv, hfwd⟩⟩
          cases hV1 : V idx₁ with
          | named u =>
            rw [hV1] at htr_inv hfwd
            have h := roleTr_target_named_inv (hwf := hwf) htr_inv
            rw [T.invFin_invFin hwf] at h
            exact False.elim (hfwd h)
          | anon R Y c =>
            rw [hV1] at htr_inv hfwd
            have hfwd' : ¬ RoleTr T s O' (T.invFin (T.invFin jr)) (.anon R Y c) (V idx₂) := by
              rwa [T.invFin_invFin hwf]
            have hjR := (roleTr_target_anon_roles hwf htr_inv hfwd').2
            have hrev := (hμ_spec idx₁).2 idx₂ hedge hV1 (T.invFin jr) hjR
            obtain ⟨hinv, _⟩ := (satisfies_hornALCHOIQ_iff I T).mp hT
            have h := hinv _ (List.get_mem _ _) (μ idx₂) (μ idx₁) hrev
            rwa [T.get_invFin hwf, invRole_invRole] at h

end Papers.arxiv_2203_09361

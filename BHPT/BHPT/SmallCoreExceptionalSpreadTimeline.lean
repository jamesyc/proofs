module
public import BHPT.SmallCoreExceptionalSpreadOriginal

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open DiffuseOwner

private def maximumOn (value : α→Nat) : List α→Nat
  | [] => 0
  | x::L => max (value x) (maximumOn value L)

private theorem maximumOn_spec (value : α→Nat) (L : List α) (u : Nat) :
    maximumOn value L≤u ↔ ∀ x∈L,value x≤u := by
  induction L with
  | nil => simp [maximumOn]
  | cons x L ih => simp [maximumOn,Nat.max_le,ih]

private theorem below_maximum (value : α→Nat) (L : List α) :
    ∀ x∈L,value x≤maximumOn value L :=
  (maximumOn_spec value L _).mp (Nat.le_refl _)

variable {T : Tree}

structure SpreadTimeline (T : Tree) (r : Fin T.order) (sample aux sel : List (Fin T.order)) where
  lead : List (Fin T.order)
  middle : List (Fin T.order)
  rest : List (Fin T.order)
  core : (lead++middle++rest).Perm T.coreLabels
  order : (lead++middle++rest).Pairwise (fun x y => T.graph.depth r x≤T.graph.depth r y)
  sampleExact : (lead.filter (fun u => decide (u∈sample++aux))).Perm sample
  auxExact : (middle.filter (fun u => decide (u∈sample++aux))).Perm aux
  laterNoAux : ∀ u∈rest,u∉sample++aux
  selectedLater : sel⊆rest

/-- Partition the literal original core in three ordered phases without
discarding donor parents. Tie depths can straddle a cutoff: designated
sites keep their phase, and non-designated donors at the same depth can
be placed no later than the cutoff. -/
theorem exact_spread_timeline (r : Fin T.order) (A B C : List (Fin T.order))
    (nd : (A++B++C).Nodup) (original : (A++B++C)⊆T.coreLabels)
    (chain : (A++B++C).Pairwise (fun x y => T.graph.depth r x≤T.graph.depth r y)) :
    Nonempty (SpreadTimeline T r A B C) := by
  let dep := T.graph.depth r
  let h := maximumOn dep A
  let k := max h (maximumOn dep B)
  let marked := A++B++C
  let donor := T.coreLabels.filter (fun u => decide (u∉marked))
  let D₁ := donor.filter (fun u => decide (dep u≤h))
  let late := donor.filter (fun u => !decide (dep u≤h))
  let D₂ := late.filter (fun u => decide (dep u≤k))
  let D₃ := late.filter (fun u => !decide (dep u≤k))
  let L := orderedForest T r (A++D₁)
  let M := orderedForest T r (B++D₂)
  let R := orderedForest T r (C++D₃)
  have originals : T.coreLabels.Nodup := (List.nodup_finRange _).filter _
  have apart : ∀ u∈donor,u∈T.coreLabels ∧ u∉marked := by simp [donor]
  have dn : donor.Nodup := originals.filter _
  have cover : (marked++donor).Perm T.coreLabels := by
    apply (List.perm_ext_iff_of_nodup ?_ originals).mpr
    · intro u
      rw [List.mem_append]
      exact ⟨fun h => h.elim (fun a => original a) (fun d => (apart u d).1),fun h => by
        by_cases listed : u∈marked
        · exact .inl listed
        · exact .inr (List.mem_filter.mpr ⟨h,decide_eq_true listed⟩)⟩
    · exact List.nodup_append.mpr ⟨nd,dn,fun u hm _ eq same => (apart u (same.symm ▸ eq)).2 hm⟩
  have donors : (D₁++D₂++D₃).Perm donor := by
    have mid : (D₂++D₃).Perm late := List.filter_append_perm _ _
    exact ((List.Perm.append_left D₁ mid).trans (List.filter_append_perm _ _)) |>.trans
      (.refl _) |> fun e => (show (D₁++D₂++D₃).Perm (D₁++(D₂++D₃)) from by simp [List.append_assoc]).trans e
  have perm : (L++M++R).Perm T.coreLabels := by
    have a := (orderedForest_perm T r (A++D₁)).append (orderedForest_perm T r (B++D₂))
    have b := a.append (orderedForest_perm T r (C++D₃))
    have mix : ((A++D₁)++(B++D₂)++(C++D₃)).Perm
        ((A++B++C)++(D₁++D₂++D₃)) := by
      have fst : (A++D₁++B++D₂++C++D₃).Perm (A++B++D₁++D₂++C++D₃) := by
        simpa only [List.append_assoc] using
          (List.Perm.append_left A ((List.perm_append_comm (l₁:=D₁) (l₂:=B)).append_right (D₂++C++D₃)))
      have snd : (A++B++D₁++D₂++C++D₃).Perm (A++B++C++D₁++D₂++D₃) := by
        simpa only [List.append_assoc] using (List.Perm.append_left (A++B)
          ((List.perm_append_comm (l₁:=D₁++D₂) (l₂:=C)).append_right D₃))
      simpa only [List.append_assoc] using fst.trans snd
    exact b.trans (mix.trans ((donors.append_left marked).trans cover))
  have cross₁ := (List.pairwise_append.mp (List.pairwise_append.mp chain).1).2.2
  have cross₂ := (List.pairwise_append.mp chain).2.2
  have leadHi (x) (xm : x∈L) : dep x≤h := by
    rcases List.mem_append.mp ((orderedForest_perm T r _).mem_iff.mp xm) with a|d
    · exact below_maximum dep A _ a
    · exact of_decide_eq_true (List.mem_filter.mp d).2
  have midLo (x) (xm : x∈M) : h≤dep x := by
    rcases List.mem_append.mp ((orderedForest_perm T r _).mem_iff.mp xm) with b|d
    · exact (maximumOn_spec dep A _).mpr (fun u um => cross₁ u um x b)
    · have hd : ¬dep x≤h := by
        have ex := (List.mem_filter.mp (List.mem_filter.mp d).1).2
        simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using ex
      omega
  have midHi (x) (xm : x∈M) : dep x≤k := by
    rcases List.mem_append.mp ((orderedForest_perm T r _).mem_iff.mp xm) with b|d
    · exact Nat.le_trans (below_maximum dep B _ b) (Nat.le_max_right _ _)
    · exact of_decide_eq_true (List.mem_filter.mp d).2
  have restLo (x) (xm : x∈R) : k≤dep x := by
    rcases List.mem_append.mp ((orderedForest_perm T r _).mem_iff.mp xm) with c|d
    · exact Nat.max_le.mpr ⟨(maximumOn_spec dep A _).mpr (fun u um => cross₂ u (List.mem_append_left _ um) x c),
        (maximumOn_spec dep B _).mpr (fun u um => cross₂ u (List.mem_append_right _ um) x c)⟩
    · have ex := (List.mem_filter.mp d).2
      have nh : ¬dep x≤k := by simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using ex
      omega
  have left := orderedForest_ordered T r (A++D₁)
  have middle := orderedForest_ordered T r (B++D₂)
  have right := orderedForest_ordered T r (C++D₃)
  have chain' : (L++M++R).Pairwise (fun x y => dep x≤dep y) := List.pairwise_append.mpr
    ⟨List.pairwise_append.mpr ⟨left,middle,fun a h b l => Nat.le_trans (leadHi a h) (midLo b l)⟩,
      right,fun x hx y hy => Nat.le_trans
        ((List.mem_append.mp hx).elim
          (fun hm => Nat.le_trans (leadHi x hm) (Nat.le_max_left _ _)) (midHi x)) (restLo y hy)⟩
  have filt (X D : List (Fin T.order)) (sub : X⊆A++B) (disjoint : ∀ x∈D,x∉A++B) :
      ((orderedForest T r (X++D)).filter (fun u => decide (u∈A++B))).Perm X := by
    have shape : (X++D).filter (fun u => decide (u∈A++B))=X := by
      rw [List.filter_append]
      have a : X.filter (fun u => decide (u∈A++B))=X :=
        List.filter_eq_self.mpr (fun u h => decide_eq_true (sub h))
      have b : D.filter (fun u => decide (u∈A++B))=[] := List.filter_eq_nil_iff.mpr
        (fun u h eq => disjoint u h (of_decide_eq_true eq))
      rw [a,b,List.append_nil]
    have same := (orderedForest_perm T r (X++D)).filter (fun u => decide (u∈A++B))
    rwa [shape] at same
  have d₁off : ∀ x∈D₁,x∉A++B := fun x h q =>
    (apart x (List.mem_filter.mp h).1).2 (List.mem_append_left _ q)
  have d₂off : ∀ x∈D₂,x∉A++B := fun x h q =>
    (apart x (List.mem_filter.mp (List.mem_filter.mp h).1).1).2 (List.mem_append_left _ q)
  refine ⟨⟨L,M,R,perm,chain',filt A D₁ (fun _ h => List.mem_append_left _ h) d₁off,
    filt B D₂ (fun _ h => List.mem_append_right _ h) d₂off,?_,?_⟩⟩
  · intro u h early
    rcases List.mem_append.mp ((orderedForest_perm T r _).mem_iff.mp h) with c|d
    · exact (List.nodup_append.mp nd).2.2 u early u c rfl
    · exact (apart u (List.mem_filter.mp (List.mem_filter.mp d).1).1).2
        (List.mem_append_left _ early)
  · exact fun u h => (orderedForest_perm T r _).mem_iff.mpr (List.mem_append_left _ h)

end BHPT.SmallCore.ExceptionalSpread

module
public import BHPT.PathChestReceiptKeys

@[expose] public section

namespace BHPT.PathCase.StageG
variable {b j r g n t W N k : Nat} {L : SideLayout b}
  {G H : Graph (hostOrder b)} {S : List (Fin j × Fin b)}
  {M : Fin j → List (Fin (hostOrder b))} {J : FProgram (hostOrder b) g n}

variable (q : J.FReceipt G L S M) (R : q.terminal.PaidRuns)

theorem newSite_unique {a d : KeyE b j n} {x : Fin (hostOrder b)}
    (same : ownerE J a = ownerE J d)
    (ha : newSite q R a x) (hd : newSite q R d x) : a = d := by
  cases a <;> cases d
  · obtain ⟨f,rfl,hf⟩ := ha
    obtain ⟨h,rfl,hh⟩ := hd
    have eq := R.disjoint f h (Sum.inl.inj same) hf hh
    rw [eq]
  · cases same
  · cases same
  · obtain ⟨f,s,rfl,hf⟩ := ha
    obtain ⟨h,t,rfl,hh⟩ := hd
    have eq : J.guest f.id = J.guest h.id := Sum.inr.inj same
    have p := (f.trace.visits_iff x).mpr (by obtain ⟨i,_,_,he⟩ := hf;exact ⟨i,he⟩)
    have w := (h.trace.visits_iff x).mpr (by obtain ⟨i,_,_,he⟩ := hh;exact ⟨i,he⟩)
    rcases listed_rel (List.pairwise_map.mp q.complete.noGuestReuse) s t with e|e|e
    · rw [e]
    · exact False.elim (e x eq p w)
    · exact False.elim (e x eq.symm w p)

theorem paidLong (q : J.FReceipt G L S M) (f : J.Entry G)
    (hf : f∈q.complete.paid) {e} (h : e∈f.trace.edges) : e∈q.complete.paidEdges :=
  List.mem_flatMap.mpr ⟨f.route J,List.mem_map.mpr ⟨f,hf,rfl⟩,h⟩

theorem separatesStages {e : Edge (hostOrder b)}
    (short : e ∈ q.terminal.residual.edges) (long : e ∈ q.complete.paidEdges) : False := by
  rw [q.actual] at short
  exact (SmallCore.Hall.mem_without.mp short).2 long

theorem newEdge_unique {a d : KeyE b j n} {e : Edge (hostOrder b)}
    (ha : newEdge q R a e) (hd : newEdge q R d e) : a = d := by
  cases a <;> cases d
  · obtain ⟨f,rfl,hf⟩ := ha
    obtain ⟨h,rfl,hh⟩ := hd
    rw [R.edge_disjoint f h hf hh]
  · obtain ⟨f,_,hf⟩ := ha
    obtain ⟨h,t,_,hh⟩ := hd
    exact False.elim (separatesStages q ((R.part f).edges_sub hf) (paidLong q h t hh))
  · obtain ⟨f,s,_,hf⟩ := ha
    obtain ⟨h,_,hh⟩ := hd
    exact False.elim (separatesStages q ((R.part h).edges_sub hh) (paidLong q f s hf))
  · obtain ⟨f,s,rfl,hf⟩ := ha
    obtain ⟨h,t,rfl,hh⟩ := hd
    have nd : (q.complete.paid.flatMap (fun a => a.trace.edges)).Nodup := by
      simpa only [FRoute.usage,List.flatMap_map,Function.comp_def,FProgram.Entry.route]
        using q.complete.noEdgeReuse
    rw [FStock.PaidRuns.unique_owner nd s t hf hh]

theorem newEdge_used {a : KeyE b j n} {e : Edge (hostOrder b)}
    (h : newEdge q R a e) : e∈G.edges := by
  cases a
  · obtain ⟨f,_,hf⟩ := h
    have m := (R.part f).edges_sub hf
    rw [q.actual] at m
    exact q.complete.current_sub m
  · obtain ⟨f,_,_,hf⟩ := h
    exact f.trace.edges_sub hf

end BHPT.PathCase.StageG

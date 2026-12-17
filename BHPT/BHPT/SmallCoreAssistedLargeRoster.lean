module
public import BHPT.SmallCoreAssistedLargeJobs
public import BHPT.SmallCoreAssistedClosedFinish

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner ExceptionalSelected

/-- Use the original list of assisted labels, no new IDs or regenerated
trees. Distinct physical guard pairs come directly from P. Each source
retains its later original K_Z selected sites and rooted prefix. -/
theorem compile_large_roster_original {F : Fin w→Tree} (Q C : List (Fin w))
    (p b K n q z : Nat) (len : Q.length=p) (nd : Q.Nodup)
    (room : 2*C.length≤p) (p0 : 2000≤p) (K0 : 2≤K)
    (stock : 10*(3000001*p+10000*z)≤n)
    (E : ∀ x,x∈C→EligibleSource (F x) n b K q)
    (raw : ∀ x (hx : x∈C),∀ u∈(E x hx).roster,tipCount (F x) u<p) :
    ∃ jobs : List (LargeGuest F p K n b q z),
      jobs.map LargeGuest.id=C ∧
      (pairHeads (LargeGuest.pairs jobs)).Nodup ∧ pairHeads (LargeGuest.pairs jobs)⊆Q ∧
      ∀ j∈jobs,∃ hx : j.id∈C,j.eligible=E j.id hx := by
  have src (x : {i // i∈C}) : Nonempty (LargeAssistedSource (E x.val x.property) p z) :=
    large_assisted_source (E x.val x.property) p z p0 K0 (raw x.val x.property) stock
  obtain ⟨G,gl,gn,gq⟩ := reserve_guard_pairs Q C.length (len.symm ▸ room) nd
  let mk (v : {i // i∈C}×(Fin w×Fin w)) : LargeGuest F p K n b q z :=
    ⟨v.1.val,v.2,E v.1.val v.1.property,Classical.choice (src v.1)⟩
  let jobs := (C.attach.zip G).map mk
  have ids : jobs.map LargeGuest.id=C := by
    have h : jobs.map LargeGuest.id=((C.attach.zip G).map Prod.fst).map Subtype.val := by
      unfold jobs
      simp only [List.map_map]
      rfl
    rw [h,List.map_fst_zip (by simp [gl]),List.attach_map_subtype_val]
  have pairs : LargeGuest.pairs jobs=G := by
    unfold LargeGuest.pairs jobs
    rw [List.map_map]
    exact List.map_snd_zip (by simp [gl])
  refine ⟨jobs,ids,pairs.symm ▸ gn,pairs.symm ▸ gq,?_⟩
  intro j h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact ⟨v.1.property,rfl⟩

theorem compile_large_roster {F : Fin w→Tree} (Q C : List (Fin w))
    (p b K n q z : Nat) (len : Q.length=p) (nd : Q.Nodup)
    (room : 2*C.length≤p) (p0 : 2000≤p) (K0 : 2≤K)
    (stock : 10*(3000001*p+10000*z)≤n)
    (raw : ∀ x∈C,∃ U : EligibleSource (F x) n b K q,
      ∀ u∈U.roster,tipCount (F x) u<p) :
    ∃ jobs : List (LargeGuest F p K n b q z),
      jobs.map LargeGuest.id=C ∧
      (pairHeads (LargeGuest.pairs jobs)).Nodup ∧ pairHeads (LargeGuest.pairs jobs)⊆Q := by
  obtain ⟨jobs,ids,pairND,pairSub,_⟩ := compile_large_roster_original Q C p b K n q z len nd
    room p0 K0 stock (fun x hx=>Classical.choose (raw x hx))
    (fun x hx=>Classical.choose_spec (raw x hx))
  exact ⟨jobs,ids,pairND,pairSub⟩

end BHPT.SmallCore.Assisted

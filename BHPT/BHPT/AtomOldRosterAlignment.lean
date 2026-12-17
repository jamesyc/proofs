module
public import BHPT.AtomAnchorStart

@[expose] public section

/-! Exact alignment of actual host occurrences to original guest
IDs. Equality of guest counts is not enough: request chronology is
preserved before projecting to unlabeled hub and skeleton rosters. -/
namespace BHPT.AtomPrep

namespace Alignment

variable {α β γ : Type} [BEq α] [LawfulBEq α]
variable {L : List α} {U : List β}

def index (a : {x // x∈L}) : Fin L.length :=
  ⟨L.idxOf a.val,List.idxOf_lt_length_of_mem a.property⟩

theorem at_index (a : {x // x∈L}) : L.get (index a)=a.val := List.getElem_idxOf _

theorem index_inj {a b : {x // x∈L}} (h : index a=index b) : a=b := by
  apply Subtype.ext
  rw [←at_index a,←at_index b,h]

def take (len : L.length=U.length) (a : {x // x∈L}) : β := U.get (Fin.cast len (index a))

theorem take_mem (len : L.length=U.length) (a : {x // x∈L}) : take len a∈U :=
  List.get_mem _ _

theorem take_exhausts (len : L.length=U.length) (nd : L.Nodup)
    {b : β} (m : b∈U) : ∃ a : {x // x∈L},take len a=b := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  let k : Fin L.length := Fin.cast len.symm j
  let a : {x // x∈L} := ⟨L.get k,List.get_mem _ _⟩
  have e : index a=k := Fin.ext (nd.idxOf_getElem _ k.isLt)
  refine ⟨a,?_⟩
  simp only [take,e,k]
  exact congrArg U.get (Fin.ext rfl)

theorem aligned (f : α→γ) (q : β→γ) (eq : L.map f=U.map q)
    (a : {x // x∈L}) :
    q (take (by simpa only [List.length_map] using congrArg List.length eq) a)=f a.val := by
  let len : L.length=U.length := by simpa only [List.length_map] using congrArg List.length eq
  let j := index a
  have getEq : (L.map f).get (Fin.cast (List.length_map f (as:=L)).symm j) =
      (U.map q).get (Fin.cast (List.length_map q (as:=U)).symm (Fin.cast len j)) := by
    rw [List.get_of_eq eq]
    rfl
  have e : f (L.get j)=q (U.get (Fin.cast len j)) := by simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using getEq
  exact e.symm.trans (congrArg f (at_index a))

theorem take_key_inj [DecidableEq γ] (q : β→γ) (nd : (U.map q).Nodup)
    (len : L.length=U.length) {a b : {x // x∈L}} (same : q (take len a)=q (take len b)) : a=b := by
  let i := Fin.cast (List.length_map q (as:=U)).symm (Fin.cast len (index a))
  let j := Fin.cast (List.length_map q (as:=U)).symm (Fin.cast len (index b))
  have e : (U.map q).get i=(U.map q).get j := by simpa only [i,j,take,List.get_eq_getElem,List.getElem_map,Fin.val_cast] using same
  have t := Decomp.get_inj nd e
  exact index_inj (Fin.ext (congrArg (fun z : Fin (U.map q).length => z.val) t))

end Alignment

namespace PinMerge

variable {g v : Nat}

theorem keys_insert (H : List (HubPlacement v g)) (h : HubPlacement v g)
    (fresh : ¬rosterHome H h.guest h.site) (nd : (H.map hubKey).Nodup) :
    ((h::H).map hubKey).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,nd⟩
  intro m
  obtain ⟨u,um,eq⟩ := List.mem_map.mp m
  exact fresh ⟨u,um,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem GreedyHubRun.key_nodup {H B : List (HubPlacement v g)} {R : List (HubRequest g)}
    (run : GreedyHubRun hubAdmissionList H R B) (nd : (H.map hubKey).Nodup) :
    (B.map hubKey).Nodup := by
  induction run with
  | done => exact nd
  | @place H r R h B g p allowed least run ih =>
    have fresh : ¬rosterHome H h.guest h.site := by
      intro m
      have ok : h.site∉hubAdmissionList H h.guest := by rwa [g]
      exact ((admits_then_distinct H h.guest h.site ok).1) ((roster_home_iff_sites ..).mp m)
    exact ih (keys_insert H h fresh nd)

theorem SkeletonRun.combined_keys {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo A B} (run : SkeletonRun P todo A B)
    (nd : ((H++A).map hubKey).Nodup) : ((H++B).map hubKey).Nodup := by
  induction run with
  | nil => exact nd
  | @cons i todo A B y prob pass run ih =>
    apply ih
    have p := (allowed_skeleton_rules pass).2.2.2.1
    have notOld : ¬rosterHome (H++A) i y := by
      intro m
      exact p ⟨[.inl y],⟨m,rfl⟩,by simp⟩
    have q := keys_insert (H++A) ⟨i,y,0⟩ notOld nd
    have per : (⟨i,y,0⟩ :: (H++A)).Perm (H++addSkeleton A i y) := List.perm_middle.symm
    exact (per.map hubKey).nodup_iff.mp q

theorem SkeletonRun.nonhubs_nodup {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo B} (run : SkeletonRun P todo [] B) (nd : (H.map hubKey).Nodup) :
    (B.map hubKey).Nodup :=
  (List.nodup_append.mp (by simpa only [List.map_append] using
    (run.combined_keys (by simpa only [List.append_nil] using nd)))).2.1

theorem SkeletonRun.nonhub_far {H : List (HubPlacement v g)} {schedule : List (Fin g)}
    {P : SkeletonPlan H schedule} {todo A B} (run : SkeletonRun P todo A B)
    (before : ∀ i x y,rosterHome A i x→rosterHome A i y→x≠y→
      ¬Within (hubIncidence (rosterHome H)) P.radius (.inl x) (.inl y)) :
    ∀ i x y,rosterHome B i x→rosterHome B i y→x≠y→
      ¬Within (hubIncidence (rosterHome H)) P.radius (.inl x) (.inl y) := by
  induction run with
  | nil => exact before
  | @cons i todo A B u prob pass run ih =>
    apply ih
    intro j x y a b ne
    have ex := roster_home_prepend [] A i j u x
    have ey := roster_home_prepend [] A i j u y
    simp only [List.nil_append] at ex ey
    rcases ex.mp a with xa|⟨ix,ux⟩
    · rcases ey.mp b with ya|⟨iy,uy⟩
      · exact before _ _ _ xa ya ne
      · subst j
        subst y
        exact (allowed_skeleton_rules pass).2.1 x ((on_guest_sites _ _ _).mpr xa)
    · rcases ey.mp b with ya|⟨_,uy⟩
      · subst j
        subst x
        exact fun h => (allowed_skeleton_rules pass).2.1 y ((on_guest_sites _ _ _).mpr ya)
          (radius_reverse (hub_incidence_symm _) h)
      · exact False.elim (ne (ux.symm.trans uy))

end PinMerge
end BHPT.AtomPrep

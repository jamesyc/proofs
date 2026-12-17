module
public import BHPT.TerminalITable

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble
variable {v g m : Nat}

/-- Immutable terminal-parent identity, with the realized host image
stored separately. A row indexed by such a parent can be prescribed
before the embedding; only its label indicator is random. -/
structure TerminalRoster (m v g : Nat) where
  image : Fin m→Fin v
  guest : Fin m→Fin g
  no_repeat : ∀ {a b},image a=image b→guest a=guest b→a=b

def TerminalRoster.request (P : TerminalRoster m v g) (u : Fin m) : Request v g :=
  (P.image u,P.guest u)

def TerminalRoster.queue (P : TerminalRoster m v g) : List (Request v g) :=
  (List.finRange m).map P.request

theorem TerminalRoster.queue_nd (P : TerminalRoster m v g) : P.queue.Nodup :=
  nodup_key_of_injective_on _ _ (List.nodup_finRange _) (fun _ _ eq =>
    P.no_repeat (congrArg Prod.fst eq) (congrArg Prod.snd eq))

theorem TerminalRoster.request_mem (P : TerminalRoster m v g) (u : Fin m) : P.request u∈P.queue :=
  List.mem_map.mpr ⟨u,List.mem_finRange u,rfl⟩

def TerminalRoster.directionIndex (P : TerminalRoster m v g) (allow : Fin g×Fin v→Bool) (y z : Fin v) :
    List (Fin m) :=
  (List.finRange m).filter (fun u => decide (P.image u=y) && allow (P.guest u,z))

noncomputable def TerminalRoster.slotIndex (P : TerminalRoster m v g) (R : Graph v) (i : Fin g) (z : Fin v) :
    List (Fin m) := by
  classical
  exact (List.finRange m).filter (fun u => decide (P.guest u=i ∧ R.Adj z (P.image u)))

theorem TerminalRoster.dir_mem (P : TerminalRoster m v g) {allow : Fin g×Fin v→Bool} {y z : Fin v} {u : Fin m} :
    u∈P.directionIndex allow y z ↔ P.image u=y ∧ allow (P.guest u,z)=true := by
  simp [TerminalRoster.directionIndex]

theorem TerminalRoster.slot_mem (P : TerminalRoster m v g) {R : Graph v} {i : Fin g} {z : Fin v} {u : Fin m} :
    u∈P.slotIndex R i z ↔ P.guest u=i ∧ R.Adj z (P.image u) := by
  classical simp [TerminalRoster.slotIndex]

theorem direction_reindex (P : TerminalRoster m v g) (allow : Fin g×Fin v→Bool) (t : EdgeTag v)
    (f : Request v g→Rat) :
    directionTest P.queue allow t f=
      ((P.directionIndex allow t.arc.1 t.arc.2).map (fun u => f (P.request u))).sum := by
  let A := (P.directionIndex allow t.arc.1 t.arc.2).map P.guest
  have ndA : A.Nodup := nodup_key_of_injective_on _ _ ((List.nodup_finRange _).filter _)
    (fun {a b} ha hb e => P.no_repeat ((P.dir_mem.mp ha).1.trans (P.dir_mem.mp hb).1.symm) e)
  have Bnd : (guestsAt P.queue allow t).Nodup := (List.nodup_finRange _).filter _
  have perm : (guestsAt P.queue allow t).Perm A :=
    (List.perm_ext_iff_of_nodup Bnd ndA).mpr (fun i => by
      unfold guestsAt eligible A
      simp only [List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true_iff,decide_eq_true_eq,List.mem_map]
      constructor
      · rintro ⟨mem,allowed⟩
        obtain ⟨u,_,eq⟩ := List.mem_map.mp mem
        have img : P.image u=t.arc.1 := congrArg Prod.fst eq
        have guest : P.guest u=i := congrArg Prod.snd eq
        exact ⟨u,P.dir_mem.mpr ⟨img,guest.symm ▸ allowed⟩,guest⟩
      · rintro ⟨u,mem,eq⟩
        have a := P.dir_mem.mp mem
        exact ⟨List.mem_map.mpr ⟨u,List.mem_finRange _,Prod.ext a.1 eq⟩,eq ▸ a.2⟩)
  unfold directionTest
  rw [rat_sum_perm perm]
  unfold A
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  change f (t.arc.1,P.guest u)=f (P.image u,P.guest u)
  rw [(P.dir_mem.mp hu).1]

theorem slot_reindex (P : TerminalRoster m v g) (R : Graph v) (i : Fin g) (z : Fin v)
    (f : Request v g→Fin v→Rat) :
    slotTest R P.queue i z f=
      ((P.slotIndex R i z).map (fun u => f (P.request u) (P.image u))).sum := by
  classical
  let A := (P.slotIndex R i z).map P.image
  let B := ((incidentTags R z).filter fun t => decide ((t.arc.2,i)∈P.queue)).map (fun t => t.arc.2)
  have ndA : A.Nodup := nodup_key_of_injective_on _ _ ((List.nodup_finRange _).filter _)
    (fun {a b} ha hb e => P.no_repeat e ((P.slot_mem.mp ha).1.trans (P.slot_mem.mp hb).1.symm))
  have ndB : B.Nodup := nodup_key_of_injective_on _ _ ((incident_tags_nd R z).filter _)
    (fun {a b} ha hb e => unique_incident_tip (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 e)
  have perm : B.Perm A :=
    (List.perm_ext_iff_of_nodup ndB ndA).mpr (fun y => by
      unfold A B
      simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨t,⟨ht,hq⟩,hey⟩
        obtain ⟨u,_,eq⟩ := List.mem_map.mp hq
        have img : P.image u=t.arc.2 := congrArg Prod.fst eq
        have guest : P.guest u=i := congrArg Prod.snd eq
        have E : R.Adj z t.arc.2 := neighbor_tag_exact.mpr ⟨t,ht,rfl⟩
        exact ⟨u,P.slot_mem.mpr ⟨guest,img.symm ▸ E⟩,img.trans hey⟩
      · rintro ⟨u,hx,eq⟩
        obtain ⟨q,hq,e⟩ := neighbor_tag_exact.mp (P.slot_mem.mp hx).2
        have p : (q.arc.2,i)=P.request u := Prod.ext e ((P.slot_mem.mp hx).1.symm)
        exact ⟨q,⟨hq,p.symm ▸ P.request_mem u⟩,e.trans eq⟩)
  unfold slotTest
  have e : (((incidentTags R z).filter fun t => decide ((t.arc.2,i)∈P.queue)).map
      (fun t => f (t.arc.2,i) t.arc.2)).sum =
      (B.map (fun y => f (y,i) y)).sum := by simp only [B,List.map_map,Function.comp_def]
  rw [e,rat_sum_perm perm]
  unfold A
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u h
  change f (P.image u,i) (P.image u)=f (P.image u,P.guest u) (P.image u)
  rw [(P.slot_mem.mp h).1]

noncomputable def tailIndex (R : Graph v) (allow : Fin g×Fin v→Bool) (y : Fin v) (i : Fin g) : List (Fin v) := by
  classical exact (List.finRange v).filter (fun z => decide (R.Adj y z ∧ allow (i,z)=true))

theorem request_reindex (R : Graph v) (allow : Fin g×Fin v→Bool) (q : Request v g) (f : Fin v→Rat) :
    requestTest R allow q f=((tailIndex R allow q.1 q.2).map f).sum := by
  classical
  let T := (incidentTags R q.1).filter (fun t => allow (q.2,t.arc.2))
  let A := T.map (fun t => t.arc.2)
  have nd : A.Nodup := nodup_key_of_injective_on _ _ ((incident_tags_nd R q.1).filter _)
    (fun {x y} hx hy e => unique_incident_tip (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 e)
  have perm : A.Perm (tailIndex R allow q.1 q.2) :=
    (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange _).filter _)).mpr (fun z => by
      unfold A T
      simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map]
      constructor
      · rintro ⟨t,⟨h,a⟩,e⟩
        exact ⟨neighbor_tag_exact.mpr ⟨t,h,e⟩,e ▸ a⟩
      · rintro ⟨h,a⟩
        obtain ⟨t,ht,e⟩ := neighbor_tag_exact.mp h
        exact ⟨t,⟨ht,e.symm ▸ a⟩,e⟩)
  unfold requestTest
  have e : (T.map fun t => f t.arc.2).sum=(A.map f).sum := by simp only [A,List.map_map,Function.comp_def]
  exact e.trans (rat_sum_perm perm f)

end BHPT.TerminalMoments

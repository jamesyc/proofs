module
public import BHPT.SmallCorePartnerAnchor
public import BHPT.SmallCoreOriginalLeafFrame
public import BHPT.SmallCoreGroupLengths

@[expose] public section

namespace BHPT.SmallCore.Regular.Partner
open MultiLeaf DiffuseOwner
variable {F : Family g} {w : Nat} {H : Graph w} (i : Fin g)
  (f : PartialEmbedding (F i).graph H (sites (F i)))

noncomputable def branch : LeafGroup F w :=
  ⟨F i,[i],fun h => NamedRoster.singleton i rfl h,
    Frame.from_anchor f (pivot _) (plant _) (includes _)⟩

theorem live : (branch i f).poses=(sites (F i)).map f.image := rfl
theorem before : (branch i f).old=f.payment (fun _ => true) := rfl

theorem tail_fan {u : Fin (F i).order} (um : u∈sites (F i)) :
    ((branch i f).atTail (f.image u)).length =
      ((withheldLeaves (F i).graph u).filter (fun y => decide (y∉sites (F i)))).length := by
  let P := Frame.from_anchor f (pivot _) (plant _) (includes _)
  have fan := (Frame.from_anchor_fan f (pivot _) (plant _) (includes _) u).length_eq
  apply Eq.trans _ fan
  unfold LeafGroup.atTail LeafGroup.tails
  rw [List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro y ym
  change decide (f.image (P.parent y)=f.image u)=decide (P.parent y=u)
  apply decide_eq_decide.mpr
  exact ⟨fun h => f.injectiveOn (P.parentLive _ ym) um h,fun e => congrArg _ e⟩

theorem primary_mass :
    ((branch i f).atTail (f.image (pivot (F i)))).length=tipCount (F i) (pivot (F i)) := by
  rw [tail_fan i f (plant _),List.filter_eq_self.mpr
    (fun _ m => decide_eq_true (root_intact _ m))]

theorem tail_cost {x : Fin w} (h : x∈(branch i f).poses) :
    ((branch i f).atTail x).length≤tipCount (F i) (pivot (F i)) := by
  rw [live] at h
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp h
  rw [tail_fan i f um]
  exact Nat.le_trans (List.length_filter_le _ _) (dominant _ u)

theorem half_mass {x : Fin w} (h : x≠f.image (pivot (F i))) :
    2*((branch i f).atTail x).length≤(F i).size := by
  let b := branch i f
  by_cases yes : x∈b.tails
  · have m := tail_cost i f (b.tails_live yes)
    rw [←primary_mass i f] at m
    have l := b.two_tails h
    have tot : b.old.length+b.tails.length=(F i).size := b.pending_and_old
    change (b.atTail x).length≤(b.atTail _).length at m
    change 2*(b.atTail x).length≤_
    omega
  rw [b.atTail_none yes];simp

theorem charge : (branch i f).old.length≤(F i).coreCount := by
  have a : (branch i f).old.length+1=(sites (F i)).length :=
    (branch i f).seed_count (unique (F i))
  exact Nat.le_of_add_le_add_right (a ▸ width _)

end BHPT.SmallCore.Regular.Partner

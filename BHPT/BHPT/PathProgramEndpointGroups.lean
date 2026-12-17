module
public import BHPT.PathProgramEndpointRows

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.AtomPrep.Parity CPrecharge
variable {b g : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}
  {C : Plans B} (E : Exterior C b)
local notation "V" => Fin (hostOrder b)

private def groupAddresses (J : List (Fin g)) : List (CropAddress C) :=
  J.flatMap fun i=>(List.finRange (C i).count).map (Sigma.mk i)

private theorem group_mem (J : List (Fin g)) (a : CropAddress C) :
    a∈groupAddresses J ↔ a.1∈J := by
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact hj
  · intro h
    exact List.mem_flatMap.mpr ⟨a.1,h,List.mem_map.mpr ⟨a.2,List.mem_finRange _,by cases a;rfl⟩⟩

private theorem group_nd (J : List (Fin g)) (nd : J.Nodup) :
    (groupAddresses (C:=C) J).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j _=>List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne h=>ne (by cases h;rfl))),?_⟩
  apply nd.imp
  intro i j ne x hx y hy eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg Sigma.fst eq)

private theorem grouped_ends (J : List (Fin g)) (x : V) :
    endIncidence x ((groupAddresses (C:=C) J).map (endsAt E)) =
    J.countP (fun i=>decide (i∈OddActual.anchored E x)) := by
  have row (i : Fin g) :
      endIncidence x ((List.finRange (C i).count).map (fun a=>endsAt E ⟨i,a⟩)) =
      (OddActual.active E i x).length := by
    unfold endIncidence OddActual.active OddActual.tipList
    rw [←List.countP_eq_length_filter,List.countP_flatMap,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    change point x (OddActual.image E i (a,false))+point x (OddActual.image E i (a,true)) =
      ([(a,false),(a,true)] : List (OddActual.Tip (C:=C) i)).countP (fun z=>OddActual.image E i z==x)
    rw [List.countP_cons,List.countP_cons,List.countP_nil]
    have h' : (x=OddActual.image E i (a,false)) ↔ OddActual.image E i (a,false)=x := Eq.comm
    have k' : (x=OddActual.image E i (a,true)) ↔ OddActual.image E i (a,true)=x := Eq.comm
    by_cases h : OddActual.image E i (a,false)=x <;> by_cases k : OddActual.image E i (a,true)=x <;>
      simp [point,h',k',h,k]
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [groupAddresses,List.flatMap_cons,List.map_append,ends_concat,List.map_map]
    change endIncidence x ((List.finRange (C i).count).map (fun a=>endsAt E ⟨i,a⟩))+
      endIncidence x ((groupAddresses (C:=C) J).map (endsAt E)) = _
    rw [row,List.countP_cons,ih]
    have m : (i∈OddActual.anchored E x) ↔ 0<(OddActual.active E i x).length := by
      simp [OddActual.anchored]
    have e := OddActual.active_small E i x
    by_cases h : i∈OddActual.anchored E x
    · have p := m.mp h
      have e' : (OddActual.active E i x).length=1 := by omega
      simp [h,e',Nat.add_comm]
    · have p : ¬0<(OddActual.active E i x).length := fun z=>h (m.mpr z)
      have e' : (OddActual.active E i x).length=0 := by omega
      simp [h,e']

/-- Any literal group filter on the crop addresses counts exactly the
occupied rows in that group, since two tips of one guest cannot collide. -/
theorem group_incidence (J : List (Fin g)) (nd : J.Nodup) (f : CropAddress C→Bool)
    (tag : ∀ a,f a=true↔a.1∈J) (x : V) :
    endIncidence x (((realAddresses C).filter f).map (endsAt E)) =
    J.countP (fun i=>decide (i∈OddActual.anchored E x)) := by
  have real : (realAddresses C).Nodup := ticket_nodup C
  have p := (List.perm_ext_iff_of_nodup (real.filter f) (group_nd (C:=C) J nd)).mpr
    (fun a=>by rw [List.mem_filter,tag,group_mem];exact ⟨fun h=>h.2,fun h=>⟨real_mem a,h⟩⟩)
  exact (ends_permute x (p.map (endsAt E))).trans (grouped_ends E J x)

end BHPT.PathCase.StageG.CPanel

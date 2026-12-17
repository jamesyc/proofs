module
public import BHPT.SmallCorePartyPlace

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}

namespace Party
variable (P : List (Z.Party t))

def seats (spare : Nat) := P.filterMap (fun a => if s : a.seated then some (a.seat spare s) else none)
def freeGroups := P.filterMap (fun a => if a.seated then none else some a.b)

theorem mem_seats {c : Z.Crown spare} :
    c∈seats P spare ↔ ∃ a∈P,∃ s : a.seated,a.seat spare s=c := by
  rw [seats,List.mem_filterMap]
  apply exists_congr
  intro a
  by_cases s : a.seated <;> simp [s]

theorem mem_free {b : LeafGroup F (m+1+p)} :
    b∈freeGroups P ↔ ∃ a∈P, ¬ a.seated ∧ a.b=b := by
  rw [freeGroups,List.mem_filterMap]
  apply exists_congr
  intro a
  by_cases s : a.seated <;> simp [s]

theorem split (spare : Nat) :
    ((seats P spare).map Crown.group ++ freeGroups P).Perm (P.map Party.b) := by
  induction P with
  | nil => exact .rfl
  | cons a P ih =>
    by_cases s : a.seated
    · simp only [seats,freeGroups,List.filterMap_cons,dite_eq_left s,ite_eq_left s,
        List.map_cons,List.cons_append,seat_group]
      exact ih.cons _
    simp only [seats,freeGroups,List.filterMap_cons,dite_eq_right s,ite_eq_right s,List.map_cons]
    exact List.perm_middle.trans (ih.cons _)

theorem names : (P.map Party.b).flatMap LeafGroup.ids=P.map Party.i := by
  induction P with
  | nil => rfl
  | cons a P ih => rw [List.map_cons,List.flatMap_cons,a.ids,ih];rfl

theorem sep (spare : Nat) : (seats P spare).Pairwise Crown.Compatible := by
  have all (c) (m : c∈seats P spare) : c.bans=[] := by
    obtain ⟨a,_,s,rfl⟩ := (mem_seats P).mp m
    exact a.seat_no_bans s
  apply List.pairwise_iff_getElem.mpr
  intro i j hi _ _ _ y ym
  exact False.elim (List.not_mem_nil ((all _ (List.getElem_mem hi)) ▸ ym))

theorem duty_count (y : Fin (m+1+p)) :
    mass (P.map Party.b) (fun b => (b.atTail y).length)=waiting P y := by
  simp only [waiting,duty,bucket,List.filter_flatMap,List.length_flatMap,mass,List.map_map,
    LeafGroup.atTail,Function.comp_def,id_eq]

theorem primary_paid (spare : Nat) {x : Fin (m+1)}
    (h : ∃ a∈P,slot F m a.i=x ∧ tall F n a.i=true)
    (xm : x∈excluded F m D) :
    ∃ c∈seats P spare,c.key=x ∧ c.rich := by
  obtain ⟨a,am,rfl,tall⟩ := h
  exact ⟨_,(mem_seats P).mpr ⟨a,am,xm,rfl⟩,rfl,by
    change n≤10*((a.seat spare xm).group.atTail _).length
    rw [seat_group]
    exact a.rich tall⟩

end Party
end BHPT.SmallCore.Regular.Layout

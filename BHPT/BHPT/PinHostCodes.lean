module
public import BHPT.PinProjection
public import BHPT.GraphLemmas

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {v g m : Nat}

def indexIn [DecidableEq α] (L : List α) (x : α) (h : x∈L) : Fin L.length :=
  ⟨L.idxOf x,List.idxOf_lt_length_of_mem h⟩

theorem index_injective [DecidableEq α] {L : List α} {x y : α} {hx : x∈L} {hy : y∈L}
    (eq : indexIn L x hx=indexIn L y hy) : x=y := by
  have values := congrArg (fun i : Fin L.length => L[i.val]) eq
  have a := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have b := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  exact a.symm.trans (values.trans b)

def slotTable (g v : Nat) : List (Fin g×Fin v) :=
  (List.finRange g).flatMap fun i => (List.finRange v).map fun y => (i,y)

theorem slot_in_table (i : Fin g) (y : Fin v) : (i,y)∈slotTable g v :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩⟩

def PinName.edge (a : PinName v g) : Edge v := Edge.ofDistinct a.host a.tip a.distinct

theorem physical_name_exact {a b : PinName v g} (eq : a.edge=b.edge) : samePhysical a b := by
  have e := congrArg Subtype.val eq
  unfold PinName.edge Edge.ofDistinct at e
  split at e <;> split at e
  · exact .inl ⟨(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩
  · exact .inr ⟨(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩
  · exact .inr ⟨(Prod.mk.inj e).2,(Prod.mk.inj e).1⟩
  · exact .inl ⟨(Prod.mk.inj e).2,(Prod.mk.inj e).1⟩

def pinLine (a : PinName v g) :
    PinColor.Line (Edge.complete v).length (slotTable g v).length :=
  (indexIn _ a.edge (Edge.mem_complete a.edge),indexIn _ (a.guest,a.tip) (slot_in_table a.guest a.tip))

def hubIncidence (home : Fin g→Fin v→Prop) : Name v g→Name v g→Prop
  | .inl x,.inr i => home i x
  | .inr i,.inl x => home i x
  | _,_ => False

theorem hub_incidence_symm (home : Fin g→Fin v→Prop) {a b : Name v g}
    (h : hubIncidence home a b) : hubIncidence home b a := by
  cases a <;> cases b <;> exact h

/-- The exact physical-pair and guest-slot indexing of the master pin
bank, derived from the real host labels and hub incidence. Distinct
copies can have identical pin names, but then they clash at both ports. -/
def actualProjection (token : Fin m→PinName v g) (home : Fin g→Fin v→Prop)
    (mem : ∀ x,home (token x).guest (token x).host) :
    PinProjection (fun x => pinLine (token x)) v g where
  token := token
  incidence := hubIncidence home
  symmetric := hub_incidence_symm home
  pin_incidence := mem
  physical_exact {x y} h := physical_name_exact (index_injective
    (hx := Edge.mem_complete (token x).edge) (hy := Edge.mem_complete (token y).edge) h)
  slot_exact {x y} h :=
    let e := index_injective (hx := slot_in_table (token x).guest (token x).tip)
      (hy := slot_in_table (token y).guest (token y).tip) h
    ⟨(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩

end BHPT.AtomPrep.PinMerge

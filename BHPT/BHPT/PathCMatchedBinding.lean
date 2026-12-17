module
public import BHPT.PathCUnpaidPins

@[expose] public section

/-! Residual-graph jobs retain original-crop names when lifted. The
offset serial exists only to keep the binding domains of C.1 and C.3
disjoint; it never chooses a different crop. -/
namespace BHPT.PathCase.CPrecharge.Named
open BHPT.SmallCore

variable {b m k : Nat} {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} {G : Graph (hostOrder b)}

def residualWork (N : Named A) (G : Graph (hostOrder b))
    (live : N.menu.heldEdges⊆G.edges) (free : Fin (originalLength N.addr+1)→Fin (hostOrder b)→Bool)
    (serial : Nat) : Work G m :=
  ⟨serial,N.addr.1,originalLength N.addr,N.menu,free,live⟩

variable (N : Fin k→Named A) (live : ∀ i,(N i).menu.heldEdges⊆G.edges)
  (free : ∀ i : Fin k,Fin (originalLength (N i).addr+1)→Fin (hostOrder b)→Bool) (base : Nat)

def residualWorks : List (Work G m) :=
  (List.finRange k).map (fun i => (N i).residualWork G (live i) (free i) (base+i.val))

@[simp] theorem residual_serial (i : Fin k) :
    ((N i).residualWork G (live i) (free i) (base+i.val)).serial=base+i.val := rfl

def offsetOwner (d : CropAddress C) (J : CWork A) : CropAddress C :=
  if h : J.serial-base<k then (N ⟨J.serial-base,h⟩).addr else d

theorem offset_lookup (sub : G.edges ⊆ A.residual.edges) (d : CropAddress C) (i : Fin k) :
    offsetOwner N base d (Work.lift sub ((N i).residualWork G (live i) (free i) (base+i.val)))=(N i).addr := by
  unfold offsetOwner
  have e : (Work.lift sub ((N i).residualWork G (live i) (free i) (base+i.val))).serial-base=i.val :=
    Nat.add_sub_cancel_left _ _
  simp [e,i.isLt]

def residualBinding (sub : G.edges ⊆ A.residual.edges)
    (d : CropAddress C) (inj : ∀ {i j},(N i).addr=(N j).addr→i=j)
    (safer : ∀ i p x,free i p x=true→(N i).raw p x=true) :
    Binding A ((residualWorks N live free base).map (Work.lift sub)) where
  once := by
    rw [residualWorks,List.map_map]
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp (fun ne eq => ne (Fin.ext (Nat.add_left_cancel
      (congrArg Work.serial eq))))
  owner := offsetOwner N base d
  nameless := by
    intro j hj K hK eq
    rw [residualWorks,List.map_map] at hj hK
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hK
    change offsetOwner N base d (Work.lift sub ((N i).residualWork G (live i) (free i) (base+i.val)))=
      offsetOwner N base d (Work.lift sub ((N k).residualWork G (live k) (free k) (base+k.val))) at eq
    rw [offset_lookup,offset_lookup] at eq
    rw [inj eq]
  length := by
    intro J h
    rw [residualWorks,List.map_map] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp only [Function.comp_def,offset_lookup]
    rfl
  row := by
    intro J h
    rw [residualWorks,List.map_map] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp only [Function.comp_def,offset_lookup]
    rfl
  left := by
    intro J h
    rw [residualWorks,List.map_map] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp only [Function.comp_def,offset_lookup]
    exact (N i).start
  right := by
    intro J h
    rw [residualWorks,List.map_map] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp only [Function.comp_def,offset_lookup]
    exact (N i).last
  freeOld := by
    intro J h
    rw [residualWorks,List.map_map] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp only [Function.comp_def]
    rw [offset_lookup N live free base sub d i]
    intro p x hx
    exact Bool.eq_false_iff.mpr (fun f => Bool.noConfusion
      ((safer i p (A.image (N i).addr.1 x) f).symm.trans ((N i).rawOld p x hx)))
  fixedOld := by
    intro J h
    rw [residualWorks,List.map_map] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp only [Function.comp_def]
    rw [offset_lookup N live free base sub d i]
    exact (N i).fixedOld

end BHPT.PathCase.CPrecharge.Named

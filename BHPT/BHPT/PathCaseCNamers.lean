module
public import BHPT.PathCaseCOriginalReceipt
public import BHPT.PathCaseCShapes

@[expose] public section

/-! Name C's immutable original requests before routing. Every menu
attaches to one true crop, and fresh roles protect earlier image
and all explicitly reserved in-row sites. -/
namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

variable {b m r : Nat} {Fam : Family m} {BP : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans BP} (A : Exterior C b)

structure Named where
  addr : CropAddress C
  menu : FixedMenu (hostOrder b) (originalLength addr)
  raw : Fin (originalLength addr+1)→Fin (hostOrder b)→Bool
  live : menu.heldEdges⊆A.residual.edges
  start : (0:Fin (originalLength addr+1))∈menu.fixed ∧ menu.names 0=leftEnd A addr
  last : Fin.last (originalLength addr)∈menu.fixed ∧ menu.names (Fin.last (originalLength addr))=rightEnd A addr
  rawOld : ∀ i x,¬(C addr.1).cutInterior x→ raw i (A.image addr.1 x)=false
  fixedOld : ∀ i∈menu.fixed,0<i.val→i.val<originalLength addr→∀ x,¬(C addr.1).cutInterior x→
    menu.names i≠A.image addr.1 x

namespace Named

def work (J : Named A) (i : Nat) : CWork A :=
  ⟨i,J.addr.1,originalLength J.addr,J.menu,J.raw,J.live⟩

variable (R : Fin r→Named A)

def works : List (CWork A) := (List.finRange r).map fun a => (R a).work A a.val

theorem serial_inj {a c : Fin r} (e : (R a).work A a.val=(R c).work A c.val) : a=c :=
  Fin.ext (congrArg Work.serial e)

theorem works_nd : (works A R).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange r).imp (fun h e => h (serial_inj A R e)))

def owner (d : CropAddress C) (J : CWork A) : CropAddress C :=
  if h : J.serial<r then (R ⟨J.serial,h⟩).addr else d

@[simp] theorem owner_at (d : CropAddress C) (i : Fin r) :
    owner A R d ((R i).work A i.val)=(R i).addr := by
  change (if h : i.val<r then (R ⟨i.val,h⟩).addr else d)=(R i).addr
  rw [dite_eq_left i.isLt]

def bind (d : CropAddress C) (noRepeat : ∀ {i k},(R i).addr=(R k).addr→i=k) :
    Binding A (works A R) where
  once := works_nd A R
  owner := owner A R d
  nameless := by
    intro J H K M h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp H
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp M
    rw [owner_at,owner_at] at h
    rw [noRepeat h]
  length := by
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [owner_at]
    rfl
  row := by
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [owner_at]
    rfl
  left := by
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [owner_at]
    exact (R i).start
  right := by
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [owner_at]
    exact (R i).last
  freeOld := by
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [owner_at]
    exact (R i).rawOld
  fixedOld := by
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [owner_at]
    exact (R i).fixedOld

theorem prepare (d : CropAddress C) (noRepeat : ∀ {i k},(R i).addr=(R k).addr→i=k)
    (ignore : List (Fin (hostOrder b))) (cap fixed edges rows cold maxLen : Nat)
    (room : Work.Input (works A R) ignore cap fixed edges rows cold maxLen) :
    ∃ G : Graph (hostOrder b),∃ E : PaidOriginal A G,
      (∀ a,E.early a↔∃ J,(R J).addr=a) ∧
      ∀ e∈A.residual.edges,e∉G.edges→∃ a h,e∈(E.route a h).edges := by
  obtain ⟨P,eq,nd,apart,held,caps⟩ := Work.sweep (works A R) ignore cap fixed edges rows cold maxLen room
  obtain ⟨E,early,paid⟩ := original_receipt A _ (bind A R d noRepeat) P eq nd apart
  refine ⟨_,E,?_,?_⟩
  · intro a
    rw [early]
    constructor
    · rintro ⟨J,h,e⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      change owner A R d ((R i).work A i.val)=a at e
      rw [owner_at] at e
      exact ⟨i,e⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(R i).work A i.val,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,owner_at A R d i⟩
  · intro e he no
    apply paid
    exact Classical.byContradiction (fun h => no (Hall.mem_without.mpr ⟨he,h⟩))

end Named
end BHPT.PathCase.CPrecharge

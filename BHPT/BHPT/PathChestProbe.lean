module
public import BHPT.PathChestCyclic

@[expose] public section

/-! An orientation probe is a conjunction of incidences from one
variable index to distinct fixed colour-centres. Its frozen gate
may test cross edges, the vortex pool, guest masks, or any other
data fixed before the two side orientations. -/

namespace BHPT.PathCase
open Orientation
variable {b j : Nat}

structure Pole (b : Nat) where
  plus : Bool
  base : Fin b
  forward : Bool
  deriving DecidableEq

namespace Pole

def label (p : Pole b) := (p.plus,p.base)
def ray (p : Pole b) (z : Fin b) : Arc b :=
  if p.forward then (p.base,z) else (z,p.base)

@[simp] theorem name_ray (p : Pole b) (z : Fin b) :
    name (p.ray z) = name (p.base,z) := by
  unfold ray
  split
  · rfl
  · exact name_swap (p.base,z)

def physical (C : Chest b j) (p : Pole b) (z : Fin b) :=
  decide (name (p.base,z) ∈ (C.side p.plus).edges.map Subtype.val)

def sees (A : Direction b) (p : Pole b) (z : Fin b) :=
  decide (p.ray z ∈ A p.plus)

theorem available {C : Chest b j} {p : Pole b} {z : Fin b}
    (h : physical C p z = true) :
    z ≠ p.base := by
  obtain ⟨e,_,eq⟩ := List.mem_map.mp (of_decide_eq_true h)
  apply Ne.symm
  apply name_preserves_loop_freedom (e := (p.base,z)) |>.mp
  rw [← eq]
  exact Edge.low_ne_high e

theorem sees_physical {C : Chest b j} {A : Direction b}
    (act : ∀ s, Orients (C.side s) (A s)) {p : Pole b} {z : Fin b}
    (h : sees A p z = true) : physical C p z = true := by
  apply decide_eq_true
  rw [← p.name_ray z]
  exact (act p.plus).mem_iff.mp (List.mem_map_of_mem (of_decide_eq_true h))

end Pole

structure SideProbe (b : Nat) where
  gate : Fin b → Bool
  poles : List (Pole b)
  separate : (poles.map Pole.label).Nodup

namespace SideProbe

def before (T : SideProbe b) (C : Chest b j) (z : Fin b) :=
  T.gate z && T.poles.all (fun p => p.physical C z)

def after (T : SideProbe b) (A : Direction b) (z : Fin b) :=
  T.gate z && T.poles.all (fun p => p.sees A z)

def raw (T : SideProbe b) (C : Chest b j) :=
  (List.finRange b).countP (T.before C)

def hits (T : SideProbe b) (A : Direction b) :=
  (List.finRange b).countP (T.after A)

theorem survivors {T : SideProbe b} {C : Chest b j} {A : Direction b}
    (act : ∀ s, Orients (C.side s) (A s)) {z : Fin b} (h : T.after A z = true) :
    T.before C z = true := by
  simp only [after,Bool.and_eq_true_iff,List.all_eq_true] at h
  simp only [before,Bool.and_eq_true_iff,List.all_eq_true]
  exact ⟨h.1, fun p hp => Pole.sees_physical act (h.2 p hp)⟩

def single (s : Bool) (x : Fin b) : SideProbe b :=
  ⟨fun _ => true, [⟨s,x,true⟩], by simp⟩

def path (s : Bool) (u w : Fin b) (ne : u ≠ w) : SideProbe b :=
  ⟨fun _ => true, [⟨s,u,true⟩,⟨s,w,false⟩], by simp [Pole.label, ne]⟩

theorem path_hits (A : Direction b) (s : Bool) (u w : Fin b) (ne : u ≠ w) :
    (path s u w ne).hits A = (candidates (A s) (u,w)).length := by
  rw [hits,List.countP_eq_length_filter]
  unfold candidates
  congr 2
  funext z
  simp [path,after,Pole.sees,Pole.ray]

theorem single_hits (A : Direction b) (s : Bool) (x : Fin b) (nd : (A s).Nodup) :
    (single s x).hits A = out (A s) x := by
  let N := (A s).filter fun e => decide (e.1 = x)
  have hnd : (N.map Prod.snd).Nodup := by
    apply nodup_key (nd.filter _)
    intro a ha d hd eq
    have ea : a.1 = x := of_decide_eq_true (List.mem_filter.mp ha).2
    have ed : d.1 = x := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Prod.ext (ea.trans ed.symm) eq
  have perm : ((List.finRange b).filter ((single s x).after A)).Perm (N.map Prod.snd) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) hnd).mpr
    intro z
    simp only [List.mem_filter,List.mem_finRange,true_and,List.mem_map]
    simp [N,single,after,Pole.sees,Pole.ray]
  rw [hits,List.countP_eq_length_filter,perm.length_eq,List.length_map]
  rfl

end SideProbe

end BHPT.PathCase

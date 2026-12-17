module
public import BHPT.AtomDecompKlinks

@[expose] public section

/-! A weighted identity on actual anchor names. Specializing to
indicators certifies point and set multiplicity, including repetitions
of the same physical edge in different guests. -/
namespace BHPT.AtomPrep.AnchorTopology
open Decomp
variable {T : Tree} {K : Nat}

private theorem one_term {n : Nat} (f : Fin n→Nat) (p : Fin n) (U : List (Fin n))
    (d : U.Nodup) (m : p∈U) :
    (U.map (fun x => (if decide (p=x) then 1 else 0)*f x)).sum=f p := by
  induction U with
  | nil => cases m
  | cons a U ih =>
    have k := List.nodup_cons.mp d
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl|h
    · have q : (U.map (fun x => (if decide (p=x) then 1 else 0)*f x)).sum=0 := by
        rw [List.map_congr_left (g:=fun _ => 0) (fun x m => by
          have e : p≠x := fun b => k.1 (b.symm ▸ m)
          simp [e]),DegreeLedger.sum_map_const,Nat.zero_mul]
      rw [q]
      simp
    · have ne : p≠a := fun b => k.1 (b ▸ h)
      rw [ih k.2 h]
      simp [ne]

private theorem weight_all {n : Nat} (f : Fin n→Nat) (U : List (Fin n)) (d : U.Nodup)
    (L : List (Fin n)) (m : L⊆U) :
    (U.map (fun x => (L.countP (fun y => decide (y=x)))*f x)).sum=(L.map f).sum := by
  induction L with
  | nil => simp [DegreeLedger.sum_map_const]
  | cons p L ih =>
    have eq := one_term f p U d (m (List.mem_cons_self ..))
    have t := ih (fun _ h => m (List.mem_cons_of_mem _ h))
    simp only [List.countP_cons,Nat.add_mul,List.map_cons,List.sum_cons]
    rw [Graph.sum_map_add,t,eq,Nat.add_comm]

private theorem linear_groups {n : Nat} (U : List (Fin n)) (a : Fin n→List (Fin n))
    (f : Fin n→Nat) :
    (U.map (fun x => (a x).length*f x)).sum + ((U.flatMap a).map f).sum =
      (U.map fun x => ((a x).map fun y => f x+f y).sum).sum := by
  induction U with
  | nil => simp
  | cons x U ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    rw [Graph.sum_map_add (a x) (fun _ => f x) f,DegreeLedger.sum_map_const,Nat.mul_comm (f x)]
    omega

namespace Sound
variable {D : AnchorTopology T K} (s : D.Sound)
include s

theorem old_empty {a} (m : a∈D.old) : D.earlier a=[] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ p => s.new_not_old (s.later p) m

theorem charged (f : Fin T.order→Nat) :
    (D.anchors.map (fun a => D.linkDegree a*f a)).sum =
      (D.newOrder.map (fun a => ((D.earlier a).map (fun p => f a+f p)).sum)).sum := by
  have sub : D.newOrder.flatMap D.earlier ⊆ D.anchors := by
    intro p m
    obtain ⟨_,_,v⟩ := List.mem_flatMap.mp m
    exact s.previous v
  have old : (D.old.map (fun a => (D.earlier a).length*f a)).sum=0 := by
    rw [List.map_congr_left (g:=fun _ => 0) (fun a m => by simp [s.old_empty m]),
      DegreeLedger.sum_map_const,Nat.zero_mul]
  simp only [linkDegree,Nat.add_mul]
  rw [Graph.sum_map_add,weight_all _ _ s.anchorsDistinct _ sub,anchors,List.map_append,
    List.sum_append,old,Nat.zero_add]
  exact linear_groups D.newOrder D.earlier f

theorem link_sum : (D.anchors.map D.linkDegree).sum=2*D.linkCount := by
  have h := s.charged (fun _ => 1)
  have eq : ∀ L : List (Fin T.order), (L.map (fun x => 2*(D.earlier x).length)).sum =
      2*(L.map (fun x => (D.earlier x).length)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Nat.mul_add]
  simpa only [Nat.mul_one,show 1+1=(2:Nat) from rfl,DegreeLedger.sum_map_const,eq,linkCount] using h

theorem incident_charge (q : Fin T.order→Bool) :
    ((D.anchors.filter q).map D.linkDegree).sum =
      (D.newOrder.map (fun a => ((D.earlier a).map
        (fun p => (if q a then 1 else 0)+(if q p then 1 else 0))).sum)).sum := by
  rw [←s.charged (fun a => if q a then 1 else 0)]
  generalize D.anchors=L
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases e : q x <;> simp [e,ih]

theorem hub_free (a p) (m : p∈D.earlier a) : a∉D.hubs ∧ p∉D.hubs :=
  ⟨s.not_hub (s.later m),s.previous_nonhub m⟩

end Sound
end BHPT.AtomPrep.AnchorTopology

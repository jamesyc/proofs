module
public import BHPT.PathChestRankThree

@[expose] public section

/-! The output of a matching is a literal list of oriented
triangles.  In particular, uniqueness holds across all three
classes of paid edges simultaneously. -/
namespace BHPT.PathCase.Engine.Round
open Nibble Linear
variable {b : Nat}

def real (e : EdgeRef b) : Dart (Site b) := inRole e.1 e.2

theorem real_inj {e f : EdgeRef b} (h : real e = real f) : e = f :=
  congrArg (fun z : Dart (Site b) => (z.1.1,z.1.2,z.2.2)) h

def bill (L : List (Trio b)) : ArcStock b := (L.flatMap refs).map real

def triangle (d : Trio b) : Face (Site b) := ⟨(.x,d.1),(.y,d.2.1),(.z,d.2.2)⟩

theorem paid (L : List (Trio b)) : Tiled (bill L) := by
  refine ⟨L.map triangle,?_⟩
  rw [bill,List.flatMap_map,List.map_flatMap]
  exact .refl _

theorem real_mem {L : List (Trio b)} {e : EdgeRef b} :
    real e ∈ bill L ↔ e ∈ L.flatMap refs := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    exact real_inj eq ▸ ha
  exact List.mem_map_of_mem

theorem real_iff {L : List (Trio b)} {c : Role} {x y : Fin b} :
    ((c,x),(c.next,y)) ∈ bill L ↔ ∃ d ∈ L, arm d c = (c,x,y) := by
  rw [show ((c,x),(c.next,y)) = real (c,x,y) from rfl,real_mem,List.mem_flatMap]
  simp only [ref_mem]

theorem bill_valid {E : ArcStock b} {d : Trio b} (v : Valid E)
    (ok : boundary E .x d.1 d.2.1 d.2.2) {e : EdgeRef b} (he : e ∈ refs d) :
    real e ∈ E := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
  have abc : contact E Role.x Role.x.next d.1 d.2.1 ∧
      contact E Role.y Role.y.next d.2.1 d.2.2 ∧
      contact E Role.z Role.z.next d.2.2 d.1 := by
    rw [boundary_eq,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ok
  cases c with
  | x => exact (direction_iff v .x _ _).mp abc.1
  | y => exact (direction_iff v .y _ _).mp abc.2.1
  | z => exact (direction_iff v .z _ _).mp abc.2.2

theorem bill_subset {E : ArcStock b} {L : List (Trio b)} (v : Valid E)
    (ok : ∀ d ∈ L, boundary E .x d.1 d.2.1 d.2.2) : bill L ⊆ E := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨d,hd,p⟩ := List.mem_flatMap.mp hr
  exact bill_valid v (ok d hd) p

namespace Book
variable {B : Book b}
def chosen (S : State B.net) := S.matching.map B.proposal

theorem selected (S : State B.net) : chosen (B:=B) S ⊆ B.offered := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
  exact B.live i

theorem legal_set {L : List (Fin B.bids)} (dis : L.Pairwise (Away B.net)) :
    ((L.map B.proposal).flatMap refs).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons i L ih =>
    have d := List.pairwise_cons.mp dis
    rw [List.map_cons,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨refs_simple _,ih d.2,?_⟩
    intro e he f hf eq
    subst f
    obtain ⟨x,hx,hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact d.1 j hj _ ((B.locate i _).mpr he) ((B.locate j _).mpr hf)

theorem chosen_simple (S : State B.net) : (bill (chosen (B:=B) S)).Nodup :=
  nodup_key (legal_set (B:=B) S.disjoint) (fun _ _ _ _ eq => real_inj eq)

end Book
end BHPT.PathCase.Engine.Round

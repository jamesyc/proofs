module
public import BHPT.PathChestBridgeMenu

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

/-! Monitor future rows and columns of the evolving deletion sets.
The score sees the actual inner arc ID, not the site whose choice
created it. -/
open SmallCore

abbrev Watch (b : Nat) := Site b × Bool × Fin b

def middle (u : Site b) (e : Dart (Fin b)) : Rim b :=
  ((u.1.next,e.1),(u.1.prev,e.2))

def label (e : Rim b) := (e.1.2,e.2.2)
def axis (r : Bool) (e : Dart (Fin b)) := if r then e.1 else e.2

def watch (Y : ArcStock b) (I : List (Fin b)) (t : Watch b) (e : Rim b) :=
  decide (e.1.1 = t.1.1.next ∧ axis t.2.1 (label e) = t.2.2 ∧
    axis (!t.2.1) (label e) ∈ wing Y I t.1 (!t.2.1))

def event (Y : ArcStock b) (I : List (Fin b)) (t : Watch b)
    (v : Site b) (x : Dart (Fin b)) :=
  decide (v.1 = t.1.1 ∧ axis t.2.1 x = t.2.2 ∧
    axis (!t.2.1) x ∈ wing Y I t.1 (!t.2.1))

theorem watch_eq (Y : ArcStock b) (I : List (Fin b)) (t : Watch b) (v : Site b) :
    watch Y I t ∘ middle v = event Y I t v := by
  have go : v.1.next = t.1.1.next ↔ v.1 = t.1.1 :=
    ⟨fun e => by have q := congrArg Role.prev e; rwa [Role.next_prev,Role.next_prev] at q,
     congrArg _⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,watch,event,label,middle,decide_eq_true_eq,go]

theorem Weave.sides {R : Stock (Fin b)} (q : Weave M L K R) (r : Bool) :
    (R.map (axis r)).Perm (if r then L else K) := by
  cases r
  · exact q.right
  · exact q.left

theorem Weave.wings {u : Site b} {Y : ArcStock b} {I : List (Fin b)}
    {R : Stock (Fin b)} (q : Weave M (wing Y I u true) (wing Y I u false) R) (r) :
    (R.map (axis r)).Perm (wing Y I u r) := by
  cases r
  · exact q.right
  · exact q.left

theorem wing_hit {u : Site b} {Y : ArcStock b} {I : List (Fin b)}
    {R : Stock (Fin b)} (q : Weave M (wing Y I u true) (wing Y I u false) R)
    {x} (hx : x ∈ R) (r) : axis r x ∈ wing Y I u r :=
  (q.wings r).subset (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem watch_single {u : Site b} {Y : ArcStock b} {I : List (Fin b)}
    {R : Stock (Fin b)} (q : Weave M (wing Y I u true) (wing Y I u false) R)
    (n : I.Nodup) (t : Watch b) :
    (R.map (middle u)).countP (watch Y I t) ≤ 1 := by
  rw [List.countP_map,watch_eq]
  have nd : (R.map (axis t.2.1)).Nodup := (q.wings _).symm.nodup (n.filter _)
  exact count_le_one_on R _ nd _ _ (fun _ _ h => (of_decide_eq_true h).2.1)

end BHPT.PathCase.Engine.Clear

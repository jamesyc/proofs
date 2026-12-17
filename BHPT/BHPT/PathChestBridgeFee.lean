module
public import BHPT.PathChestBridgeWatch

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

def relevant (Y : ArcStock b) (I : List (Fin b)) (t : Watch b) (u : Site b) :=
  decide (u.1=t.1.1 ∧ t.2.2 ∈ wing Y I u t.2.1)

def shared (Y : ArcStock b) (I : List (Fin b)) (r : Bool) (u v : Site b) :=
  (wing Y I u r).filter (fun x => decide (x ∈ wing Y I v r))

def rent (Y : ArcStock b) (I : List (Fin b)) (d : Nat) (t : Watch b) (u : Site b) :=
  if u = t.1 then d else if relevant Y I t u then
    (shared Y I (!t.2.1) u t.1).length else 0

theorem axes {r : Bool} {e f : Dart (Fin b)}
    (h : axis r e = axis r f) (g : axis (!r) e = axis (!r) f) : e = f := by
  cases r
  · exact Prod.ext g h
  · exact Prod.ext h g

theorem distinct_event {I : List (Fin b)} {Y : ArcStock b} {u : Site b} (t : Watch b)
    (B : Options M (wing Y I u true) (wing Y I u false) n) :
    ((B.rows.flatten.filter (event Y I t u)).map (axis (!t.2.1))).Nodup := by
  apply nodup_key (B.spread.filter _)
  intro x hx y hy eq
  exact axes (r:=t.2.1)
    (((of_decide_eq_true (List.mem_filter.mp hx).2).2.1).trans
      (of_decide_eq_true (List.mem_filter.mp hy).2).2.1.symm) eq

theorem quota {I : List (Fin b)} {Y : ArcStock b} {u : Site b} (t : Watch b)
    (B : Options M (wing Y I u true) (wing Y I u false) n) :
    (B.rows.flatten.map (middle u)).countP (watch Y I t) ≤
      if relevant Y I t u then (shared Y I (!t.2.1) u t.1).length else 0 := by
  rw [List.countP_map,watch_eq,List.countP_eq_length_filter,
    ←List.length_map (f:=axis (!t.2.1))]
  let available := if relevant Y I t u then shared Y I (!t.2.1) u t.1 else []
  have len : available.length = (if relevant Y I t u then
      (shared Y I (!t.2.1) u t.1).length else 0) := by
    unfold available; split <;> rfl
  rw [←len]
  apply (distinct_event t B).length_le_of_subset
  intro x hx
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hx
  obtain ⟨m,h⟩ := List.mem_filter.mp mem
  obtain ⟨w,W,E⟩ := of_decide_eq_true h
  obtain ⟨R,hR,p⟩ := List.mem_flatten.mp m
  have q := wing_hit (B.legal R hR) p
  have r : relevant Y I t u := decide_eq_true ⟨w,W ▸ q t.2.1⟩
  unfold available
  simp only [r,ite_true]
  exact List.mem_filter.mpr ⟨q _,decide_eq_true E⟩

theorem count_uniform {α : Type} (L : List (List α)) (p : α → Bool)
    (one : ∀ E ∈ L, E.countP p ≤ 1) : L.flatten.countP p ≤ L.length := by
  induction L with
  | nil => simp
  | cons E L ih =>
    rw [List.flatten_cons,List.countP_append,List.length_cons]
    have a := List.forall_mem_cons.mp one
    have c := a.1;have d := ih a.2
    omega

theorem rent_bound {I : List (Fin b)} {Y : ArcStock b} {u : Site b} (t : Watch b)
    (B : Options M (wing Y I u true) (wing Y I u false) n) (nd : I.Nodup) :
    (B.rows.map (List.map (middle u))).flatten.countP (watch Y I t) ≤ rent Y I n t u := by
  unfold rent
  split
  · have q := count_uniform (B.rows.map (List.map (middle u))) (watch Y I t)
    refine Nat.le_trans (q ?_) (Nat.le_of_eq (by rw [List.length_map,B.width]))
    intro P hp
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hp
    exact watch_single (B.legal _ hR) nd _
  · rw [← List.map_flatten]
    exact quota t B

end BHPT.PathCase.Engine.Clear

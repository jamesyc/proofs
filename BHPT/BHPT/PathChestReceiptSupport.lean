module
public import BHPT.PathChestMeasureRow

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

/-! A stated exact oriented cover can be read in the reverse
direction as a joint stock permutation. In particular it certifies
uniqueness of the outcomes queried by all the probes. -/

theorem weave {α : Type} (a b c : α) (X Y Z : List α) :
    (a::b::c::(X++Y++Z)).Perm ((a::X)++(b::Y)++(c::Z)) := by
  simp only [List.cons_append,List.append_assoc]
  apply List.Perm.cons
  have h := List.perm_append_comm_assoc [c] X (Y++Z)
  have g := List.perm_append_comm_assoc [b] X (c::(Y++Z))
  have z := List.perm_append_comm_assoc [c] Y Z
  exact ((List.Perm.cons b h).trans g).trans ((List.Perm.cons b z).append_left X)

theorem weave_list (L : List (Triangle b)) :
    (bill (L.map Cascade.triple)).Perm
      (((L.map Triangle.arc).map (inRole .x)) ++
        ((L.map Triangle.yz).map (inRole .y)) ++ ((L.map Triangle.zx).map (inRole .z))) := by
  induction L with
  | nil => exact .refl _
  | cons t L ih =>
    simp only [List.map_cons]
    exact (List.Perm.cons (inRole .x t.arc) (List.Perm.cons (inRole .y t.yz)
      (List.Perm.cons (inRole .z t.zx) ih))).trans (weave ..)

theorem woven (h : C.Cycles A L) : (bill (L.map Cascade.triple)).Perm (full C A) :=
  (weave_list L).trans (((h.xy.map (inRole .x)).append (h.yz.map (inRole .y))).append
    (h.zx.map (inRole .z)))

theorem distinct_bills (frame : C.Frame A) (h : C.Cycles A (L++K)) :
    (bill (L.map Cascade.triple)).Nodup := by
  have u := (woven h).symm.nodup (simple_full frame)
  rw [bill,List.map_append,List.flatMap_append,List.map_append] at u
  exact (List.nodup_append.mp u).1

theorem source_count (c : Role) (x : Fin b) (D : List (Trio b)) :
    ((bill D).map Prod.fst).count (c,x) = D.countP (fun d => Round.corner d c == x) := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    change ((.x,d.1)::(.y,d.2.1)::(.z,d.2.2)::(bill D).map Prod.fst).count (c,x) = _
    rw [List.count_cons,List.count_cons,List.count_cons,ih,List.countP_cons]
    cases c <;> simp [Round.corner] <;> grind

theorem observed_degree {h₀ : Rat} (frame : C.Frame A) (h : C.Cycles A L)
    (reg : Regular (full C A) (List.finRange b) (List.finRange b) p h₀)
    (c : Role) (x : Fin b) :
    Small (h₀*b) (((L.map Cascade.triple).countP (fun d => Round.corner d c == x):Rat)-p*b) := by
  have w := regular_out reg (x:=x) (by simp) c
  have loc : onCore (sites (List.finRange b)) (full C A) := by
    intro e _
    simp [at_site]
  rw [linear_out (valid_full frame) (simple_full frame) loc (List.nodup_finRange _),
    ←((woven h).map Prod.fst).count_eq,source_count,mass,List.length_finRange] at w
  exact w

end BHPT.PathCase.Engine.Measure

module
public import BHPT.PathChestCyclicCover

@[expose] public section

/-! Relating the original mixed language to ordinary (symmetric)
link intersections on three disjoint copies. The cyclic direction
of a realized link is always forced by its roles. -/
namespace BHPT.PathCase.Engine
open Orientation
variable {b j : Nat} {C : Chest b j} {A : Direction b} {E : ArcStock b}

def linked (E : ArcStock b) (x y : Site b) :=
  decide ((x,y) ∈ E ∨ (y,x) ∈ E)

theorem symm_link (E : ArcStock b) (x y : Site b) :
    linked E x y = linked E y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [linked,decide_eq_true_eq,or_comm]

theorem directed_link {x y : Site b} (valid : Valid E)
    (roles : x.1.next = y.1) :
    linked E x y = true ↔ (x,y) ∈ E := by
  rw [linked,decide_eq_true_eq]
  constructor
  · rintro (h|h)
    · exact h
    · have hx : y.1.next = x.1 := (valid _ h).1
      exact False.elim (Role.no_reverse x.1 ((congrArg Role.next roles).trans hx))
  · exact .inl

theorem role_mem_iff (s d : Role) (x z : Fin b) (L : List (Arc b)) :
    ((s,x),(s.next,z)) ∈ L.map (inRole d) ↔ s = d ∧ (x,z) ∈ L := by
  constructor
  · intro h
    have q := role_of_mem h
    obtain ⟨e,he,q'⟩ := List.mem_map.mp h
    have p := congrArg (fun a : Dart (Site b) => (a.1.2,a.2.2)) q'
    change e = (x,z) at p
    exact ⟨q, p ▸ he⟩
  · rintro ⟨rfl,h⟩
    exact List.mem_map.mpr ⟨(x,z),h,rfl⟩

def channels (C : Chest b j) (A : Direction b) : Role → List (Arc b)
  | .x => C.cross
  | .y => A true
  | .z => A false

theorem one_link (p : C.Frame A) (s : Role) (x z : Fin b) :
    linked (full C A) (s,x) (s.next,z) = true ↔ (x,z) ∈ channels C A s := by
  rw [directed_link (valid_full p) rfl]
  simp only [full,List.mem_append,role_mem_iff]
  cases s <;> simp [channels]

def aimed (c : Role) (v : Site b) : Literal b j :=
  match c,v.1 with
  | .x, .y => .cross v.2 false
  | .y, .x => .cross v.2 true
  | .y, .z => .side ⟨true,v.2,false⟩
  | .z, .y => .side ⟨true,v.2,true⟩
  | .z, .x => .side ⟨false,v.2,false⟩
  | .x, .z => .side ⟨false,v.2,true⟩
  | _, _ => .cross v.2 true

def fired (C : Chest b j) (A : Direction b) (z : Fin b) (l : Literal b j) :=
  l.atIndex C z && match l.inspect with
    | none => true
    | some p => p.sees A z

theorem aimed_iff (p : C.Frame A) {c : Role} {v : Site b} (d : c ≠ v.1) (z : Fin b) :
    fired C A z (aimed c v) = true ↔ linked (full C A) (c,z) v = true := by
  have go (a : Role) (x y : Fin b) : linked (full C A) (a.next,y) (a,x) = true ↔
      (x,y) ∈ channels C A a := by rw [symm_link,one_link p]
  rcases v with ⟨t,w⟩
  change c ≠ t at d
  cases c <;> cases t
  · exact False.elim (d rfl)
  · apply Iff.trans _ (one_link p .x z w).symm
    simp [fired,aimed,Literal.atIndex,Literal.inspect,channels]
  · apply Iff.trans _ (go .z w z).symm
    simp [fired,aimed,Literal.atIndex,Literal.inspect,Pole.sees,Pole.ray,channels]
  · apply Iff.trans _ (go .x w z).symm
    simp [fired,aimed,Literal.atIndex,Literal.inspect,channels]
  · exact False.elim (d rfl)
  · apply Iff.trans _ (one_link p .y z w).symm
    simp [fired,aimed,Literal.atIndex,Literal.inspect,Pole.sees,Pole.ray,channels]
  · apply Iff.trans _ (one_link p .z z w).symm
    simp [fired,aimed,Literal.atIndex,Literal.inspect,Pole.sees,Pole.ray,channels]
  · apply Iff.trans _ (go .y w z).symm
    simp [fired,aimed,Literal.atIndex,Literal.inspect,Pole.sees,Pole.ray,channels]
  · exact False.elim (d rfl)

theorem fired_all (C : Chest b j) (A : Direction b) (z : Fin b)
    (L : List (Literal b j)) :
    L.all (fired C A z) =
      (L.all (Literal.atIndex C z) &&
       (L.filterMap Literal.inspect).all (fun p => p.sees A z)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.all_cons,List.all_cons,List.filterMap_cons,ih]
    cases e : a.inspect <;> simp [fired,e] <;> grind

theorem pole_label (c : Role) (v : Site b)
    (p : Pole b) (h : (aimed (j:=j) c v).inspect = some p) : p.base = v.2 := by
  rcases v with ⟨t,i⟩
  cases c <;> cases t <;> simp [aimed,Literal.inspect] at h <;> subst p <;> rfl

theorem aimed_lawful (c : Role) (B : List (Site b)) (nd : (B.map Prod.snd).Nodup) :
    Literal.Lawful (B.map (aimed (j:=j) c)) := by
  induction B with
  | nil => exact List.nodup_nil
  | cons v L ih =>
    have a := List.nodup_cons.mp nd
    unfold Literal.Lawful
    rw [List.map_cons,List.filterMap_cons]
    cases h : (aimed (j:=j) c v).inspect with
    | none => exact ih a.2
    | some p =>
      refine List.nodup_cons.mpr ⟨?_,ih a.2⟩
      intro m
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp m
      obtain ⟨l,hl,hq'⟩ := List.mem_filterMap.mp hq
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hl
      have f : w.2 = v.2 := (pole_label c w q hq').symm.trans
        ((congrArg Prod.snd eq).trans (pole_label c v p h))
      exact a.1 (List.mem_map.mpr ⟨w,hw,f⟩)

end BHPT.PathCase.Engine

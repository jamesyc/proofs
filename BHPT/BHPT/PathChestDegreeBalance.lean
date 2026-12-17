module
public import BHPT.PathChestMixed

@[expose] public section

/-! Recover matrix margins from directed list balance on the
actual active index list, with no inaccessible edges counted. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {M I O : List (Fin b)}

theorem direction_iff (w : Valid E) (c : Role) (x y : Fin b) :
    contact E c c.next x y = true ↔ ((c,x),(c.next,y)) ∈ E :=
  directed_link w rfl

theorem linear_out (v : Valid E) (simple : E.Nodup) (core : onCore (sites M) E)
    (nd : M.Nodup) (c : Role) (x : Fin b) :
    degreeOut E M c x = ((E.map Prod.fst).count (c,x) : Rat) := by
  let L := M.filter (contact E c c.next x)
  let f := fun y : Fin b => ((c,x),(c.next,y))
  have k : (L.map f).Nodup := nodup_key (nd.filter _) fun _ _ _ _ eq =>
    congrArg (fun a : Dart (Site b) => a.2.2) eq
  have perm : (L.map f).Perm (E.filter (fun e => e.1 == (c,x))) := by
    apply (List.perm_ext_iff_of_nodup k (simple.filter _)).mpr
    intro a
    constructor
    · intro ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      exact List.mem_filter.mpr
        ⟨(direction_iff v c x y).mp (List.mem_filter.mp hy).2,by simp [f]⟩
    · intro ha
      obtain ⟨h,e'⟩ := List.mem_filter.mp ha
      have e : a.1 = (c,x) := beq_iff_eq.mp e'
      have t : a.2.1 = c.next := (v _ h).1.symm.trans
        (congrArg (fun p : Site b => p.1.next) e)
      have same : f a.2.2 = a := Prod.ext e.symm (Prod.ext t.symm rfl)
      refine List.mem_map.mpr ⟨a.2.2,List.mem_filter.mpr ⟨at_site.mp (core _ h).2,?_⟩,same⟩
      exact (direction_iff v c x _).mpr (show f a.2.2 ∈ E by rw [same];exact h)
  unfold degreeOut sideValue
  rw [sum_indicator,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  have e := perm.length_eq
  rw [List.length_map] at e
  exact congrArg (fun n : Nat => (n:Rat)) e

theorem linear_in (v : Valid E) (simple : E.Nodup) (core : onCore (sites M) E)
    (nd : M.Nodup) (c : Role) (x : Fin b) :
    degreeIn E M c x = ((E.map Prod.snd).count (c,x) : Rat) := by
  let L := M.filter (fun y => contact E c.prev c.prev.next y x)
  let f := fun y : Fin b => ((c.prev,y),(c.prev.next,x))
  have k : (L.map f).Nodup := nodup_key (nd.filter _) fun _ _ _ _ eq =>
    congrArg (fun a : Dart (Site b) => a.1.2) eq
  have perm : (L.map f).Perm (E.filter (fun e => e.2 == (c,x))) := by
    apply (List.perm_ext_iff_of_nodup k (simple.filter _)).mpr
    intro a
    constructor
    · intro ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      exact List.mem_filter.mpr
        ⟨(direction_iff v c.prev y x).mp (List.mem_filter.mp hy).2,by simp [f,c.prev_next]⟩
    · intro ha
      obtain ⟨h,e'⟩ := List.mem_filter.mp ha
      have e : a.2 = (c,x) := beq_iff_eq.mp e'
      have t : a.1.1.next = c := (v _ h).1.trans (congrArg Prod.fst e)
      have t' : c.prev = a.1.1 := (congrArg Role.prev t.symm).trans a.1.1.next_prev
      have same : f a.1.2 = a :=
        Prod.ext (Prod.ext t' rfl) ((congrArg (fun s => (s,x)) c.prev_next).trans e.symm)
      refine List.mem_map.mpr ⟨a.1.2,List.mem_filter.mpr ⟨at_site.mp (core _ h).1,?_⟩,same⟩
      exact (direction_iff v c.prev _ _).mpr (show f a.1.2 ∈ E by rw [same];exact h)
  unfold degreeIn sideValue
  rw [sum_indicator,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  have e := perm.length_eq
  rw [List.length_map] at e
  exact congrArg (fun n : Nat => (n:Rat)) e

def FullBalance (E : ArcStock b) (I O : List (Fin b)) :=
  ∀ c x, degreeOut E I c x + degreeOut E O c x =
    degreeIn E I c x + degreeIn E O c x

theorem linear_balance (v : Valid E) (simple : E.Nodup)
    (balance : Balanced E) (core : onCore (sites M) E)
    (nd : M.Nodup) (part : (I++O).Perm M) :
    FullBalance E I O := by
  have sub : M ⊆ I++O := fun _ h => part.mem_iff.mpr h
  have a : onCore (sites (I++O)) E := fun e he =>
    ⟨sub_sites sub (core e he).1,sub_sites sub (core e he).2⟩
  have n := part.symm.nodup nd
  intro c x
  have r := linear_out v simple a n c x
  rw [balance.count_eq,←linear_in v simple a n] at r
  simpa only [degreeIn,degreeOut,total,List.map_append,List.sum_append] using r

end BHPT.PathCase.Engine

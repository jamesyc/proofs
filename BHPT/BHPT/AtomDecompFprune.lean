module
public import BHPT.AtomDecompSupply

@[expose] public section

/-! The true parity crop is made before choosing an anchor forest.
Leaves sharing a parent are allowed. Reindexing is an isomorphism
onto precisely the induced tree on the uncovered original names. -/

namespace BHPT.AtomPrep.Parity
open Decomp

variable {T : Tree} {x y : Fin T.order}

def tips (T : Tree) := (List.finRange T.order).filter (fun x => T.graph.degree x == 1)

theorem neighbor (large : 2≤T.size) (x : Fin T.order) : ∃ y,T.graph.Adj x y := by
  have a : 3≤T.order := by have := T.order_eq_size_add_one;omega
  obtain ⟨y,ne⟩ : ∃ y : Fin T.order,x≠y := by
    by_cases u : x.val=0
    · exact ⟨⟨1,by omega⟩,fun e=>by have := congrArg Fin.val e; simp at this;omega⟩
    · exact ⟨⟨0,by omega⟩,fun e=>u (congrArg Fin.val e)⟩
  obtain ⟨p⟩ := T.connected x y
  have w:=p.isWalk
  have e:=p.endpoint
  cases l : p.tail with
  | nil => rw [l] at e;exact False.elim (ne (Option.some.inj e))
  | cons z L => rw [l] at w; exact ⟨z,w.1⟩

theorem enough_tips (large : 2≤T.size) : 2≤(tips T).length := by
  let L := List.finRange T.order
  let b := fun x => T.graph.degree x == 1
  have h := DegreeLedger.sum_map_le L (fun _ => 2)
    (fun x => T.graph.degree x+(if b x then 1 else 0)) (by
      intro x _
      obtain ⟨y,yx⟩:=neighbor large x
      have := T.graph.degree_pos_of_adj yx
      by_cases e : T.graph.degree x=1 <;> simp [b,e] <;> omega)
  rw [DegreeLedger.sum_map_const,Graph.sum_map_add,
    T.graph.degree_sum L (List.nodup_finRange _) (fun _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)] at h
  change 2*L.length≤2*T.size+DegreeLedger.count L b at h
  rw [DegreeLedger.count_eq_length_filter] at h
  have a : L.length = T.size+1 := List.length_finRange.trans T.order_eq_size_add_one
  change 2≤(L.filter b).length
  omega

theorem alive (large : 2≤T.size) (ex : T.graph.degree x=1) (e : T.graph.Adj x y) :
    T.graph.degree y≠1 := by
  intro ey
  have s : List.finRange T.order ⊆ [x,y] := by
    intro z _
    obtain ⟨p⟩ := T.connected x z
    have w := p.isWalk
    have t := p.endpoint
    have n := p.distinct
    cases u : p.tail with
    | nil =>
      rw [u] at t
      exact List.mem_cons.mpr (.inl (Option.some.inj t).symm)
    | cons q L =>
      rw [u] at w t n
      have eq := lonely ex e w.1
      subst q
      cases L with
      | nil =>
        exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (Option.some.inj t).symm))
      | cons a L =>
        have eq := lonely ey (T.graph.adj_symm e) w.2.1
        exact False.elim ((List.nodup_cons.mp n).1 (eq.symm ▸ (by simp : a∈y::a::L)))
  have small : T.order≤2 := by simpa using (List.nodup_finRange _).length_le_of_subset s
  have := T.order_eq_size_add_one
  omega

structure Tips (T : Tree) where
  gone : List (Fin T.order)
  distinct : gone.Nodup
  cap : gone.length≤2
  parent : Fin T.order→Fin T.order
  edge : ∀ x∈gone,T.graph.Adj x (parent x)
  only : ∀ x∈gone,∀ y,T.graph.Adj x y → y=parent x
  live : ∀ x∈gone,parent x∉gone

namespace Tips

noncomputable def choose (large : 2≤T.size) (q : Nat) (small : q≤2) : Tips T where
  gone := (tips T).take q
  distinct := ((List.nodup_finRange _).filter _).take
  cap := Nat.le_trans (List.length_take_le ..) small
  parent x := Classical.choose (neighbor large x)
  edge x _ := Classical.choose_spec (neighbor large x)
  only x h _ e := lonely (eq_of_beq (List.mem_filter.mp
    (show x ∈ tips T from List.mem_of_mem_take h)).2) e (Classical.choose_spec (neighbor large x))
  live x h m := alive large (eq_of_beq (List.mem_filter.mp
    (show x ∈ tips T from List.mem_of_mem_take h)).2) (Classical.choose_spec (neighbor large x))
      (eq_of_beq (List.mem_filter.mp (show _ ∈ tips T from List.mem_of_mem_take m)).2)

theorem length_choose (large : 2≤T.size) (q : Nat) (small : q≤2) :
    (choose large q small).gone.length=q := by
  change ((tips T).take q).length=q
  rw [List.length_take,Nat.min_eq_left (Nat.le_trans small (enough_tips large))]

variable (C : Tips T)

def keep := (List.finRange T.order).filter (fun x => decide (x∉C.gone))

theorem kept : x∈C.keep ↔ x∉C.gone := by simp [keep]

theorem keep_length : C.keep.length+C.gone.length=T.order := by
  have d : C.keep.Nodup := (List.nodup_finRange _).filter _
  have p := List.perm_ext_iff_of_nodup
    (List.nodup_append.mpr ⟨d,C.distinct,fun x h y hy e => (C.kept.mp h) (e.symm ▸ hy)⟩)
    (List.nodup_finRange _)
  have a : (C.keep++C.gone).Perm (List.finRange T.order) := p.mpr (by
    intro x
    rw [List.mem_append,C.kept]
    exact ⟨fun _ => List.mem_finRange _,fun _ => (Classical.em _).symm⟩)
  simpa only [List.length_append,List.length_finRange] using a.length_eq

theorem positive : 0<C.keep.length := by
  let x := (⟨0,T.nonempty⟩ : Fin T.order)
  by_cases h : x∈C.gone
  · exact List.length_pos_of_mem (C.kept.mpr (C.live x h))
  · exact List.length_pos_of_mem (C.kept.mpr h)

theorem walk_stays {x : Fin T.order} {L : List (Fin T.order)}
    (start : x∈C.keep) (finish : Graph.endFrom x L ∈ C.keep)
    (walk : T.graph.walk x L) (nodup : (x::L).Nodup) :
    (T.graph.induce C.keep).walk x L := by
  induction L generalizing x with
  | nil => trivial
  | cons y L ih =>
    have hy : y∈C.keep := by
      cases L with
      | nil => exact finish
      | cons z L =>
        apply C.kept.mpr
        intro leaf
        have ex := C.only y leaf x (T.graph.adj_symm walk.1)
        have ez := C.only y leaf z walk.2.1
        have ne : x≠z := fun h => (List.nodup_cons.mp nodup).1
          (h.symm ▸ (by simp : z∈y::z::L))
        exact ne (ex.trans ez.symm)
    exact ⟨(T.graph.adj_induce _).mpr ⟨walk.1,start,hy⟩,
      ih hy finish walk.2 (List.nodup_cons.mp nodup).2⟩

def atom : OriginalAtom T T.order where
  free := C.keep
  fixed := []
  freeDistinct := (List.nodup_finRange _).filter _
  fixedDistinct := .nil
  fresh _ _ := List.not_mem_nil
  positive := C.positive
  small := by have := C.keep_length;omega
  boundary := by simp
  connected x a y b := by
    obtain ⟨p⟩ := T.connected x y
    have ey := Option.some.inj ((Graph.getLast?_eq_endFrom x p.tail).symm.trans p.endpoint)
    exact ⟨⟨p.tail,C.walk_stays a (ey.symm ▸ b) p.isWalk p.distinct,p.endpoint,p.distinct⟩⟩
  contact _ h := (List.not_mem_nil h).elim
  single _ h := (List.not_mem_nil h).elim

end Tips

structure Row (T : Tree) extends Tips T where
  body : Tree
  get : Fin body.order→Fin T.order
  number : Fin T.order→Fin body.order
  fresh : ∀ t,get t∉gone
  get_number : ∀ x,x∉gone→get (number x)=x
  number_get : ∀ t,number (get t)=t
  adj : ∀ u v,body.graph.Adj u v ↔ T.graph.Adj (get u) (get v)
  size : body.order+gone.length=T.order

def Row.fixed (T : Tree) : Row T where
  gone := []
  distinct := .nil
  cap := Nat.zero_le _
  parent := id
  edge _ h := (List.not_mem_nil h).elim
  only _ h := (List.not_mem_nil h).elim
  live _ h := (List.not_mem_nil h).elim
  body := T
  get := id
  number := id
  fresh _ := List.not_mem_nil
  get_number _ _ := rfl
  number_get _ := rfl
  adj _ _ := Iff.rfl
  size := rfl

noncomputable def Tips.row (C : Tips T) : Row T where
  toTips := C
  body := C.atom.tree
  get := C.atom.free.get
  number := C.atom.number
  fresh t := C.kept.mp (C.keep.get_mem t)
  get_number _ h := C.atom.get_number (C.kept.mpr h)
  number_get := C.atom.number_get
  adj _ _ := C.atom.local_adj
  size := C.keep_length

theorem Row.edges (R : Row T) : R.body.size+R.gone.length=T.size := by
  have := R.size
  have := T.order_eq_size_add_one
  have := R.body.order_eq_size_add_one
  omega

end BHPT.AtomPrep.Parity

module
public import BHPT.SmallCoreOrientation
public import BHPT.SmallCoreFractionalFactor

@[expose] public section

/-! Integral complementary pair adjustments via actual, numbered
per-edge tickets. Hall assigns exactly the specified endpoint quotas. -/
namespace BHPT.SmallCore.ComplementaryFlow

variable {v : Nat}

def tickets (E : List (Edge v)) (q : Nat) : List (Edge v × Fin q) :=
  E.flatMap (fun e => (List.finRange q).map (fun t => (e,t)))

theorem tickets_mem {E : List (Edge v)} {q : Nat} {a : Edge v × Fin q} :
    a∈tickets E q↔a.1∈E := by
  constructor
  · intro h
    obtain ⟨e,em,k⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
    exact em
  · intro h
    exact List.mem_flatMap.mpr ⟨a.1,h,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.eta _⟩⟩

theorem tickets_nodup {E : List (Edge v)} (nd : E.Nodup) (q : Nat) : (tickets E q).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => List.Pairwise.map _ (fun _ _ ne eq => ne (congrArg Prod.snd eq))
    (List.nodup_finRange _),?_⟩
  apply nd.imp
  intro e f ne a ah b bh eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ah
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp bh
  exact ne (congrArg Prod.fst eq)

theorem tickets_length (E : List (Edge v)) (q : Nat) : (tickets E q).length=q*E.length := by
  unfold tickets
  rw [List.length_flatMap]
  have eq : (fun e : Edge v => (List.map (fun t => (e,t)) (List.finRange q)).length)=(fun _ => q) :=
    funext (fun _ => by simp)
  rw [eq]
  exact mass_const E q

structure Assignment (H : Graph v) (q : Nat) (cap : Fin v→Nat) where
  give : {a // a∈tickets H.edges q}→Fin v×Nat
  incident : ∀ a,endpoint a.val.1 (give a).1
  exactSlot : ∀ a,(give a).2<cap (give a).1
  once : ∀ {a b},give a=give b→a=b
  onto : ∀ a : Fin v×Nat,a.2<cap a.1→∃ t,give t=a

/-- Hall only needs the number of tickets supported entirely on each
set of blocks. Each arbitrary ticket subset has such an endpoint set. -/
theorem solve (H : Graph v) (q : Nat) (cap : Fin v→Nat)
    (balance : mass (List.finRange v) cap=q*H.edges.length)
    (cut : ∀ X : List (Fin v),X.Nodup→q*(H.induce X).edges.length≤mass X cap) :
    Nonempty (Assignment H q cap) := by
  let A := tickets H.edges q
  let R := slotsFor (List.finRange v) cap
  let rel := fun a : Edge v×Fin q => fun s : Fin v×Nat => endpoint a.1 s.1
  letI : DecidableRel rel := fun _ _ => inferInstanceAs (Decidable (_∨_))
  have h : Hall.CutCondition rel A R := by
    intro S sn asub
    let X := (List.finRange v).filter (fun x => S.any (fun a => Graph.incident x a.1))
    have xND := (List.nodup_finRange _).filter (fun x => S.any (fun a => Graph.incident x a.1))
    have hit {x : Fin v} : x∈X ↔ ∃ a∈S,endpoint a.1 x := by
      simp [X,Graph.incident,endpoint,List.any_eq_true]
    have coveredS : S⊆tickets (H.induce X).edges q := by
      intro a am
      apply tickets_mem.mpr
      apply (H.mem_induce _ _).mpr
      exact ⟨tickets_mem.mp (asub am),hit.mpr ⟨a,am,.inl rfl⟩,hit.mpr ⟨a,am,.inr rfl⟩⟩
    have sub : slotsFor X cap⊆Hall.neighbors rel S R := by
      intro s sm
      obtain ⟨x,inside⟩ := (mem_slotsFor X cap s).mp sm
      obtain ⟨a,am,ep⟩ := hit.mp x
      exact (Hall.mem_neighbors rel).mpr
        ⟨(mem_slotsFor _ _ _).mpr ⟨List.mem_finRange _,inside⟩,a,am,ep⟩
    have left := sn.length_le_of_subset coveredS
    rw [tickets_length] at left
    have right := (slots_nodup X cap xND).length_le_of_subset sub
    rw [slots_length] at right
    exact Nat.le_trans left (Nat.le_trans (cut X xND) right)
  have ndA := tickets_nodup H.nodup q
  have ndR := slots_nodup (List.finRange v) cap (List.nodup_finRange _)
  obtain ⟨M⟩ := Hall.solve rel ndA ndR h
  refine ⟨⟨M.pick,fun a => (M.legal a).2,fun a => ((mem_slotsFor _ _ _).mp (M.legal a).1).2,
    M.injective,?_⟩⟩
  intro a fits
  have am : a∈R := (mem_slotsFor _ _ _).mpr ⟨List.mem_finRange _,fits⟩
  let made := A.attach.map M.pick
  have atND : A.attach.Nodup := by
    have h : (A.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact List.Pairwise.of_map Subtype.val (fun _ _ ne same => ne (congrArg Subtype.val same)) h
  have mND : made.Nodup := List.pairwise_map.mpr
    (atND.imp (fun ne same => ne (M.injective same)))
  have count : made.length=R.length := by
    rw [List.length_map,List.length_attach,tickets_length,slots_length,balance]
  have yes : a∈made := by
    apply Classical.byContradiction
    intro no
    have sub : made⊆R.erase a := by
      intro s sm
      obtain ⟨t,tm,rfl⟩ := List.mem_map.mp sm
      have ne : M.pick t≠a := fun eq => no (eq ▸ sm)
      exact (List.mem_erase_of_ne ne).mpr (M.legal t).1
    have le := mND.length_le_of_subset sub
    rw [count,List.length_erase_of_mem am] at le
    have plus := List.length_pos_of_mem am
    omega
  obtain ⟨t,_,name⟩ := List.mem_map.mp yes
  exact ⟨t,name⟩

namespace Assignment
variable {H : Graph v} {q : Nat} {cap : Fin v→Nat} (Q : Assignment H q cap)

def head (a : Edge v×Fin q) : Fin v := if h : a∈tickets H.edges q then (Q.give ⟨a,h⟩).1 else a.1.low

theorem head_incident (a : Edge v×Fin q) : endpoint a.1 (Q.head a) := by
  unfold head
  split
  · exact Q.incident _
  · exact .inl rfl

theorem heads_quota (x : Fin v) : (bucket (tickets H.edges q) Q.head x).length=cap x := by
  let U := (tickets H.edges q).attach
  let A := bucket U (fun a => (Q.give a).1) x
  let B := A.map (fun a => (Q.give a).2)
  have uND : U.Nodup := by
    have h : (U.map Subtype.val).Nodup := by change ((tickets H.edges q).attach.map Subtype.val).Nodup; rw [List.attach_map_subtype_val]; exact tickets_nodup H.nodup q
    exact List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) h
  have eq (a : {a // a∈tickets H.edges q}) : Q.head a.val=(Q.give a).1 :=
    dite_eq_left a.property
  have split : (A.map Subtype.val).Perm (bucket (tickets H.edges q) Q.head x) := by
    apply (List.perm_ext_iff_of_nodup
      (List.pairwise_map.mpr ((uND.filter _).imp (fun ne same => ne (Subtype.ext same))))
      ((tickets_nodup H.nodup q).filter _)).mpr
    intro a
    constructor
    · intro am
      obtain ⟨t,tm,rfl⟩ := List.mem_map.mp am
      exact List.mem_filter.mpr ⟨t.property,decide_eq_true (eq t ▸ of_decide_eq_true (List.mem_filter.mp tm).2)⟩
    · intro am
      have sep := List.mem_filter.mp am
      let t : {a // a∈tickets H.edges q} := ⟨a,sep.1⟩
      refine List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_attach ..,?_⟩,rfl⟩
      exact decide_eq_true ((eq t).symm.trans (of_decide_eq_true sep.2))
  have bb (a : {a // a∈tickets H.edges q}) (am : a∈A) : (Q.give a).1=x :=
    of_decide_eq_true (List.mem_filter.mp am).2
  have names : B.Nodup := List.pairwise_map.mpr ((uND.filter _).imp_of_mem
    (fun aa ab na e => na (Q.once (Prod.ext ((bb _ aa).trans (bb _ ab).symm) e))))
  have enc : B.Perm (List.range (cap x)) :=
    (List.perm_ext_iff_of_nodup names (List.nodup_range)).mpr (by
      intro i
      rw [List.mem_range]
      constructor
      · intro im
        obtain ⟨t,tm,rfl⟩ := List.mem_map.mp im
        exact bb _ tm ▸ Q.exactSlot t
      · intro iCap
        obtain ⟨t,ok⟩ := Q.onto (x,i) iCap
        exact List.mem_map.mpr ⟨t,List.mem_filter.mpr
          ⟨List.mem_attach ..,decide_eq_true (congrArg Prod.fst ok)⟩,congrArg Prod.snd ok⟩)
  have q := split.length_eq
  have h := enc.length_eq
  rw [List.length_map] at q
  rw [List.length_map,List.length_range] at h
  exact q.symm.trans h

end Assignment
end BHPT.SmallCore.ComplementaryFlow

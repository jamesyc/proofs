module
public import BHPT.PathCMatchedRoster

@[expose] public section

/-! Keep the actual matched edge order when recovering selected original
crops. Multiple requests in the same guest have distinct crop IDs,
even though their guest-name projections coincide. -/
namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

private theorem reorder_projection {α β : Type} [DecidableEq α] (f : α→β)
    (W : List β) (P : List α) (p : (P.map f).Perm W) :
    ∃ T : List α,T.Perm P ∧ T.map f=W := by
  induction W generalizing P with
  | nil =>
    refine ⟨[],?_,rfl⟩
    have a := p.length_eq
    simp only [List.length_map,List.length_nil] at a
    rw [List.length_eq_zero_iff.mp a]
  | cons a W ih =>
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp (p.symm.subset (List.mem_cons_self ..))
    have step := List.perm_cons_erase hx
    have pp : ((P.erase x).map f).Perm W := by
      have link := (step.map f).symm.trans p
      change (f x::(P.erase x).map f).Perm (a::W) at link
      rw [eq] at link
      exact link.cons_inv
    obtain ⟨T,hT,key⟩ := ih _ pp
    exact ⟨x::T,(hT.cons _).trans step.symm,by rw [List.map_cons,eq,key]⟩

variable {v g q k : Nat}

/-- Choose all crops from the actual per-row catalogue and expose the
choice at the same indexed request as the existing paired edge. -/
theorem reserve_indexed_crops (f : Fin k→Fin g) (ends : Fin g→Fin q→Fin v×Fin v)
    (initial : List (Fin v)) (cap hot rowCap : Nat)
    (rows : ∀ i,column (List.ofFn f) i≤rowCap)
    (wide : rowCap+2*hot<q)
    (volume : initial.length+2*k<(hot+1)*cap)
    (stored : ∀ x,column initial x≤cap)
    (left : ∀ i {a b},(ends i a).1=(ends i b).1→a=b)
    (right : ∀ i {a b},(ends i a).2=(ends i b).2→a=b)
    (sep : ∀ i a,(ends i a).1≠(ends i a).2) :
    ∃ z : Fin k→Fin q,
      (∀ {i j},(f i,z i)=(f j,z j)→i=j) ∧
      ∀ x,column (initial++charges ends (List.ofFn (fun i => (f i,z i)))) x≤cap := by
  obtain ⟨P,nd,rows,actual⟩ := reserve_crops ends (List.ofFn f) initial cap hot rowCap rows wide
    (by simpa using volume) stored left right sep
  obtain ⟨T,Tp,order⟩ := reorder_projection Prod.fst _ P rows
  have size : T.length=k := by
    have e := congrArg List.length order
    simpa only [List.length_map,List.length_ofFn] using e
  let t (i : Fin k) := T.get (Fin.cast size.symm i)
  have row (i : Fin k) : (t i).1=f i := by
    have q := congrArg (fun W : List (Fin g) => W[i.val]?) order
    simpa [t,List.getElem?_eq_getElem (show i.val<T.length by simpa only [size] using i.isLt)]
      using q
  let z (i : Fin k) := (t i).2
  have eq (i : Fin k) : (f i,z i)=t i := Prod.ext (row i).symm rfl
  have tN : T.Nodup := Tp.nodup_iff.mpr nd
  have paid : List.ofFn (fun i => (f i,z i))=T := by
    apply List.ext_getElem
    · simp [size]
    · intro i hi hj
      simp [eq]
      rfl
  refine ⟨z,?_ ,?_⟩
  · intro i j h
    rw [eq,eq] at h
    exact Fin.ext (tN.eq_of_getElem_eq (by simpa only [size] using i.isLt)
      (by simpa only [size] using j.isLt) h)
  · intro x
    unfold column
    have h : (initial++charges ends T).Perm (initial++charges ends P) :=
      (List.Perm.flatMap_right (fun a : Fin g×Fin q => [(ends a.1 a.2).1,(ends a.1 a.2).2]) Tp).append_left initial
    rw [paid,h.countP_eq]
    exact actual x

end BHPT.PathCase.CPrecharge

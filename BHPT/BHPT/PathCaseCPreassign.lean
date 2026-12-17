module
public import BHPT.PathCaseCSelection

@[expose] public section

/-! Before C routing, reserve edges can be assigned to genuine guest
rows without drawing intermediate sites. Same-index edges form a
physical matching, so their selected endpoint pairs never collide.
Capacities, and then actual unused crop IDs, are chosen deterministically. -/

namespace BHPT.PathCase.CPrecharge
open BHPT.SmallCore

variable {v g q t : Nat}

theorem reserve_guests (eligible : Fin t→List (Fin g)) (cap b : Nat)
    (nd : ∀ i,(eligible i).Nodup) (wide : ∀ i,b+1≤(eligible i).length)
    (money : t<(b+1)*cap) :
    ∃ f : Fin t→Fin g,(∀ i,f i∈eligible i) ∧
      ∀ x,column (List.ofFn f) x≤cap := by
  let job (i : Fin t) : TrimJob g :=
    ⟨eligible i,nd i,(eligible i).length-1,Nat.sub_le ..⟩
  let W := List.ofFn job
  have one (i : Fin t) : (job i).spend=1 := by
    have h := wide i
    change (eligible i).length-((eligible i).length-1)=1
    omega
  have m : (W.map TrimJob.spend).sum=t := by
    have e : W.map TrimJob.spend = ((List.finRange t).map fun _ => 1) := by
      simp only [W,List.map_ofFn,List.finRange]
      exact congrArg List.ofFn (funext one)
    rw [e,DegreeLedger.sum_map_const,List.length_finRange,Nat.one_mul]
  have slack : ∀ J∈W,J.spend+b≤J.stock.length := by
    intro J h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rw [one i]
    change 1+b≤(eligible i).length
    simpa only [Nat.add_comm] using wide i
  obtain ⟨P,⟨B⟩,capP⟩ := TrimBatch.choose W [] cap b
    (by simpa only [m,List.length_nil,Nat.zero_add] using money)
    (by intro; simp [column]) slack
  have w : W.length=t := List.length_ofFn
  let ii (i : Fin t) := Fin.cast w.symm i
  let out (i : Fin t) : List (Fin g) := (B.row (ii i)).deleted
  have bill (i : Fin t) : W.get (ii i)=job i := by simp [W,ii]
  have len (i : Fin t) : (out i).length=1 := by
    dsimp only [out]
    rw [(B.row (ii i)).exact,bill,one]
  let F (i : Fin t) := (out i).get ⟨0,by rw [len]; decide⟩
  have leaf (i : Fin t) : out i=[F i] := by
    apply List.ext_getElem (by simp [len])
    intro a ha hb
    have p : a=0 := by rw [len] at ha; omega
    subst a
    rfl
  have legal (i : Fin t) : F i∈eligible i := by
    have c := (B.row (ii i)).realizable (show F i∈out i from List.get_mem ..)
    rw [bill] at c
    exact c
  have seq : (List.ofFn out)=(List.ofFn fun i => (B.row i).deleted) := by
    apply List.ext_getElem (by simp [w])
    intro i a b
    simp [out,ii]
  have whole : (List.ofFn F).Perm P := by
    have z : (List.ofFn out).flatten=List.ofFn F := by
      have e : List.ofFn out=((List.ofFn F).map fun x => [x]) := by
        rw [List.map_ofFn]
        exact congrArg List.ofFn (funext leaf)
      rw [e]
      induction List.ofFn F with
      | nil => rfl
      | cons a L ih => simp [ih]
    rw [←z,seq]
    exact B.exact_column_ledger
  refine ⟨F,legal,?_⟩
  intro x
  unfold column
  rw [whole.countP_eq]
  simpa [column] using capP x

/-- Fixed labels of a reserved matching need no budget beyond the
literal endpoint count (at most one at each physical host). -/
theorem matching_precharge (E : List (Fin v×Fin v))
    (literal : (E.flatMap fun x => [x.1,x.2]).Nodup) (x : Fin v) :
    column (E.flatMap fun x => [x.1,x.2]) x≤1 :=
  DHall.column_one literal x

variable (ext : Fin g→Fin q→Fin v×Fin v)

def charges (L : List (Fin g×Fin q)) : List (Fin v) :=
  L.flatMap fun a => [(ext a.1 a.2).1,(ext a.1 a.2).2]

theorem charges_length (L : List (Fin g×Fin q)) : (charges ext L).length=2*L.length := by
  simp [charges,List.length_flatMap,DegreeLedger.sum_map_const]

/-- Chronologically select immutable source crop IDs. The blocked
list may include the true matching precharge or the non-special
prescribed labels from the odd step. -/
theorem reserve_crops (W : List (Fin g)) (initial : List (Fin v)) (cap s b : Nat)
    (row : ∀ a,column W a≤b) (rowsWide : b+2*s<q)
    (mass : initial.length+2*W.length<(s+1)*cap)
    (already : ∀ x,column initial x≤cap)
    (startInj : ∀ i {a b},(ext i a).1=(ext i b).1→a=b)
    (stopInj : ∀ i {a b},(ext i a).2=(ext i b).2→a=b)
    (away : ∀ i j,(ext i j).1≠(ext i j).2) :
    ∃ Used : List (Fin g×Fin q), Used.Nodup ∧ (Used.map Prod.fst).Perm W ∧
      ∀ x,column (initial++charges ext Used) x≤cap := by
  have go (todo : List (Fin g)) : ∀ (Used : List (Fin g×Fin q)),
      (Used.map Prod.fst++todo).Perm W → Used.Nodup →
      (∀ x,column (initial++charges ext Used) x≤cap) →
      ∃ L : List (Fin g×Fin q),L.Nodup ∧ (L.map Prod.fst).Perm W ∧
        ∀ x,column (initial++charges ext L) x≤cap := by
    induction todo with
    | nil => exact fun U h nd cap => ⟨U,nd,by simpa using h,cap⟩
    | cons i todo ih =>
      intro U h nd old
      let B := fullColumns (initial++charges ext U) cap
      let Prev := (U.filter fun a => a.1==i).map Prod.snd
      have lenU : U.length≤W.length := by
        have e := h.length_eq
        simp only [List.length_append,List.length_map,List.length_cons] at e
        omega
      have lenB : B.length≤s := fullColumns_bound _ cap s (by
        rw [List.length_append,charges_length]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ lenU) _) mass)
      have oldRow : Prev.length≤b := by
        have e := h.countP_eq (· == i)
        rw [List.countP_append] at e
        have h1 := row i
        change W.countP (· == i)≤b at h1
        change ((U.filter fun a => a.1==i).map Prod.snd).length≤b
        rw [List.length_map,←List.countP_eq_length_filter]
        rw [List.countP_map] at e
        exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)) h1
      have room : Prev.length+2*B.length<(List.finRange q).length := by
        rw [List.length_finRange]
        omega
      obtain ⟨a,_,fresh,l,r⟩ := choose_request (List.finRange q) (List.nodup_finRange _)
        Prev (fun j => (ext i j).1) (fun j => (ext i j).2) B (startInj i) (stopInj i) room
      let L := (i,a)::U
      have ndL : L.Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨fun k => fresh ?_,nd⟩
        exact List.mem_map.mpr ⟨(i,a),List.mem_filter.mpr ⟨k,by simp⟩,rfl⟩
      have perm : (L.map Prod.fst++todo).Perm W := by
        change (i::(U.map Prod.fst++todo)).Perm W
        exact List.perm_middle.symm.trans h
      have oldHead (z : Fin v) (nz : z∉B) : column (initial++charges ext U) z<cap := by
        apply Classical.byContradiction
        intro h
        exact nz (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by omega)⟩)
      have uc (x : Fin v) : column (initial++charges ext L) x≤cap := by
        let P := initial++charges ext U
        have c : column (initial++charges ext L) x=
            column P x+column [(ext i a).1,(ext i a).2] x := by
          change column (initial++([(ext i a).1,(ext i a).2]++charges ext U)) x=
            column (initial++charges ext U) x+column [(ext i a).1,(ext i a).2] x
          unfold column
          simp only [List.countP_append]
          omega
        rw [c]
        by_cases h : x∈[(ext i a).1,(ext i a).2]
        · have z : x∉B := by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at h
            exact h.elim (fun h => h.symm ▸ l) (fun h => h.symm ▸ r)
          have b := oldHead x z
          change column P x<cap at b
          have e := DHall.column_one (by simp [away i a] : [(ext i a).1,(ext i a).2].Nodup) x
          omega
        · have e : column [(ext i a).1,(ext i a).2] x=0 := List.countP_eq_zero.mpr (fun w hw eq =>
            h ((beq_iff_eq.mp eq) ▸ hw))
          rw [e,Nat.add_zero]
          exact old x
      exact ih L perm ndL uc
  exact go W [] (by simp) (by simp) (by simpa [charges] using already)

end BHPT.PathCase.CPrecharge

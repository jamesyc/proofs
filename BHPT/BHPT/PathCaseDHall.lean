module
public import BHPT.PathCaseDPairTrim
public import BHPT.PathCaseHall

@[expose] public section

/-! Attach the selected paired indices to the genuine old crops by
a dense finite Hall matching in each row. The previous occurrence
count of each directed boundary pair is capped; the new full mask
and all D− counts are independent of this within-row bijection. -/

namespace BHPT.PathCase.DHall
open BHPT.SmallCore

abbrev Link (v : Nat) := Fin v×Fin v
variable {v q : Nat}

def hits (L : List (Link v)) (x y : Fin v) : Nat :=
  L.countP fun z => (z.1==x) && (z.2==y)

def out (L : List (Link v)) (x : Fin v) : List (Fin v) :=
  (L.filter fun z => z.1==x).map Prod.snd

def incoming (L : List (Link v)) (y : Fin v) : List (Fin v) :=
  (L.filter fun z => z.2==y).map Prod.fst

theorem out_hits (L : List (Link v)) (x y : Fin v) : column (out L x) y=hits L x y := by
  simp [column,out,hits,List.countP_filter,Function.comp_def,Bool.and_comm]

theorem incoming_hits (L : List (Link v)) (x y : Fin v) :
    column (incoming L y) x=hits L x y := by
  simp [column,incoming,hits,List.countP_filter,Function.comp_def]

theorem out_count (L : List (Link v)) (x : Fin v) :
    (out L x).length=column (L.map Prod.fst) x := by
  simp [out,column,List.countP_eq_length_filter,List.filter_map,Function.comp_def]

theorem in_count (L : List (Link v)) (x : Fin v) :
    (incoming L x).length=column (L.map Prod.snd) x := by
  simp [incoming,column,List.countP_eq_length_filter,List.filter_map,Function.comp_def]

structure Row (v q : Nat) where
  old : Fin q×Bool→Fin v
  fresh : Fin q×Bool→Fin v
  oldUnique : ∀ {a b},old a=old b→a=b
  freshUnique : ∀ {a b},fresh a=fresh b→a=b

def legal (J : Row v q) (L : List (Link v)) (cap : Nat) (a b : Fin q) : Prop :=
  hits L (J.old (a,false)) (J.fresh (b,false))<cap ∧
  hits L (J.old (a,true)) (J.fresh (b,true))<cap

instance (J : Row v q) (L : List (Link v)) (cap : Nat) : DecidableRel (legal J L cap) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

structure Assignment (q : Nat) where
  pick : Fin q→Fin q
  unique : ∀ {i k},pick i=pick k→i=k

def keys (q : Nat) : List (Fin q×Bool) :=
  (List.finRange q).flatMap fun a => [(a,false),(a,true)]

theorem keys_nodup : (keys q).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => by simp,(List.nodup_finRange _).imp ?_⟩
  intro a b ne x hx y hy e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> exact ne (congrArg Prod.fst e)

def links (J : Row v q) (A : Assignment q) : List (Link v) :=
  (keys q).map fun id => (J.old id,J.fresh (A.pick id.1,id.2))

theorem left_owned (J : Row v q) (A : Assignment q) :
    ((links J A).map Prod.fst).Nodup := by
  rw [links,List.map_map]
  exact List.pairwise_map.mpr (keys_nodup.imp fun ne h => ne (J.oldUnique h))

theorem right_owned (J : Row v q) (A : Assignment q) :
    ((links J A).map Prod.snd).Nodup := by
  rw [links,List.map_map]
  refine List.pairwise_map.mpr (keys_nodup.imp ?_)
  intro a b ne eq
  have e := J.freshUnique eq
  have z : A.pick a.1=A.pick b.1 ∧ a.2=b.2 := Prod.mk.inj e
  exact ne (Prod.ext (A.unique z.1) z.2)

theorem column_one {w : Nat} {L : List (Fin w)} (nd : L.Nodup) (x : Fin w) :
    column L x≤1 := by
  rw [column,List.countP_eq_length_filter]
  have d : (L.filter (· == x)).Nodup := nd.filter _
  exact Nat.le_trans (d.length_le_of_subset (l₂ := [x]) (fun _ h =>
    List.mem_singleton.mpr (beq_iff_eq.mp (List.mem_filter.mp h).2))) (by simp)

private theorem count_or_le {α : Type} (L : List α) (f g : α→Bool) :
    (L.filter fun x => f x || g x).length≤(L.filter f).length+(L.filter g).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases la : f a <;> cases lb : g a <;> simp [la,lb] <;> omega

private theorem length_neig (r : Fin q→Fin q→Prop) [DecidableRel r] (a : Fin q) :
    (Hall.neighbors r [a] (List.finRange q)).length+
      ((List.finRange q).filter fun z => decide (¬r a z)).length=q := by
  have eq : Hall.neighbors r [a] (List.finRange q) =
      (List.finRange q).filter (fun z => decide (r a z)) := by
    simp [Hall.neighbors]
  rw [eq]
  have x := (List.filter_append_perm (fun z => decide (r a z)) (List.finRange q)).length_eq
  simpa only [List.length_append,List.length_finRange,decide_not] using x

theorem select (J : Row v q) (L : List (Link v)) (cap b h : Nat)
    (lh : ∀ x,column (L.map Prod.fst) x≤h)
    (rh : ∀ x,column (L.map Prod.snd) x≤h)
    (stock : h<(b+1)*cap) (wide : 4*b≤q) :
    ∃ A : Assignment q,∀ a,legal J L cap a (A.pick a) := by
  have o (a : Fin q) (s : Bool) :
      ((List.finRange q).filter fun j => decide
        (cap≤hits L (J.old (a,s)) (J.fresh (j,s)))).length≤b := by
    let x := J.old (a,s)
    let R := (List.finRange q).filter fun j => decide (cap≤hits L x (J.fresh (j,s)))
    let C := R.map fun j => J.fresh (j,s)
    have rd : R.Nodup := (List.nodup_finRange _).filter _
    have nd : C.Nodup := List.pairwise_map.mpr (rd.imp fun ne e =>
      ne (congrArg Prod.fst (J.freshUnique e)))
    have sub : C⊆fullColumns (out L x) cap := by
      intro t ht
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      have z := of_decide_eq_true (List.mem_filter.mp hk).2
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by rwa [out_hits])⟩
    have h1 := nd.length_le_of_subset sub
    have h2 := fullColumns_bound (out L x) cap b (Nat.lt_of_le_of_lt
      (by rw [out_count]; exact lh x) stock)
    simpa only [C,List.length_map] using Nat.le_trans h1 h2
  have c (a : Fin q) (s : Bool) :
      ((List.finRange q).filter fun j => decide
        (cap≤hits L (J.old (j,s)) (J.fresh (a,s)))).length≤b := by
    let x := J.fresh (a,s)
    let R := (List.finRange q).filter fun j => decide (cap≤hits L (J.old (j,s)) x)
    let C := R.map fun j => J.old (j,s)
    have rd : R.Nodup := (List.nodup_finRange _).filter _
    have nd : C.Nodup := List.pairwise_map.mpr (rd.imp fun ne e =>
      ne (congrArg Prod.fst (J.oldUnique e)))
    have sub : C⊆fullColumns (incoming L x) cap := by
      intro t ht
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      have z := of_decide_eq_true (List.mem_filter.mp hk).2
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by rwa [incoming_hits])⟩
    have h1 := nd.length_le_of_subset sub
    have h2 := fullColumns_bound (incoming L x) cap b (Nat.lt_of_le_of_lt
      (by rw [in_count]; exact rh x) stock)
    simpa only [C,List.length_map] using Nat.le_trans h1 h2
  have bad (a z : Fin q) : decide (¬legal J L cap a z) =
      (decide (cap≤hits L (J.old (a,false)) (J.fresh (z,false))) ||
       decide (cap≤hits L (J.old (a,true)) (J.fresh (z,true)))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    unfold legal
    omega
  have outlen (a : Fin q) : q-2*b≤(Hall.neighbors
      (legal J L cap) [a] (List.finRange q)).length := by
    have eq := length_neig (legal J L cap) a
    have w := count_or_le (List.finRange q)
      (fun z => decide (cap≤hits L (J.old (a,false)) (J.fresh (z,false))))
      (fun z => decide (cap≤hits L (J.old (a,true)) (J.fresh (z,true))))
    simp only [←bad a] at w
    exact by have k := o a false; have l := o a true; omega
  have inlen (a : Fin q) : q-2*b≤(Hall.neighbors
      (fun y x => legal J L cap x y) [a] (List.finRange q)).length := by
    have eq := length_neig (fun y x => legal J L cap x y) a
    have w := count_or_le (List.finRange q)
      (fun z => decide (cap≤hits L (J.old (z,false)) (J.fresh (a,false))))
      (fun z => decide (cap≤hits L (J.old (z,true)) (J.fresh (a,true))))
    simp only [←bad _ a] at w
    exact by have k := c a false; have l := c a true; omega
  obtain ⟨E⟩ := ParityHall.selectBalanced (r:=legal J L cap)
    (List.nodup_finRange q) (List.nodup_finRange q) (q-2*b) rfl
    (by simp only [List.length_finRange]; omega) (fun a _ => outlen a) (fun a _ => inlen a)
  let p (a : Fin q) := E.pick ⟨a,List.mem_finRange a⟩
  exact ⟨⟨p,fun h => congrArg Subtype.val (E.injective h)⟩,
    fun a => (E.legal ⟨a,List.mem_finRange a⟩).2⟩

inductive Ledger : List (Row v q) → List (Link v) → Type
  | nil : Ledger [] []
  | cons {J : Row v q} {W B} (A : Assignment q) : Ledger W B → Ledger (J::W) (links J A++B)

theorem build (W : List (Row v q)) (L : List (Link v)) (cap b h g : Nat)
    (lh : ∀ x,column (L.map Prod.fst) x≤h)
    (rh : ∀ x,column (L.map Prod.snd) x≤h)
    (old : ∀ x y,hits L x y≤cap) (budget : h+W.length≤g)
    (stock : g<(b+1)*cap) (wide : 4*b≤q) :
    ∃ B : List (Link v),Nonempty (Ledger W B) ∧ ∀ x y,hits (L++B) x y≤cap := by
  induction W generalizing L h with
  | nil => exact ⟨[],⟨.nil⟩,by simpa using old⟩
  | cons J W ih =>
    obtain ⟨A,legalA⟩ := select J L cap b h lh rh (Nat.lt_of_le_of_lt (by simp at budget; omega) stock) wide
    let R := links J A
    have nx x : column ((L++R).map Prod.fst) x≤h+1 := by
      simpa only [List.map_append,column,List.countP_append] using
        Nat.add_le_add (lh x) (column_one (left_owned J A) x)
    have ny x : column ((L++R).map Prod.snd) x≤h+1 := by
      simpa only [List.map_append,column,List.countP_append] using
        Nat.add_le_add (rh x) (column_one (right_owned J A) x)
    have cnt x y : hits R x y≤1 := by
      unfold hits
      have le := List.countP_mono_left (l:=R)
        (p:=fun z => (z.1==x) && (z.2==y)) (q:=fun z => z.1==x)
        (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)
      exact Nat.le_trans le (by
        simpa only [column,List.countP_map,Function.comp_def] using column_one (left_owned J A) x)
    have capNew x y : hits (L++R) x y≤cap := by
      have e : hits (L++R) x y=hits L x y+hits R x y := List.countP_append
      rw [e]
      by_cases e : hits R x y=0
      · simpa only [e,Nat.add_zero] using old x y
      · obtain ⟨z,zr,zh⟩ := List.countP_pos_iff.mp (show 0<hits R x y by omega)
        obtain ⟨key,_,eq⟩ := List.mem_map.mp zr
        have eq' := Bool.and_eq_true_iff.mp zh
        have x' := beq_iff_eq.mp eq'.1
        have y' := beq_iff_eq.mp eq'.2
        subst z
        have ok : hits L x y<cap := by
          obtain ⟨k,s⟩ := key
          cases s
          · simpa [←x',←y'] using (legalA k).1
          · simpa [←x',←y'] using (legalA k).2
        have le := cnt x y
        omega
    obtain ⟨B,⟨receipt⟩,hB⟩ := ih (L++R) (h+1) nx ny capNew (by simp at budget; omega)
    exact ⟨R++B,⟨.cons A receipt⟩,by simpa only [←List.append_assoc] using hB⟩


namespace Ledger

def assignment : {W : List (Row v q)} → {B : List (Link v)} →
    Ledger W B → Fin W.length → Assignment q
  | [],_,.nil,i => Fin.elim0 i
  | _::_,_,.cons A rest,i => Fin.cases A (assignment rest) i

theorem actual {W : List (Row v q)} {B : List (Link v)} (D : Ledger W B) :
    (List.ofFn fun i => links (W.get i) (D.assignment i)).flatten=B := by
  induction D with
  | nil => rfl
  | cons A D ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    exact congrArg (links _ A++·) ih

end Ledger

/-- The resulting finite table keeps the original guest index of every
assignment. The caller can use each assignment as its actual D dispatch. -/
theorem assign_all {g : Nat} (J : Fin g→Row v q) (cap b : Nat)
    (stock : g<(b+1)*cap) (wide : 4*b≤q) :
    ∃ A : Fin g→Assignment q,∀ x y,
      hits ((List.ofFn fun i => links (J i) (A i)).flatten) x y≤cap := by
  let W := List.ofFn J
  have sz : W.length=g := List.length_ofFn
  obtain ⟨B,⟨D⟩,hc⟩ := build W [] cap b 0 g
    (by intro; simp [column]) (by intro; simp [column]) (by intro; simp [hits])
    (by simp [W]) stock wide
  let A (i : Fin g) := D.assignment (Fin.cast sz.symm i)
  have eq : (List.ofFn fun i => links (J i) (A i)).flatten=B := by
    rw [←D.actual]
    apply congrArg List.flatten
    apply List.ext_getElem
    · simp [sz]
    · intro i h k
      simp [A,W]
  exact ⟨A,fun x y => by rw [eq]; simpa using hc x y⟩

end BHPT.PathCase.DHall

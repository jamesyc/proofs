module
public import BHPT.PathCaseDHall
public import BHPT.PathCaseDBook
public import BHPT.AtomBulkFinishLabels
public import BHPT.BinaryLocalReads

@[expose] public section

/-! The dense assignment really bounds the boundary of the native
D atom roster. Same guest/host has at most one original occurrence.
The unordered host-pair bound pays both directed orientations. -/

namespace BHPT.PathCase.DBook
open BHPT.AtomPrep BHPT.SmallCore BHPT.Binary BHPT.TerminalMoments

variable {n m j q : Nat} {L : SideLayout n}
  {G : Graph (hostOrder n)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C n}
  (D : DBook A L G j q)

theorem old_injective (i : Fin j) {a b : Fin q×Bool} (e : D.old i a.1 a.2=D.old i b.1 b.2) : a=b := by
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  by_cases h : a=b
  · subst b
    cases s <;> cases t
    · rfl
    · exact False.elim (D.old_separate i a e)
    · exact False.elim (D.old_separate i a e.symm)
    · rfl
  · let S := C (D.guest i)
    let sa : Fin ((S.kind (D.crop i a)).length+1) :=
      if s then Fin.last (S.kind (D.crop i a)).length else 0
    let sb : Fin ((S.kind (D.crop i b)).length+1) :=
      if t then Fin.last (S.kind (D.crop i b)).length else 0
    have ea : ¬S.cutInterior ((S.request (D.crop i a)).site sa) := by
      cases s
      · exact (S.keeps_endpoints (D.crop i a)).1
      · exact (S.keeps_endpoints (D.crop i a)).2
    have eb : ¬S.cutInterior ((S.request (D.crop i b)).site sb) := by
      cases t
      · exact (S.keeps_endpoints (D.crop i b)).1
      · exact (S.keeps_endpoints (D.crop i b)).2
    have eq : A.image (D.guest i) ((S.request (D.crop i a)).site sa) =
        A.image (D.guest i) ((S.request (D.crop i b)).site sb) := by
      cases s <;> cases t <;> exact e
    have x := A.injective _ _ _ ea eb eq
    exact False.elim (S.request_disjoint (fun hh => h (D.cropInj i hh)) sa sb x)

theorem new_injective (i : Fin j) {a b : Fin q×Bool} (e : D.new i a.1 a.2=D.new i b.1 b.2) : a=b := by
  have h := DPair.Projection.site_unique L e
  exact Prod.ext (D.idx_inj i h.2) h.1

def row (i : Fin j) : DHall.Row (hostOrder n) q where
  old a := D.old i a.1 a.2
  fresh a := DPair.Projection.site L a.2 ((D.pick i).pick a.1)
  oldUnique := D.old_injective i
  freshUnique := fun e => by
    have h := DPair.Projection.site_unique L e
    exact Prod.ext ((D.pick i).unique _ _ h.2) h.1

def redispatch (X : Fin j→DHall.Assignment q) : DBook A L G j q :=
  {D with dispatch := fun i => (X i).pick, dispatchInj := fun i => (X i).unique}

def link (k : Key j q) : Fin (hostOrder n)×Fin (hostOrder n) :=
  (D.old k.1.1 k.1.2 k.2,D.new k.1.1 k.1.2 k.2)

def links : List (DHall.Link (hostOrder n)) := (keys j q).map D.link

theorem links_redispatch (X : Fin j→DHall.Assignment q) :
    (D.redispatch X).links=(List.ofFn fun i => DHall.links (D.row i) (X i)).flatten := by
  unfold links keys DPair.addresses DHall.links DHall.keys
  rw [List.map_flatMap,List.flatMap_assoc]
  simp only [List.flatMap_map,List.map_cons,List.map_nil]
  simp [List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def,link,row,redispatch,new,idx,old] <;> rfl

theorem fixed_profile (u : Fin (keys j q).length) :
    backupFixed (S:=D.roster.templates) u =
      if ((keys j q).get u).2 then [(D.link ((keys j q).get u)).2,(D.link ((keys j q).get u)).1]
      else [(D.link ((keys j q).get u)).1,(D.link ((keys j q).get u)).2] := by
  let k := (keys j q).get u
  change ((List.finRange 2).map (fun s : Fin 2 =>
    if s.val=0 then (D.arm k).start else (D.arm k).stop))=
    if k.2 then [(D.link k).2,(D.link k).1] else [(D.link k).1,(D.link k).2]
  rw [show List.finRange 2 = [(0:Fin 2),1] by decide]
  cases h : k.2 <;> simp [arm,link,h]

private theorem fixed_end (u : Fin (keys j q).length) (x : Fin (hostOrder n))
    (h : x∈backupFixed (S:=D.roster.templates) u) :
    x=(D.link ((keys j q).get u)).1 ∨ x=(D.link ((keys j q).get u)).2 := by
  rw [D.fixed_profile] at h
  split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · exact h.symm
  · exact h

theorem key_profile (x y : Fin (hostOrder n)) (ne : x≠y) (u : Fin (keys j q).length)
    (hx : x∈backupFixed (S:=D.roster.templates) u)
    (hy : y∈backupFixed (S:=D.roster.templates) u) :
    D.link ((keys j q).get u)=(x,y) ∨ D.link ((keys j q).get u)=(y,x) := by
  rcases D.fixed_end u x hx with a|a <;> rcases D.fixed_end u y hy with b|b
  · exact False.elim (ne (a.trans b.symm))
  · exact .inl (Prod.ext a.symm b.symm)
  · exact .inr (Prod.ext b.symm a.symm)
  · exact False.elim (ne (a.trans b.symm))

theorem guest_host_unique (k k' : Fin (keys j q).length) (i : Fin m) (x : Fin (hostOrder n))
    (a : (D.roster.templates k).guest=i)
    (b : (D.roster.templates k').guest=i)
    (hx : x∈backupFixed (S:=D.roster.templates) k)
    (hy : x∈backupFixed (S:=D.roster.templates) k') : k=k' := by
  have a0 := D.fixed_end k x hx
  have a1 := D.fixed_end k' x hy
  change D.guest ((keys j q).get k).1.1=i at a
  change D.guest ((keys j q).get k').1.1=i at b
  generalize e0 : (keys j q).get k = aKey at a a0
  generalize e1 : (keys j q).get k' = bKey at b a1
  obtain ⟨⟨p,z⟩,s⟩ := aKey
  obtain ⟨⟨p',z'⟩,s'⟩ := bKey
  have eq : p=p' := D.guestInj (a.trans b.symm)
  subst p'
  have same : (z,s)=(z',s') := by
    simp only [link] at a0 a1
    rcases a0 with o|u <;> rcases a1 with o'|u'
    · exact D.old_injective p (o.symm.trans o')
    · exact False.elim (D.old_new p z z' s s' (o.symm.trans u'))
    · exact False.elim (D.old_new p z' z s' s (o'.symm.trans u))
    · exact D.new_injective p (u.symm.trans u')
  have eqKey : (((p,z),s) : Key j q)=((p,z'),s') :=
    Prod.ext (Prod.ext rfl (congrArg Prod.fst same)) (congrArg (fun p : Fin q×Bool => p.2) same)
  have e : (keys j q).get k=(keys j q).get k' := e0.trans (eqKey.trans e1.symm)
  exact Fin.ext ((List.Nodup.getElem_inj (keys_nd (j:=j) (q:=q))).mp e)

theorem boundary (cap : Nat) (cap1 : 1≤cap)
    (guess : ∀ x y,DHall.hits D.links x y≤cap) :
    BulkBoundaryCap D.roster.templates (2*cap) := by
  constructor
  · intro i x
    unfold count
    refine Nat.le_trans (singleton_count_by_unique _ (List.nodup_finRange _) _ ?_) (by omega)
    intro a b _ _ ha hb
    have h := Bool.and_eq_true_iff.mp ha
    have h' := Bool.and_eq_true_iff.mp hb
    exact D.guest_host_unique a b i x (of_decide_eq_true h.1) (of_decide_eq_true h'.1)
      (of_decide_eq_true h.2) (of_decide_eq_true h'.2)
  · intro x y ne
    let R := keys j q
    let r (a : Fin R.length) := D.link (R.get a)
    let test (e : DHall.Link (hostOrder n)) :=
      ((e.1==x) && (e.2==y)) || ((e.1==y) && (e.2==x))
    have e : (List.finRange R.length).map r=D.links := by
      have all : (List.finRange R.length).map R.get=R := by
        apply List.ext_getElem (by simp)
        intro i h h'
        simp [List.getElem_finRange]
      change (List.finRange R.length).map (D.link ∘ R.get)=R.map D.link
      rw [←List.map_map,all]
    have compare := List.countP_mono_left (l:=List.finRange R.length)
      (p:=fun a => atomDeficitMask D.roster.templates (.inr x) a &&
        atomDeficitMask D.roster.templates (.inr y) a) (q:=fun a => test (r a)) (by
      intro a _ ha
      have h := Bool.and_eq_true_iff.mp ha
      rcases D.key_profile x y ne a (of_decide_eq_true h.1) (of_decide_eq_true h.2) with u|u
      · change test (D.link ((keys j q).get a))=true
        rw [u]
        simp [test]
      · change test (D.link ((keys j q).get a))=true
        rw [u]
        simp [test])
    have e' : ((List.finRange R.length).map r).countP test =
        (List.finRange R.length).countP (fun a => test (r a)) := List.countP_map
    rw [←e',e] at compare
    have cost := countp_list_or D.links (fun e => (e.1==x) && (e.2==y))
      (fun e => (e.1==y) && (e.2==x))
    have cost0 := guess x y
    have cost1 := guess y x
    unfold DHall.hits at cost0 cost1
    unfold count
    rw [←List.countP_eq_length_filter]
    exact Nat.le_trans compare (Nat.le_trans cost (by omega))

theorem choose_dispatch (cap b : Nat) (cap1 : 1≤cap)
    (stock : j<(b+1)*cap) (wide : 4*b≤q) :
    ∃ X : Fin j→DHall.Assignment q,
      BulkBoundaryCap (D.redispatch X).roster.templates (2*cap) := by
  obtain ⟨X,capX⟩ := DHall.assign_all D.row cap b stock wide
  exact ⟨X,(D.redispatch X).boundary cap cap1 (by rwa [D.links_redispatch])⟩

end BHPT.PathCase.DBook

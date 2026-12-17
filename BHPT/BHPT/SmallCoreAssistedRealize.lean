module
public import BHPT.SmallCoreAssistedOriginal

@[expose] public section

namespace BHPT.SmallCore.Assisted

abbrev Payment (T : Tree) (w : Nat) := (Fin T.order×Fin T.order)×Fin w

variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
variable (P : PartialEmbedding T.graph H old)

def legalSpoke (r : Payment T w) : Prop :=
  r.1.1∈old ∧ r.1.2∈withheldLeaves T.graph r.1.1 ∧ r.1.2∉old ∧
    r.2∉old.map P.image ∧ A.Adj (P.image r.1.1) r.2

def paidEdge (r : {r : Payment T w // legalSpoke (A:=A) P r}) : Edge w :=
  Edge.ofDistinct (P.image r.val.1.1) r.val.2 (A.adj_ne r.property.2.2.2.2)

theorem paid_endpoints (r : {r : Payment T w // legalSpoke (A:=A) P r}) :
    endpoint (paidEdge P r) (P.image r.val.1.1) ∧ endpoint (paidEdge P r) r.val.2 := by
  have ne := A.adj_ne r.property.2.2.2.2
  exact ⟨ofDistinct_incident ne,by
    rw [←other_ofDistinct ne]
    exact other_is_endpoint _ _⟩

theorem paid_available (r : {r : Payment T w // legalSpoke (A:=A) P r}) :
    paidEdge P r∈A.edges := Graph.mem_edge_of_adj _ r.property.2.2.2.2

/-- Several different old centers pay simultaneously. Preserve the
original core and extend only by the paid original leaf vertices. -/
theorem realize (R : List (Payment T w))
    (ok : ∀ r∈R,legalSpoke (A:=A) P r)
    (distinctTips : (R.map (fun r => r.1.2)).Nodup)
    (distinctHeads : (R.map Prod.snd).Nodup)
    (included : A.edges⊆H.edges) :
    ∃ Q : PartialEmbedding T.graph H (old++R.map (fun r => r.1.2)),
      (∀ x∈old,Q.image x=P.image x) ∧ (∀ r∈R,Q.image r.1.2=r.2) ∧
      let E := R.attach.map (fun r => paidEdge P ⟨r.val,ok r.val r.property⟩)
      E.Nodup ∧ E⊆A.edges ∧ E.length=R.length ∧
        ∀ x, (x∈R.map Prod.snd ∨ x∈R.map (fun r => P.image r.1.1)) →
          ∃ e∈E,endpoint e x := by
  classical
  let inR (x : Fin T.order) := ∃ r∈R,r.1.2=x
  let g (x : Fin T.order) := if h : inR x then (Classical.choose h).2 else P.image x
  have keep (x : Fin T.order) (xo : x∈old) : g x=P.image x := by
    apply dite_eq_right
    intro hit
    obtain ⟨r,rm,hit⟩ := hit
    exact (ok r rm).2.2.1 (hit.symm ▸ xo)
  have tipInj {r s : Payment T w} (rm : r∈R) (sm : s∈R) (e : r.1.2=s.1.2) : r=s := by
    obtain ⟨i,hi⟩ := List.get_of_mem rm
    obtain ⟨j,hj⟩ := List.get_of_mem sm
    have eq : (R.map (fun r => r.1.2))[i.val]'(by simp)=
      (R.map (fun r => r.1.2))[j.val]'(by simp) := by
      simpa [List.getElem_map,←List.get_eq_getElem,hi,hj] using e
    have id := Fin.ext (distinctTips.eq_of_getElem_eq _ _ eq)
    exact hi.symm.trans (id ▸ hj)
  have arrive (r : Payment T w) (rm : r∈R) : g r.1.2=r.2 := by
    have e : inR r.1.2 := ⟨r,rm,rfl⟩
    change (if h : inR r.1.2 then (Classical.choose h).2 else P.image r.1.2)=r.2
    rw [dite_eq_left e,tipInj (Classical.choose_spec e).1 rm (Classical.choose_spec e).2]
  have headInj {r s : Payment T w} (rm : r∈R) (sm : s∈R) (e : r.2=s.2) : r=s := by
    obtain ⟨i,hi⟩ := List.get_of_mem rm
    obtain ⟨j,hj⟩ := List.get_of_mem sm
    have eq : (R.map Prod.snd)[i.val]'(by simp)=
      (R.map Prod.snd)[j.val]'(by simp) := by
      simpa [List.getElem_map,←List.get_eq_getElem,hi,hj] using e
    have id := Fin.ext (distinctHeads.eq_of_getElem_eq _ _ eq)
    exact hi.symm.trans (id ▸ hj)
  have available (r : Payment T w) (rm : r∈R) :
      H.Adj (P.image r.1.1) r.2 := by
    let t := (⟨r,ok r rm⟩ : {r : Payment T w // legalSpoke (A:=A) P r})
    have ne := A.adj_ne t.property.2.2.2.2
    exact edge_from_both H (included (paid_available P t)) (paid_endpoints P t).1
      (paid_endpoints P t).2 ne
  let Q : PartialEmbedding T.graph H (old++R.map (fun r => r.1.2)) := {
    image := g
    injectiveOn := by
      intro x y xm ym eq
      rcases List.mem_append.mp xm with xo|xl <;> rcases List.mem_append.mp ym with yo|yl
      · exact P.injectiveOn xo yo ((keep x xo).symm.trans (eq.trans (keep y yo)))
      · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp yl
        exact False.elim ((ok r rm).2.2.2.1 (List.mem_map.mpr
          ⟨x,xo,(keep x xo).symm.trans (eq.trans (arrive r rm))⟩))
      · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp xl
        exact False.elim ((ok r rm).2.2.2.1 (List.mem_map.mpr
          ⟨y,yo,(keep y yo).symm.trans (eq.symm.trans (arrive r rm))⟩))
      · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp xl
        obtain ⟨s,sm,rfl⟩ := List.mem_map.mp yl
        exact congrArg (fun u : Payment T w => u.1.2)
          (headInj rm sm ((arrive r rm).symm.trans (eq.trans (arrive s sm))))
    adjacent := by
      intro x y xm ym edge
      rcases List.mem_append.mp xm with xo|xl <;> rcases List.mem_append.mp ym with yo|yl
      · rw [keep x xo,keep y yo]; exact P.adjacent xo yo edge
      · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp yl
        have eq := withheld_only_parent _ _ _ _ (ok r rm).2.1 (T.graph.adj_symm edge)
        subst x
        rw [keep _ (ok r rm).1,arrive r rm]
        exact available r rm
      · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp xl
        have eq := withheld_only_parent _ _ _ _ (ok r rm).2.1 edge
        subst y
        rw [keep _ (ok r rm).1,arrive r rm]
        exact H.adj_symm (available r rm)
      · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp xl
        obtain ⟨s,sm,rfl⟩ := List.mem_map.mp yl
        have eq := withheld_only_parent _ _ _ _ (ok r rm).2.1 edge
        exact False.elim ((ok s sm).2.2.1 (eq.symm ▸ (ok r rm).1))
  }
  refine ⟨Q,keep,arrive,?_⟩
  dsimp
  have nR : R.Nodup := List.Pairwise.of_map _ (by
    intro _ _ h e
    exact h (congrArg (fun r : Payment T w => r.1.2) e)) distinctTips
  have valND : (R.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have attachND : R.attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) valND
  let pay (r : {r // r∈R}) := paidEdge P (A:=A) ⟨r.val,ok r.val r.property⟩
  have inj (a b : {r // r∈R}) (eq : pay a=pay b) : a=b := by
    apply Subtype.ext
    apply headInj a.property b.property
    have h : Orientation.name (P.image a.val.1.1,a.val.2)=
        Orientation.name (P.image b.val.1.1,b.val.2) :=
      (Leaf.name_ofDistinct _).symm.trans ((congrArg Subtype.val eq).trans (Leaf.name_ofDistinct _))
    rcases Leaf.sorted_name_inj h with ⟨_,e⟩|⟨_,e⟩
    · exact e
    · exact False.elim ((ok a.val a.property).2.2.2.1
        (List.mem_map.mpr ⟨b.val.1.1,(ok b.val b.property).1,e.symm⟩))
  have ndPay : (R.attach.map pay).Nodup := List.Pairwise.map _ (fun a b ne eq => ne (inj a b eq)) attachND
  refine ⟨ndPay,?_,by simp,?_⟩
  · intro e em
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp em
    exact paid_available P ⟨r.val,ok r.val r.property⟩
  · intro x hx
    rcases hx with h|h
    · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp h
      let t : {p : Payment T w // legalSpoke (A:=A) P p} := ⟨r,ok r rm⟩
      exact ⟨paidEdge P t,List.mem_map.mpr ⟨⟨r,rm⟩,List.mem_attach _ _,rfl⟩,(paid_endpoints P t).2⟩
    · obtain ⟨r,rm,rfl⟩ := List.mem_map.mp h
      let t : {p : Payment T w // legalSpoke (A:=A) P p} := ⟨r,ok r rm⟩
      exact ⟨paidEdge P t,List.mem_map.mpr ⟨⟨r,rm⟩,List.mem_attach _ _,rfl⟩,(paid_endpoints P t).1⟩

end BHPT.SmallCore.Assisted

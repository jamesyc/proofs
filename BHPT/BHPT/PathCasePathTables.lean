module
public import BHPT.PathCasePathLegal

@[expose] public section

/-! The real uniform table and its exact fixed-role subtable.
Different exposure orders produce the same set of legal embeddings,
not just equally bounded counts. -/

namespace BHPT.PathCase.PathEnumeration

variable {u v : Nat} {F : Graph u} {G : Graph v} {W : Fin u→List (Fin v)}

structure Schedule (F : Graph u) (G : Graph v) (W : Fin u→List (Fin v)) where
  next : List (Fin u)
  fixed : List (Fin u×Fin v)
  legal : Good F G W fixed
  positions : (next++fixed.map Prod.fst).Nodup
  complete : ∀ a : Fin u,a∈next++fixed.map Prod.fst

namespace Schedule
variable (T : Schedule F G W)

noncomputable def trails : List (List (Fin u×Fin v)) :=
  routes (legalChoices F G W) T.next T.fixed

abbrev Trail := {R // R∈T.trails}

theorem Trail.good (R : T.Trail) : Good F G W R.val :=
  realization_sound F G W T.next T.fixed R.val T.legal T.positions R.property

theorem Trail.cover (R : T.Trail) (a : Fin u) : a∈R.val.map Prod.fst := by
  rw [route_roles _ _ _ _ R.property]
  simpa only [List.mem_append,List.mem_reverse] using T.complete a

noncomputable def Trail.label (R : T.Trail) : Edge.Embedding u v :=
  (R.good T).embedding F G W (R.cover T)

theorem Trail.trail_from_image (R : T.Trail) :
    R.val = (T.next.reverse++T.fixed.map Prod.fst).map (fun a => (a,(R.label T).toFun a)) := by
  rw [←route_roles _ _ _ _ R.property,List.map_map]
  apply Eq.symm
  have h : ∀ a∈R.val, (a.1,(R.label T).toFun a.1)=id a :=
    fun a ha => Prod.ext rfl ((R.good T).embedding_at F G W (R.cover T) ha)
  exact (List.map_congr_left h).trans (List.map_id _)

theorem Trail.label_inj (R S : T.Trail) (h : R.label T=S.label T) : R=S := by
  apply Subtype.ext
  rw [R.trail_from_image T,S.trail_from_image T,h]

theorem Trail.frozen (R : T.Trail) (a : Fin u×Fin v) (ha : a∈T.fixed) :
    (R.label T).toFun a.1=a.2 := by
  apply (R.good T).embedding_at F G W (R.cover T)
  have w := route_tail _ _ _ _ R.property
  exact List.drop_subset T.next.length R.val (w.symm ▸ ha)

noncomputable def table : List (Edge.Embedding u v) := T.trails.attach.map (Trail.label T)

theorem table_length : T.table.length=T.trails.length := by simp [table]

theorem table_nodup (distinct : ∀ a,(W a).Nodup) : T.table.Nodup := by
  unfold table
  have d : T.trails.Nodup := routes_nodup (legalChoices F G W)
    (legalChoices_nodup F G W distinct) T.next T.fixed
  have e : T.trails.attach.Nodup := by
    have e' : (T.trails.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact (List.pairwise_map.mp e').imp (fun h z => h (congrArg Subtype.val z))
  exact List.pairwise_map.mpr (e.imp (fun {R S} neq eq => neq (Trail.label_inj T R S eq)))

def Fits (R : Edge.Embedding u v) : Prop :=
  (∀ a:Fin u,R.toFun a∈W a) ∧
  (∀ a b,F.Adj a b → G.Adj (R.toFun a) (R.toFun b)) ∧
  (∀ r∈T.fixed,R.toFun r.1=r.2)

private theorem same_label (E E' : Edge.Embedding u v)
    (h : ∀ a,E.toFun a=E'.toFun a) : E=E' := by
  cases E
  cases E'
  congr
  exact funext h

theorem table_spec (E : Edge.Embedding u v) : E∈T.table ↔ T.Fits E := by
  constructor
  · intro h
    obtain ⟨R,_,rfl⟩ := List.mem_map.mp h
    have b := (R.good T).embedding_valid F G W (R.cover T)
    exact ⟨b.1,b.2,R.frozen T⟩
  · intro h
    let Z := T.next.reverse.map (fun a => (a,E.toFun a))++T.fixed
    have zz : Z∈T.trails := realization_complete F G W E T.next T.fixed
      (fun a _ => h.1 a) h.2.1 h.2.2 T.positions
    let R : T.Trail := ⟨Z,zz⟩
    have eq : R.label T=E := by
      apply same_label
      intro a
      by_cases i : a∈T.next
      · exact (R.good T).embedding_at F G W (R.cover T) (z:=(a,E.toFun a))
          (List.mem_append_left _ (List.mem_map.mpr ⟨a,List.mem_reverse.mpr i,rfl⟩))
      · have i' := (List.mem_append.mp (T.complete a)).resolve_left i
        obtain ⟨b,hb,xb⟩ := List.mem_map.mp i'
        exact (congrArg (R.label T).toFun xb.symm).trans
          ((R.frozen T b hb).trans ((h.2.2 b hb).symm.trans (congrArg E.toFun xb)))
    exact List.mem_map.mpr ⟨R,List.mem_attach _ _,eq⟩

/-- The real conditional subtable: fixing new positions after the
rest have been enumerated is exactly the same as enumerating from
those positions already fixed. No independence is assumed. -/
theorem projection (S : Schedule F G W) (new : List (Fin u×Fin v))
    (eq : S.fixed=new++T.fixed) (distinct : ∀ a,(W a).Nodup) :
    S.table.Perm (T.table.filter (fun R => new.all fun b => decide (R.toFun b.1=b.2))) := by
  apply (List.perm_ext_iff_of_nodup (S.table_nodup distinct) ((T.table_nodup distinct).filter _)).mpr
  intro R
  rw [S.table_spec,List.mem_filter,T.table_spec]
  simp only [List.all_eq_true,decide_eq_true_eq,Fits,eq,List.mem_append]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b,fun x h => c x (.inr h)⟩,fun x h => c x (.inl h)⟩
  · rintro ⟨⟨a,b,c⟩,d⟩
    exact ⟨a,b,fun x h => h.elim (d x) (c x)⟩

end Schedule
end BHPT.PathCase.PathEnumeration

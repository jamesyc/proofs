module
public import BHPT.SmallCoreExceptionalSelectedPhysical

@[expose] public section

set_option maxHeartbeats 100000
namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread

variable {m c w : Nat} {G : BipartiteCopies m m c} {F : Family m} {A H : Graph w}
variable {live : (i : Fin m)→List (Fin (F i).order)}
variable {f : (i : Fin m)→PartialEmbedding (F i).graph H (live i)}
variable {tape : List (Fin c)} {legal : Fin c→Fin m→Bool} {cell : Fin m→Fin 3}
variable {out : List (Fin m×Fin c)}
variable (D : SelectedRun tape G.right G.left (List.finRange m) legal (incoming cell)
  (List.finRange m) (empty_history tape G.right) out)
variable {label : Fin m→Fin w} (T : NativeTape (G:=G) f label)
variable (labelInj : ∀ ⦃a b⦄,label a=label b→a=b)

def guestRows (G : BipartiteCopies m m c) (out : List (Fin m×Fin c)) (i : Fin m) :=
  out.filter (fun r => decide (G.left r.2=i))

def atGuest (i : Fin m) (r : {r // r∈guestRows G out i}) :
    {e : Fin c // G.left e=i} := ⟨r.val.2,of_decide_eq_true (List.mem_filter.mp r.property).2⟩

def originalRequest (i : Fin m) (r : {r // r∈guestRows G out i}) :
    Payment (F i) w := (T.source i (atGuest i r),label r.val.1)

def requestList (i : Fin m) : List (Payment (F i) w) :=
  (guestRows G out i).attach.map (originalRequest T i)

private theorem map_injective_on [DecidableEq α] {l : List α} {k : α→β}
    (nd : (l.map k).Nodup) {a b : α} (ah : a∈l) (bh : b∈l) (eq : k a=k b) : a=b := by
  obtain ⟨x,ex⟩ := List.get_of_mem ah
  obtain ⟨y,ey⟩ := List.get_of_mem bh
  have e : (l.map k)[x.val]'(by simp)=(l.map k)[y.val]'(by simp) := by
    simp only [List.getElem_map,←List.get_eq_getElem,ex,ey,eq]
  have same := Fin.ext (nd.eq_of_getElem_eq _ _ e)
  exact ex.symm.trans (same ▸ ey)

theorem selected_requests_paid (i : Fin m)
    (free : ∀ e h,legal e h=true→label h∉(live (G.left e)).map (f (G.left e)).image)
    (edge : ∀ x y,x≠y→A.Adj (label x) (label y))
    (ambient : A.edges⊆H.edges) :
    ∃ u : PartialEmbedding (F i).graph H (live i++(requestList (out:=out) T i).map (fun r => r.1.2)),
      (∀ x∈live i,u.image x=(f i).image x) ∧
      (∀ row : {r // r∈guestRows G out i},u.image (T.source i (atGuest i row)).2=label row.val.1) ∧
      ∀ row : {r // r∈guestRows G out i},
        selectedEdge D label labelInj ⟨row.val,(List.mem_filter.mp row.property).1⟩∈A.edges := by
  let S := guestRows G out i
  let L := requestList (out:=out) T i
  have valid (row : {r // r∈S}) : legalSpoke (A:=A) (f i) (originalRequest T i row) := by
    have hit := (List.mem_filter.mp row.property).1
    have rw₀ : G.left row.val.2=i := of_decide_eq_true (List.mem_filter.mp row.property).2
    have nf := D.literal row.val hit
    have e := free row.val.2 row.val.1 nf.2.2.1
    have act : G.right row.val.2≠row.val.1 := by
      intro same
      have got := row_direction D row.val hit
      rw [same] at got
      exact never_loop cell _ got
    refine ⟨T.ownerLive i _,T.originalTip i _,T.unusedTip i _,?_,?_⟩
    · change label row.val.1∉(live i).map (f i).image
      exact (congrArg (fun j : Fin m => label row.val.1∉(live j).map (f j).image) rw₀).mp e
    · change A.Adj ((f i).image (T.source i (atGuest i row)).1) (label row.val.1)
      rw [T.placed]
      exact edge _ _ act
  have ok : ∀ r∈L,legalSpoke (A:=A) (f i) r := by
    intro r h
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp h
    exact valid row
  have n := D.ticket_nodup
  change (out.map Prod.snd).Nodup at n
  have O : out.Nodup := List.Pairwise.of_map Prod.snd (fun _ _ no e => no (congrArg Prod.snd e)) n
  have ndS : S.Nodup := O.filter _
  have ndA : S.attach.Nodup := by
    have id : (S.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact List.Pairwise.of_map Subtype.val (fun _ _ ne h => ne (congrArg Subtype.val h)) id
  have tips : (L.map (fun r => r.1.2)).Nodup := by
    change (((S.attach).map (originalRequest T i)).map _).Nodup
    rw [List.map_map]
    apply List.Pairwise.map _ _ ndA
    intro a b neq e
    have actual : (T.source i (atGuest i a)).2=(T.source i (atGuest i b)).2 := e
    have same : a.val.2=b.val.2 := congrArg Subtype.val (T.uniqueTip i _ _ actual)
    exact neq (Subtype.ext (map_injective_on n
      (List.mem_filter.mp a.property).1 (List.mem_filter.mp b.property).1 same))
  have heads : (L.map Prod.snd).Nodup := by
    change (((S.attach).map (originalRequest T i)).map _).Nodup
    rw [List.map_map]
    apply List.Pairwise.map _ _ ndA
    intro a b neq e
    have eq : a.val.1=b.val.1 := labelInj e
    have am : (a.val.1,a.val.2)∈out := (List.mem_filter.mp a.property).1
    have bm : (a.val.1,b.val.2)∈out := by rw [eq]; exact (List.mem_filter.mp b.property).1
    have aa : G.left a.val.2=i := of_decide_eq_true (List.mem_filter.mp a.property).2
    have bb : G.left b.val.2=i := of_decide_eq_true (List.mem_filter.mp b.property).2
    have copy := D.one_guest_per_head (List.nodup_finRange _) a.val.1 a.val.2 b.val.2 am bm (aa.trans bb.symm)
    exact neq (Subtype.ext (Prod.ext eq copy))
  obtain ⟨u,keep,image,_⟩ := realize (f i) L ok tips heads ambient
  refine ⟨u,keep,?_,?_⟩
  · intro row
    exact image _ (List.mem_map.mpr ⟨row,List.mem_attach _ _,rfl⟩)
  · intro row
    have r := valid row
    let y : {r // r∈out} := ⟨row.val,(List.mem_filter.mp row.property).1⟩
    have avail := r.2.2.2.2
    change A.Adj ((f i).image (T.source i (atGuest i row)).1) (label row.val.1) at avail
    rw [T.placed] at avail
    have ne := A.adj_ne avail
    exact Graph.mem_edge_of_adj ne avail

end BHPT.SmallCore.ExceptionalSelected

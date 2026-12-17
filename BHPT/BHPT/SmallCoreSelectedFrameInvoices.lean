module
public import BHPT.SmallCoreSelectedNativeCounts
public import BHPT.SmallCoreOriginalPaidRehost

@[expose] public section

/-! Partition the exact selected physical debit by immutable original
guest. Preserve the old per-guest invoice by the existing PaidOriginal
rejoin; no matching choice is made again here. -/
namespace BHPT.SmallCore.ExceptionalSelected
open Assisted ExceptionalSpread MultiLeaf

variable {m c w : Nat} {G : BipartiteCopies m m c} {F : Family m} {H : Graph w}
variable {live : (i : Fin m)→List (Fin (F i).order)}
variable {f : (i : Fin m)→PartialEmbedding (F i).graph H (live i)}
variable {tickets : List (Fin c)} {legal : Fin c→Fin m→Bool} {cell : Fin m→Fin 3}
variable {out : List (Fin m×Fin c)}
variable (D : SelectedRun tickets G.right G.left (List.finRange m) legal (incoming cell)
  (List.finRange m) (empty_history tickets G.right) out)
variable {label : Fin m→Fin w} (li : ∀ ⦃a b⦄,label a=label b→a=b)
variable (T : NativeTape (G:=G) f label)

private def allRow (i : Fin m) (a : {r // r∈guestRows G out i}) : {r // r∈out} :=
  ⟨a.val,(List.mem_filter.mp a.property).1⟩

def guestDebit (i : Fin m) : List (Edge w) :=
  (guestRows G out i).attach.map (fun a=>selectedEdge D label li (allRow i a))

include D in
private theorem guestRowNodup (i : Fin m) : (guestRows G out i).Nodup := by
  have d := D.ticket_nodup
  have o : out.Nodup :=
    List.Pairwise.of_map Prod.snd (fun _ _ no eq=>no (congrArg Prod.snd eq)) d
  exact o.filter _

theorem guestDebit_nodup (i : Fin m) : (guestDebit D li i).Nodup := by
  have d := guestRowNodup D i
  have u : ((guestRows G out i).attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have nd : (guestRows G out i).attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ ne eq=>ne (congrArg Subtype.val eq)) u
  apply List.Pairwise.map _ _ nd
  intro a b ne eq
  have p := congrArg Subtype.val (selected_edge_injective D label li eq)
  exact ne (Subtype.ext (show a.val=b.val from p))

theorem guestDebit_subset (i : Fin m) : guestDebit D li i ⊆ selectedDebit D label li := by
  intro e h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨allRow i r,List.mem_attach _ _,rfl⟩

theorem guestDebit_exact :
    ((List.finRange m).flatMap (guestDebit D li)).Perm (selectedDebit D label li) := by
  have nd : ((List.finRange m).flatMap (guestDebit D li)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => guestDebit_nodup D li i,?_⟩
    apply (List.nodup_finRange m).imp
    intro i j ne e em b bm eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp em
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp bm
    have same := congrArg Subtype.val (selected_edge_injective D label li eq)
    have first : G.left x.val.2=i := of_decide_eq_true (List.mem_filter.mp x.property).2
    have second : G.left y.val.2=j := of_decide_eq_true (List.mem_filter.mp y.property).2
    exact ne (first.symm.trans ((congrArg (fun r : Fin m×Fin c=>G.left r.2) same).trans second))
  apply (List.perm_ext_iff_of_nodup nd (selected_debit_distinct D label li)).mpr
  intro e
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := List.mem_flatMap.mp h
    exact guestDebit_subset D li i he
  · intro h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    let i := G.left r.val.2
    let a : {t // t∈guestRows G out i} :=
      ⟨r.val,List.mem_filter.mpr ⟨r.property,decide_eq_true rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨a,List.mem_attach _ _,rfl⟩⟩

include D in
private theorem nd_requests (i : Fin m) :
    ((requestList (out:=out) T i).map (fun r=>r.1.2)).Nodup := by
  let Rows := guestRows G out i
  have n := D.ticket_nodup
  have ndR := guestRowNodup D i
  have u : (Rows.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have v : Rows.attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ ne eq=>ne (congrArg Subtype.val eq)) u
  change ((Rows.attach.map (originalRequest T i)).map _).Nodup
  rw [List.map_map]
  apply List.Pairwise.map _ _ v
  intro a b ne eq
  have tips : (T.source i (atGuest i a)).2=(T.source i (atGuest i b)).2 := eq
  have cols := congrArg Subtype.val (T.uniqueTip i _ _ tips)
  have one := List.get_of_mem (List.mem_filter.mp a.property).1
  have two := List.get_of_mem (List.mem_filter.mp b.property).1
  obtain ⟨x,hx⟩ := one
  obtain ⟨y,hy⟩ := two
  have e : (out.map Prod.snd)[x.val]'(by simp)=(out.map Prod.snd)[y.val]'(by simp) := by
    simp only [List.getElem_map,←List.get_eq_getElem,hx,hy]
    exact cols
  have pos := Fin.ext (n.eq_of_getElem_eq _ _ e)
  exact ne (Subtype.ext (hx.symm.trans (pos ▸ hy)))

private theorem row_arc_eq (i : Fin m) (row : {r // r∈guestRows G out i}) :
    ((f i).image (originalRequest T i row).1.1,(originalRequest T i row).2)=
      (label (G.right row.val.2),label row.val.1) :=
  Prod.ext (T.placed i (atGuest i row)) rfl

include D li in
private theorem row_loops (i : Fin m) : noLoops (directed (f i) (requestList (out:=out) T i)) := by
  intro z h
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp pm
  change ((f i).image (originalRequest T i r).1.1,(originalRequest T i r).2).1≠_
  rw [row_arc_eq T i r]
  intro same
  have ne := row_direction D r.val (allRow i r).property
  rw [li same] at ne
  exact never_loop cell _ ne

private theorem perm_subset_length [DecidableEq α] (L R : List α)
    (nd : L.Nodup) (sub : L⊆R) (size : L.length=R.length) : L.Perm R := by
  induction L generalizing R with
  | nil =>
    exact (List.length_eq_zero_iff.mp size.symm).symm ▸ List.Perm.nil
  | cons x L ih =>
    have d := List.nodup_cons.mp nd
    have rm := List.perm_cons_erase (sub List.mem_cons_self)
    have eq := rm.length_eq
    simp only [List.length_cons] at eq size
    have sub' : L⊆R.erase x := by
      intro b bm
      apply (List.mem_erase_of_ne (show b≠x from fun e=>d.1 (e ▸ bm))).mpr
      exact sub (List.mem_cons_of_mem _ bm)
    exact ((ih _ d.2 sub' (by omega)).cons x).trans rm.symm

private theorem guestDebit_oriented (i : Fin m) :
    (guestDebit D li i).Perm (orientedDebit (directed (f i) (requestList (out:=out) T i)) (row_loops D li T i)) := by
  apply perm_subset_length _ _ (guestDebit_nodup D li i)
  · intro e em
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp em
    have h : (label (G.right r.val.2),label r.val.1)∈directed (f i) (requestList (out:=out) T i) :=
      (row_arc_eq T i r) ▸ List.mem_map.mpr
        ⟨originalRequest T i r,List.mem_map.mpr ⟨r,List.mem_attach _ _,rfl⟩,rfl⟩
    exact paid_arc (row_loops D li T i) h
  · simp [guestDebit,orientedDebit,directed,requestList]

theorem per_original_bill (i : Fin m)
    (u : PartialEmbedding (F i).graph H (live i++(requestList (out:=out) T i).map (fun r=>r.1.2)))
    (keep : ∀ x∈live i,u.image x=(f i).image x)
    (put : ∀ row : {r // r∈guestRows G out i},u.image (T.source i (atGuest i row)).2=label row.val.1)
    (clear : ∀ e∈guestDebit D li i,e∉(f i).payment (fun _=>true)) :
    ((f i).payment (fun _=>true)++guestDebit D li i).Perm (u.payment (fun _=>true)) := by
  let rows := requestList (out:=out) T i
  let A := directed (f i) rows
  have paid : PaidOriginal (f i) A (rows.map (fun r=>r.1.2)) u :=
    ⟨rows,rfl,rfl,nd_requests D T i,by
      intro r m
      obtain ⟨row,_,rfl⟩ := List.mem_map.mp m
      exact ⟨T.ownerLive _ _,T.originalTip _ _,T.unusedTip _ _⟩,
      by
        intro r m
        obtain ⟨row,_,rfl⟩ := List.mem_map.mp m
        exact put row⟩
  have p := guestDebit_oriented D li T i
  have nd := p.nodup_iff.mp (guestDebit_nodup D li i)
  have none : ∀ e∈orientedDebit A (row_loops D li T i),e∉(f i).payment (fun _=>true) :=
    fun e m=>clear e (p.mem_iff.mpr m)
  exact (p.append_left ((f i).payment (fun _=>true))).trans (paid.exact_payment keep _ nd none)

end BHPT.SmallCore.ExceptionalSelected

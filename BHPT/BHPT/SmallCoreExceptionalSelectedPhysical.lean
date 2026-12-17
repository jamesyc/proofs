module
public import BHPT.SmallCoreExceptionalSelectedRoute

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted

namespace SelectedRun
variable {α β τ η : Type} [DecidableEq α] [DecidableEq β] [DecidableEq τ]
variable {tape : List τ} {tail : τ→α} {guest : τ→β} {gs : List β}
    {legal : τ→η→Bool} {tails : η→List α} {r : Nat}
    {heads : List η} {T : SelectedHistory tape tail r} {out : List (η×τ)}
    (D : SelectedRun tape tail guest gs legal tails heads T out)
include D

theorem one_ticket_per_tail_head (nd : heads.Nodup) :
    ∀ h t t',(h,t)∈out→(h,t')∈out→tail t=tail t'→t=t' := by
  induction D with
  | done => simp
  | pay h later history B next step future ih =>
    intro a t s hit hit' eq
    rcases List.mem_append.mp hit with ht|ht <;> rcases List.mem_append.mp hit' with hs|hs
    · obtain ⟨x,_,ex⟩ := List.mem_map.mp ht
      obtain ⟨y,_,ey⟩ := List.mem_map.mp hs
      have tx : B.atTail x=t := congrArg Prod.snd ex
      have sy : B.atTail y=s := congrArg Prod.snd ey
      have first := (B.literal x).2.1
      have last := (B.literal y).2.1
      have e : x=y := Subtype.ext (first.symm.trans ((congrArg tail tx).trans
        (eq.trans ((congrArg tail sy).symm.trans last))))
      exact tx.symm.trans (e ▸ sy)
    · obtain ⟨x,_,px⟩ := List.mem_map.mp ht
      have z : h=a := congrArg Prod.fst px
      exact False.elim ((List.nodup_cons.mp nd).1 (z.symm ▸ (future.literal _ hs).1))
    · obtain ⟨x,_,px⟩ := List.mem_map.mp hs
      have z : h=a := congrArg Prod.fst px
      exact False.elim ((List.nodup_cons.mp nd).1 (z.symm ▸ (future.literal _ ht).1))
    · exact ih (List.nodup_cons.mp nd).2 a t s ht hs eq

end SelectedRun

variable {m c w : Nat} {G : BipartiteCopies m m c}
variable {tape : List (Fin c)} {legal : Fin c→Fin m→Bool} {cell : Fin m→Fin 3}
variable {out : List (Fin m×Fin c)}
variable (D : SelectedRun tape G.right G.left (List.finRange m) legal (incoming cell)
  (List.finRange m) (empty_history tape G.right) out)
variable (label : Fin m→Fin w) (labelInj : ∀ ⦃a b⦄,label a=label b→a=b)

include D labelInj

omit labelInj in
theorem row_direction (row : Fin m×Fin c) (rm : row∈out) :
    pointsTo cell (G.right row.2) row.1 :=
  (mem_incoming cell _ _).mp (D.literal row rm).2.2.2.1

-- Separate the intended typed substitution so all physical consumers
-- can use the exact endpoint labels.
private theorem distinct_roles (row : {r // r∈out}) : label (G.right row.val.2)≠label row.val.1 := by
  intro e
  have real := row_direction D row.val row.property
  have eq := labelInj e
  rw [eq] at real
  exact never_loop cell _ real

def selectedEdge (row : {r // r∈out}) : Edge w :=
  Edge.ofDistinct (label (G.right row.val.2)) (label row.val.1) (distinct_roles D label labelInj row)

theorem selected_endpoints (row : {r // r∈out}) :
    endpoint (selectedEdge D label labelInj row) (label (G.right row.val.2)) ∧
      endpoint (selectedEdge D label labelInj row) (label row.val.1) := by
  let ne := distinct_roles D label labelInj row
  refine ⟨ofDistinct_incident ne,?_⟩
  let e := selectedEdge D label labelInj row
  have h : other (label (G.right row.val.2)) e=label row.val.1 := other_ofDistinct ne
  exact (congrArg (endpoint e) h).mp (other_is_endpoint _ _)

theorem selected_edge_injective {a b : {r // r∈out}}
    (eq : selectedEdge D label labelInj a=selectedEdge D label labelInj b) : a=b := by
  have h : Orientation.name (label (G.right a.val.2),label a.val.1)=
      Orientation.name (label (G.right b.val.2),label b.val.1) :=
    (Leaf.name_ofDistinct _).symm.trans ((congrArg Subtype.val eq).trans (Leaf.name_ofDistinct _))
  rcases Leaf.sorted_name_inj h with ⟨first,second⟩|⟨first,second⟩
  · have ht := labelInj second
    have ha := labelInj first
    have bm : (a.val.1,b.val.2)∈out := by
      rw [ht]; exact b.property
    have x := D.one_ticket_per_tail_head (List.nodup_finRange _) a.val.1 a.val.2 b.val.2
      (by exact a.property) bm ha
    exact Subtype.ext (Prod.ext ht x)
  · have left := labelInj first
    have right := labelInj second
    have forward := row_direction D a.val a.property
    have reverse := row_direction D b.val b.property
    rw [left] at forward
    rw [←right] at reverse
    have ne : a.val.1≠b.val.1 := by
      intro eq
      rw [eq] at reverse
      exact never_loop cell _ reverse
    rcases exactly_one_direction cell ne with e|e
    · exact False.elim (e.2 forward)
    · exact False.elim (e.2 reverse)

def selectedDebit : List (Edge w) := out.attach.map (selectedEdge D label labelInj)

theorem selected_debit_distinct : (selectedDebit D label labelInj).Nodup := by
  have h := D.ticket_nodup
  change (out.map Prod.snd).Nodup at h
  have nd : out.Nodup := List.Pairwise.of_map Prod.snd (fun _ _ ne eq => ne (congrArg Prod.snd eq)) h
  have h' : (out.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have ane : out.attach.Nodup := List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) h'
  exact List.Pairwise.map _ (fun _ _ ne eq => ne (selected_edge_injective D label labelInj eq)) ane

omit D labelInj in
private theorem unique_cut_edge {e f : Edge w} {x y : Fin w}
    (a : endpoint e x) (b : endpoint e y) (c : endpoint f x) (d : endpoint f y) (ne : x≠y) :
    e=f := by
  have ordered (e : Edge w) := e.property
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d
  all_goals first
    | exact False.elim (ne (a.trans b.symm))
    | exact False.elim (ne (c.trans d.symm))
    | exact Subtype.ext (Prod.ext (a.symm.trans c) (b.symm.trans d))
    | exact Subtype.ext (Prod.ext (b.symm.trans d) (a.symm.trans c))
    | have L := ordered e; have M := ordered f
      change e.low.val<e.high.val at L
      change f.low.val<f.high.val at M
      rw [←a,←b] at L <;> rw [←c,←d] at M <;> omega

/-- Exact physical edges of the entire selected clique. No extra
claim is made about the embeddings supplying the measured tickets. -/
theorem selected_debit_exact (e : Edge w) :
    e∈selectedDebit D label labelInj ↔ e∈(cliqueZone ((List.finRange m).map label)).edges := by
  rw [clique_iff_onPanel]
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨u,v⟩ := selected_endpoints D label labelInj a
    have lu : label (G.right a.val.2)∈(List.finRange m).map label := List.mem_map.mpr ⟨G.right a.val.2,List.mem_finRange _,rfl⟩
    have lv : label a.val.1∈(List.finRange m).map label := List.mem_map.mpr ⟨a.val.1,List.mem_finRange _,rfl⟩
    rcases u with u|u <;> rcases v with v|v
    · exact False.elim (distinct_roles D label labelInj a (u.trans v.symm))
    · exact ⟨u ▸ lu,v ▸ lv⟩
    · exact ⟨v ▸ lv,u ▸ lu⟩
    · exact False.elim (distinct_roles D label labelInj a (u.trans v.symm))
  · rintro ⟨h₀,h₁⟩
    obtain ⟨x,_,lx⟩ := List.mem_map.mp h₀
    obtain ⟨y,_,ly⟩ := List.mem_map.mp h₁
    have ne : x≠y := fun eq => e.low_ne_high (lx.symm.trans ((congrArg label eq).trans ly))
    have ax : endpoint e (label x) := .inl lx
    have ay : endpoint e (label y) := .inr ly
    have loc (a b : Fin m) (turn : pointsTo cell a b) (ab : a≠b)
        (ha : endpoint e (label a)) (hb : endpoint e (label b)) : e∈selectedDebit D label labelInj := by
      obtain ⟨t,tm,tail⟩ := D.coverage b (List.mem_finRange b) a ((mem_incoming cell _ _).mpr turn)
      let w : {z // z∈out} := ⟨(b,t),tm⟩
      have ends := selected_endpoints D label labelInj w
      have x' : endpoint (selectedEdge D label labelInj w) (label a) :=
        (congrArg (fun x => endpoint (selectedEdge D label labelInj w) (label x)) tail).mp ends.1
      have same := unique_cut_edge ha hb x' ends.2 (fun eq => ab (labelInj eq))
      exact same ▸ List.mem_map.mpr ⟨w,List.mem_attach _ _,rfl⟩
    rcases exactly_one_direction cell ne with k|k
    · exact loc x y k.1 ne ax ay
    · exact loc y x k.1 ne.symm ay ax

end BHPT.SmallCore.ExceptionalSelected

module
public import BHPT.SmallCoreCourtFringe

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {spare : Nat}

namespace Court
variable (V : Z.Court spare) {E : List (Edge (m+1+p))}

variable (q : binQuota n F m D)

theorem prepaid_inside (a : Edge (m+1+p)) (h : a∈V.prepaid q) :
    ∃ x∈Z.fringeLabels,∃ y∈Z.fringeLabels,a.val=Orientation.name (x,y) := by
  obtain ⟨i,im,z,zm,e⟩ := (Z.mem_primaryFringeEdges q V.skips a).mp h
  exact ⟨_,Z.primary_sub_fringe (List.mem_map.mpr ⟨i,im,rfl⟩),z,
    (Z.payment_heads_valid q im (V.skips_donor _) zm).1,e⟩

theorem prepaid_zero (x : Fin (m+1+p)) :
    targetsInto (V.prepaid q) Z.regLabels x=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y h
  obtain ⟨hit,r⟩ := target_iff.mp h
  obtain ⟨a,am,eq⟩ := List.mem_map.mp hit
  obtain ⟨u,uf,z,zf,e⟩ := V.prepaid_inside q a am
  apply Z.reg_off_fringe r
  rcases Leaf.sorted_name_inj (e.symm.trans eq) with ⟨_,h⟩|⟨h,_⟩
  · exact h ▸ zf
  · exact h ▸ uf

theorem fringe_row_inside {a : Receipt V.frames} (am : a∈V.fringeRows q) :
    tailOf V.frames a.1∈primaryLabels F m p D ∧ a.2∈Z.fringeLabels := by
  obtain ⟨i,im,r⟩ := List.mem_flatMap.mp am
  obtain ⟨h,g⟩ := V.range_row q r
  exact ⟨List.mem_map.mpr ⟨i,im,h.symm⟩,(Z.payment_heads_valid q im (V.skips_donor _) g).1⟩

/-- All new payments go from fringe to regular labels.  Nothing is
recorded as a payment until a literal original leaf has received that
head in a legal bipartite coloring. -/
structure Progress (E : List (Edge (m+1+p))) where
  extra : List (Edge (m+1+p))
  fresh : List (Receipt V.frames)
  balance : extra.map Subtype.val=fresh.map (receiptName V.frames)
  forward : ∀ a∈fresh,a.2∈Z.regLabels ∧ tailOf V.frames a.1∈Z.fringeLabels
  valid : StageStock V.frames (E++V.prepaid q++extra) (V.fringeRows q++fresh)

variable {V q}
namespace Progress
variable (W : V.Progress q E)
noncomputable abbrev ledger := E++V.prepaid q++W.extra
abbrev rows := V.fringeRows q++W.fresh

def initial (A : V.Opening E) (q : binQuota n F m D) (thin : 30*β≤1) :
    V.Progress q E := ⟨[],[],rfl,fun _ h => False.elim (List.not_mem_nil h),
      by rw [List.append_nil,List.append_nil];exact V.stage q A thin⟩

theorem contact {x y : Fin (m+1+p)}
    (xr : x∈Z.fringeLabels) (hit : Orientation.name (x,y)∈W.extra.map Subtype.val) :
    ∃ a∈W.fresh,tailOf V.frames a.1=x ∧ a.2=y := by
  rw [W.balance] at hit
  obtain ⟨a,am,eq⟩ := List.mem_map.mp hit
  rcases Leaf.sorted_name_inj eq with g|h
  · exact ⟨a,am,g⟩
  · exact False.elim (Z.reg_off_fringe (W.forward a am).1 (h.2.symm ▸ xr))

theorem target_untouched {x : Fin (m+1+p)} (xf : x∈Z.fringeLabels)
    (clear : ∀ a∈W.fresh,tailOf V.frames a.1≠x) :
    targetsInto W.ledger Z.regLabels x=targetsInto E Z.regLabels x := by
  have z : targetsInto W.extra Z.regLabels x=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y ym
    obtain ⟨a,am,atX,_⟩ := W.contact xf (target_iff.mp ym).1
    exact clear a am atX
  rw [ledger,target_into_append,target_into_append,V.prepaid_zero,z,List.append_nil,List.append_nil]

theorem demand_cap {x : Fin (m+1+p)} (xf : x∈Z.fringeLabels) :
    (targetsInto W.extra Z.regLabels x).length ≤ (pendingAt V.frames [] x).length := by
  let rowsAt := W.fresh.filter (fun a => decide (tailOf V.frames a.1=x))
  have sub : targetsInto W.extra Z.regLabels x ⊆ rowsAt.map Prod.snd := by
    intro y ym
    obtain ⟨a,am,atX,e⟩ := W.contact xf (target_iff.mp ym).1
    exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨am,decide_eq_true atX⟩,e⟩
  have ne := (List.nodup_append.mp W.valid.hostND).2.1
  have cap := List.Nodup.length_le_of_subset ((debit_targets_nodup ne x).filter _) sub
  have nd := W.valid.IDs
  rw [List.map_append] at nd
  have rn : (rowsAt.map Prod.fst).Nodup := List.pairwise_map.mpr
    ((List.pairwise_map.mp (List.nodup_append.mp nd).2.1).filter _)
  have tier : rowsAt.map Prod.fst⊆pendingAt V.frames [] x := by
    intro i im
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp im
    exact (pending_at_exact _ _ _ _).mpr ⟨by simp,of_decide_eq_true (List.mem_filter.mp am).2⟩
  have top := rn.length_le_of_subset tier
  rw [List.length_map] at cap top
  exact Nat.le_trans cap top

def receipts (L : List (Fin (tape V.frames).length))
    (B : (StageCopies V.frames L).LeafBill (debitForest (Edge.graphComplete _) W.ledger)
      (stageAllowed V.frames W.ledger W.rows Z.regLabels L)) : List (Receipt V.frames) :=
  (List.finRange L.length).map (fun i => (L.get i,B.head i))

variable (L : List (Fin (tape V.frames).length))
  (B : (StageCopies V.frames L).LeafBill (debitForest (Edge.graphComplete _) W.ledger)
      (stageAllowed V.frames W.ledger W.rows Z.regLabels L))

theorem receipt_ids : (W.receipts L B).map Prod.fst=L := by
  unfold receipts
  rw [List.map_map]
  change (List.finRange L.length).map L.get=L
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem receipt_names : B.spent.map Subtype.val=(W.receipts L B).map (receiptName V.frames) := by
  unfold BipartiteCopies.LeafBill.spent receipts
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro i _
  change (B.physical i).val=receiptName V.frames (L.get i,B.head i)
  rw [BipartiteCopies.LeafBill.physical,Leaf.name_ofDistinct]
  rfl

noncomputable def advance (nd : L.Nodup) (fresh : ∀ i∈L,i∉W.rows.map Prod.fst)
    (zone : ∀ i∈L,tailOf V.frames i∈Z.fringeLabels) :
    V.Progress q E where
  extra := W.extra++B.spent
  fresh := W.fresh++W.receipts L B
  balance := by rw [List.map_append,List.map_append,W.balance,W.receipt_names L B]
  forward := by
    intro a am
    rcases List.mem_append.mp am with h|h
    · exact W.forward a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨(stage_allowed_live _ _ _ _ _ i _ (B.legal i)).1,zone _ (List.get_mem _ _)⟩
  valid := by
    rw [←List.append_assoc,←List.append_assoc]
    apply W.valid.add_raw _ _ _ _ _ (W.receipt_names L B)
    · intro a am
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp am
      exact (stage_allowed_live _ _ _ _ _ i _ (B.legal i)).2
    · intro a am b bm l r
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp am
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp bm
      have eq := B.new_guest_label i j l r
      subst j; rfl
    · intro a am
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp am
      exact Graph.adj_complete.mpr ((debitForest (Edge.graphComplete _) W.ledger).adj_ne (B.adjacent i))
    · exact List.nodup_append.mpr ⟨W.valid.hostND,B.spent_nodup,fun _ am _ bm eq =>
        (mem_debitForest.mp (B.spent_sub bm)).2 (eq ▸ am)⟩
    · rw [List.map_append,W.receipt_ids]
      exact List.nodup_append.mpr ⟨W.valid.IDs,nd,fun _ am _ bm eq => fresh _ bm (eq ▸ am)⟩

end Progress
end Court
end BHPT.SmallCore.Regular.Layout

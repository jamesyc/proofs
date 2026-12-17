module
public import BHPT.SmallCoreDonorBatchJoin

@[expose] public section

namespace BHPT.SmallCore.MultiLeaf
variable {F : Family g} {v : Nat}
  (P : Frames F (Edge.graphComplete v))

abbrev StageCopies (L : List (Fin (tape P).length)) := (copies P).restrict L

def rowTargets (old : List (Receipt P)) (i : Fin g) : List (Fin v) :=
  (old.filter (fun a => decide ((copies P).left a.1=i))).map Prod.snd

def placedTargets (i : Fin g) : List (Fin v) := (P i).live.map (P i).placed.image

def stageAllowed (E : List (Edge v)) (old : List (Receipt P)) (R : List (Fin v))
    (L : List (Fin (tape P).length)) (i : Fin L.length) : List (Fin v) :=
  Hall.without (liveHeads E R ((StageCopies P L).right i))
    (placedTargets P ((StageCopies P L).left i)++rowTargets P old ((StageCopies P L).left i))

theorem stage_allowed_live (E : List (Edge v)) (old : List (Receipt P)) (R : List (Fin v))
    (L : List (Fin (tape P).length)) (i : Fin L.length) (r : Fin v)
    (rm : r∈stageAllowed P E old R L i) :
    r∈R ∧ r∉placedTargets P ((StageCopies P L).left i) ∧
      r∉rowTargets P old ((StageCopies P L).left i) := by
  obtain ⟨a,b⟩ := Hall.mem_without.mp rm
  exact ⟨(Hall.mem_without.mp a).1,fun h => b (List.mem_append_left _ h),
    fun h => b (List.mem_append_right _ h)⟩

/-- One batch of original special leaves, into the actual R palette.
The slots are selected by original IDs, not newly renumbered source
vertices. Allowed lists exclude both prior physical edges and every
already used head in that original guest. -/
theorem pay_special_stage (E : List (Edge v)) (nd : E.Nodup)
    (old : List (Receipt P)) (oldID : (old.map Prod.fst).Nodup)
    (S R : List (Fin v)) (apart : ∀ x∈R,x∉S) (rn : R.Nodup)
    (L : List (Fin (tape P).length)) (ln : L.Nodup)
    (fresh : ∀ e∈L,e∉old.map Prod.fst)
    (tail : ∀ e, (StageCopies P L).right e∈S) (k : Nat)
    (guestBand : ∀ i,(StageCopies P L).leftDegree i≤k)
    (tailBand : ∀ x,(StageCopies P L).rightDegree x≤k)
    (fits : ∀ e,k≤(stageAllowed P E old R L e).length) :
    ∃ B : (StageCopies P L).LeafBill (debitForest (Edge.graphComplete v) E) (stageAllowed P E old R L),
      let added : List (Receipt P) := (List.finRange L.length).map (fun e => (L.get e,B.head e))
      added.map Prod.fst=L ∧
      ((old++added).map Prod.fst).Nodup ∧
      (E++B.spent).Nodup ∧
      (∀ a∈added,a.2∈R ∧ a.2∉placedTargets P ((copies P).left a.1) ∧
        a.2∉rowTargets P old ((copies P).left a.1)) ∧
      (∀ a∈added,∀ b∈added,(copies P).left a.1=(copies P).left b.1→a.2=b.2→a=b) ∧
      (B.spent.map Subtype.val=added.map (receiptName P)) ∧
      ∀ e∈B.spent,e.low∈S ∨ e.high∈S := by
  have avail (e : Fin L.length) (y : Fin v) (h : y∈stageAllowed P E old R L e) :
      (debitForest (Edge.graphComplete v) E).Adj (StageCopies P L |>.right e) y ∧ y∉S := by
    have out := apart y (stage_allowed_live P E old R L e y h).1
    exact ⟨live_heads_adj E R (fun eq => out (eq ▸ tail e)) (Hall.mem_without.mp h).1,out⟩
  obtain ⟨B⟩ := (StageCopies P L).pay_leaves (debitForest (Edge.graphComplete v) E)
    (stageAllowed P E old R L) guestBand tailBand
    (fun _ => Hall.without_nodup (Hall.without_nodup rn)) fits
    (fun x y => x∈S ∧ y∉S) (fun _ _ a b => b.2 a.1)
    (fun i y ym => ⟨(avail i y ym).1,tail i,(avail i y ym).2⟩)
  let added : List (Receipt P) := (List.finRange L.length).map (fun e => (L.get e,B.head e))
  have IDs : added.map Prod.fst=L := by
    unfold added
    rw [List.map_map]
    change ((List.finRange L.length).map L.get)=L
    apply List.ext_getElem
    · simp
    · intro i hi hn
      simp
  have IDnd : ((old++added).map Prod.fst).Nodup := by
    rw [List.map_append,IDs]
    exact List.nodup_append.mpr ⟨oldID,ln,fun a am b bm eq => fresh b bm (eq ▸ am)⟩
  have disj : (E++B.spent).Nodup :=
    List.nodup_append.mpr ⟨nd,B.spent_nodup,fun a am b bm eq =>
      (mem_debitForest.mp (B.spent_sub bm)).2 (eq ▸ am)⟩
  refine ⟨B,IDs,IDnd,disj,?_,?_,?_,?_⟩
  · intro a am
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp am
    exact stage_allowed_live P E old R L i (B.head i) (B.legal i)
  · intro a am b bm l r
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp am
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp bm
    have eq := B.new_guest_label i j l r
    subst j
    rfl
  · unfold BipartiteCopies.LeafBill.spent
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro i _
    change (B.physical i).val=receiptName P (L.get i,B.head i)
    rw [BipartiteCopies.LeafBill.physical,Leaf.name_ofDistinct]
    rfl
  · intro e em
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp em
    exact (ofDistinct_incident _).elim (fun h => Or.inl (h ▸ tail i)) (fun h => Or.inr (h ▸ tail i))

end BHPT.SmallCore.MultiLeaf

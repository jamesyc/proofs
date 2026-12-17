module
public import BHPT.SmallCoreSafePalette
public import BHPT.SmallCoreAnchorMass

@[expose] public section

/-! Delete precisely the two cycle partners at each block, supplying
the exact near-complete input and keeping the correction cycle free. -/
namespace BHPT.SmallCore.SafePairs.Native

variable {l : Nat}

/-- The edge of the cyclic order, including its wrap edge. -/
def cycleEdge (e : Edge l) : Prop :=
  e.high.val=e.low.val+1 ∨ (e.low.val=0 ∧ e.high.val=l-1)

instance (e : Edge l) : Decidable (cycleEdge e) := by unfold cycleEdge; infer_instance

def withoutCycle (l : Nat) : Graph l :=
  ⟨(Edge.complete l).filter (fun e => decide (¬cycleEdge e)),(Edge.complete_nodup l).filter _⟩

theorem without_cycle_mem (e : Edge l) : e∈(withoutCycle l).edges ↔ ¬cycleEdge e := by
  simp only [withoutCycle,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨Edge.mem_complete e,h⟩⟩

def cycPred (x : Fin l) : Fin l :=
  ⟨if x.val=0 then l-1 else x.val-1,by have z := x.isLt; split <;> omega⟩

def cycSucc (x : Fin l) : Fin l :=
  ⟨if x.val+1=l then 0 else x.val+1,by have z := x.isLt; split <;> omega⟩

theorem cycle_partner {e : Edge l} {x y : Fin l}
    (ep : (e.low=x ∧ e.high=y) ∨ (e.high=x ∧ e.low=y)) (c : cycleEdge e) :
    y=cycPred x ∨ y=cycSucc x := by
  have lower : e.low.val<e.high.val := e.property
  have top := e.high.isLt
  rcases ep with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · unfold cycleEdge at c
    rcases c with h | ⟨a,b⟩
    · right
      apply Fin.ext
      change y.val=(if x.val+1=l then 0 else x.val+1)
      rw [←hx,←hy]
      split <;> omega
    · left
      apply Fin.ext
      change y.val=(if x.val=0 then l-1 else x.val-1)
      rw [←hx,←hy,ite_eq_left a]
      exact b
  · unfold cycleEdge at c
    rcases c with h | ⟨a,b⟩
    · left
      apply Fin.ext
      change y.val=(if x.val=0 then l-1 else x.val-1)
      rw [←hx,←hy]
      split <;> omega
    · right
      apply Fin.ext
      change y.val=(if x.val+1=l then 0 else x.val+1)
      rw [←hx,←hy]
      split <;> omega

theorem all_not_cycle_adjacent (x y : Fin l)
    (outside : y∉[x,cycPred x,cycSucc x]) : (withoutCycle l).Adj x y := by
  have ne : x≠y := by
    intro eq
    exact outside (eq ▸ List.mem_cons_self)
  let e := Edge.ofDistinct x y ne
  have ends : (e.low=x ∧ e.high=y) ∨ (e.high=x ∧ e.low=y) := by
    unfold e Edge.ofDistinct
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  have nc : ¬cycleEdge e := by
    intro c
    rcases cycle_partner ends c with h | h <;> exact outside (by simp [h])
  exact ⟨e,(without_cycle_mem e).mpr nc,ends.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩)
    (fun h => .inr ⟨h.1.symm,h.2.symm⟩)⟩

theorem without_cycle_degree (x : Fin l) : l≤(withoutCycle l).degree x+3 := by
  let bad := [x,cycPred x,cycSucc x]
  let P := List.finRange l
  let used := P.filter (fun y => decide (y∈bad))
  let kept := P.filter (fun y => !decide (y∈bad))
  have total : used.length+kept.length=P.length := Graph.length_filter_split P _
  have u : used.length≤3 := by
    have nd : used.Nodup := (List.nodup_finRange _).filter _
    exact nd.length_le_of_subset (l₂:=bad) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have k := adjacent_label_count (withoutCycle l) x kept
    ((List.nodup_finRange _).filter _) (fun y h => by
      apply all_not_cycle_adjacent
      intro no
      have yes := (List.mem_filter.mp h).2
      simp at yes
      exact yes no)
  rw [List.length_finRange] at total
  omega

/-- Normalize actual load shares from the preliminary linear transfer. -/
def loadShare (G : Graph l) (t : Fin l→Rat) (D : Rat) (e : Fin G.edges.length) : Rat :=
  (1:Rat)/2+(t (G.edges.get e).low-t (G.edges.get e).high)/D

theorem share_range_from_load (G : Graph l) (t : Fin l→Rat) (D margin : Rat)
    (positive : 0<D)
    (span : ∀ x y,t x-t y≤((1:Rat)/2-margin)*D)
    (e : Fin G.edges.length) :
    margin≤loadShare G t D e ∧ loadShare G t D e≤1-margin := by
  let lo := (G.edges.get e).low
  let hi := (G.edges.get e).high
  have h₁ := div_le_from_mul positive (span lo hi)
  have opposite := span hi lo
  have h₂ : margin-(1:Rat)/2≤(t lo-t hi)/D := by
    apply le_div_from_mul positive
    grind
  change margin≤(1:Rat)/2+(t lo-t hi)/D ∧ (1:Rat)/2+(t lo-t hi)/D≤1-margin
  grind

/-- Difference bound for the far case is genuinely relative to the
small removal budget, not only to the number of remaining hosts. -/
theorem far_span (η n D s : Rat)
    (η0 : 0≤η) (η1 : η≤1) (n0 : 0≤n)
    (removed : s≤(1:Rat)/100*η*n) (total : D+s=2*n+1) :
    (1-η/2)*n≤((1:Rat)/2-(6:Rat)/25*η)*D := by
  have keep : (2-(1:Rat)/100*η)*n≤D := by grind
  have c0 : 0≤(1:Rat)/2-(6:Rat)/25*η := by grind
  have bigger := Rat.mul_le_mul_of_nonneg_left keep c0
  have p0 := Rat.mul_nonneg η0 η0
  have p : 1-η/2≤((1:Rat)/2-(6:Rat)/25*η)*(2-(1:Rat)/100*η) := by grind
  have lift := Rat.mul_le_mul_of_nonneg_right p n0
  grind

end BHPT.SmallCore.SafePairs.Native

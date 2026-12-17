module
public import BHPT.SmallCoreNativeOrdinaryRoom
public import BHPT.SmallCoreForestOrder

@[expose] public section

/-! The original ordinary guest determines the high/low roster. Select
a maximizer of actual slot contacts, locate that unique private seed
first, and depth-sort the other low original vertices. -/
namespace BHPT.SmallCore
open SlotJoin Regular

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

structure SourcePlan (cut : Nat) where
  anchor : Fin G.order
  done : List (Fin G.order)
  pending : List (Fin G.order)
  high : List (Fin G.order)
  seed_shape : done=[] ∧ pending=[] ∨ done=[anchor]
  cover : ((done++pending)++high).Perm S.outside
  validHigh : ∀ x∈high,cut<G.graph.degree x
  validLow : ∀ x∈done++pending,G.graph.degree x≤cut
  anchorOutside : anchor∈S.outside
  order : (done++pending).Pairwise (fun x y => G.graph.depth anchor x≤G.graph.depth anchor y)
  pendingOffAnchor : ∀ x∈pending,x≠anchor
  top : ∀ x∈pending,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length

theorem outside_nonempty (room : 2*r<G.order) : S.outside≠[] := by
  intro empty
  have covered : List.finRange G.order⊆vertices S.slots := by
    intro x _
    have h := S.fills x
    rwa [empty,List.nil_append] at h
  have h := (List.nodup_finRange _).length_le_of_subset covered
  rw [List.length_finRange,vertices_length,S.size] at h
  omega

theorem source_plan (cut : Nat) (room : 2*r<G.order) : Nonempty (S.SourcePlan cut) := by
  let low := S.outside.filter (fun x => decide (G.graph.degree x≤cut))
  let high := S.outside.filter (fun x => !decide (G.graph.degree x≤cut))
  have topart : (low++high).Perm S.outside := List.filter_append_perm _ _
  have outLow (x : Fin G.order) (m : x∈low) : x∈S.outside := (List.mem_filter.mp m).1
  have validL (x : Fin G.order) (m : x∈low) : G.graph.degree x≤cut :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have validH (x : Fin G.order) (m : x∈high) : cut<G.graph.degree x := by
    have h := (List.mem_filter.mp m).2
    simpa only [Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_le] using h
  by_cases empty : low=[]
  · obtain ⟨a,am⟩ := List.exists_mem_of_ne_nil S.outside (S.outside_nonempty room)
    have all : high.Perm S.outside := by simpa only [empty,List.nil_append] using topart
    exact ⟨⟨a,[],[],high,.inl ⟨rfl,rfl⟩,all,validH,by simp,am,by simp,by simp,by simp⟩⟩
  · obtain ⟨a,am,largest,_⟩ := S.choose_anchor low empty outLow
    let tail := Hall.without low [a]
    let pending := orderedForest G a tail
    have ordered := orderedForest_perm G a tail
    have tailAway (x : Fin G.order) (m : x∈pending) : x≠a := by
      have inL := (Hall.mem_without.mp (ordered.mem_iff.mp m)).2
      exact fun h => inL (List.mem_singleton.mpr h)
    have split : ([a]++tail).Perm low := Hall.perm_without
      (S.outside_nodup.filter _) (by simp) (fun _ h => (List.mem_singleton.mp h).symm ▸ am)
    have all : (([a]++pending)++high).Perm S.outside :=
      (((List.Perm.refl [a]).append ordered).append_right high).trans (split.append_right high |>.trans topart)
    have peek (x : Fin G.order) (hx : x∈pending) : x∈low :=
      (Hall.mem_without.mp (ordered.mem_iff.mp hx)).1
    refine ⟨⟨a,[a],pending,high,.inr rfl,all,validH,?_,outLow a am,?_,tailAway,
      (fun x hx => largest x (peek x hx))⟩⟩
    · intro x h
      rcases List.mem_append.mp h with first|last
      · exact validL x ((List.mem_singleton.mp first).symm ▸ am)
      · exact validL x (peek x last)
    · exact forest_append_anchor_order G a tail

theorem SourcePlan.sourceNodup {cut : Nat} (P : S.SourcePlan cut) :
    ((P.done++P.pending)++P.high).Nodup :=
  P.cover.nodup_iff.mpr S.outside_nodup

theorem SourcePlan.size_low {cut n : Nat} (P : S.SourcePlan cut) (fit : G.size≤n) :
    (P.done++P.pending).length≤n+1 := by
  have full := P.cover.length_eq
  rw [List.length_append] at full
  have base := S.outside_nodup.length_le_of_subset (l₂:=List.finRange G.order)
    (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at base
  have order := G.order_eq_size_add_one
  omega

end OrdinarySlots

theorem RawLedger.row_slot_outside {F : Family g} {I e n spare T : Nat}
    (C : RawLedger F n spare (n/(2*I)) T (gap e))
    (ipos : 0<I) (eRoom : 2*slotDen I≤e) (nRoom : 2*slotDen I≤n)
    (i : Fin C.ordinaryCount) (r : Nat) (rowFit : r≤passive (totalEdges C.ordinary) n) :
    2*r<(C.ordinary i).order := by
  have a := Nat.mul_le_mul_left (slotDen I) rowFit
  have usable := C.passive_slot_room ipos eRoom nRoom
  have b : 4*I≤slotDen I := by
    unfold slotDen
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h := Nat.le_trans (Nat.mul_le_mul_right r b) (Nat.le_trans a usable)
  have eq : (2*r)*(2*I)=(4*I)*r := by
    calc
      _ = (2*2)*I*r := by ac_rfl
      _ = _ := rfl
  have upper := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) ipos)).mpr (eq.symm ▸ h)
  have lower := C.ordinaryCore i
  have bound := Nat.sub_le (C.ordinary i).coreCount 1
  change (C.ordinary i).coreExcess≤(C.ordinary i).coreCount at bound
  have all := List.length_filter_le (fun x => decide (2≤(C.ordinary i).graph.degree x)) (List.finRange (C.ordinary i).order)
  change ((C.ordinary i).coreCount)≤_ at all
  rw [List.length_finRange] at all
  omega

/-- Choose all private anchor host addresses at once, indexed by the
original ordinary guest IDs, before any adaptive low-forest insertion. -/
theorem RawLedger.private_anchor_addresses {F : Family g} {n spare T₀ T : Nat} {ε : Rat}
    (C : RawLedger F n spare T₀ T ε) (n0 : 0<n)
    (cand : List (Fin w)) (distinct : cand.Nodup)
    (stock : 2*passive (totalEdges C.ordinary) n+1≤cand.length) :
    ∃ lane : Fin C.ordinaryCount→Fin w,
      (∀ i,lane i∈cand) ∧ ∀ i j,lane i=lane j→i=j := by
  have len := Nat.le_trans (C.ordinary_count n0).2 stock
  let addr (i : Fin C.ordinaryCount) := i.castLE len
  exact ⟨fun i => cand.get (addr i),fun i => List.get_mem _ _,fun i j eq =>
    Fin.ext (distinct.getElem_inj.mp eq)⟩

end BHPT.SmallCore

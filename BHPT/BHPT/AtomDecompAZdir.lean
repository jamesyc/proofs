module
public import BHPT.AtomDecompAZmask

@[expose] public section

/-! For a fixed observed parent host, each guest pays at most
one omission. The direction row and the unweighted witnessing
row are both instances. -/
namespace BHPT.TerminalMoments
open Binary Nibble Coins
variable {m v g : Nat}

theorem permission_change (P : TerminalRoster m v g) (x y : Fin v)
    (f : Fin m→Rat) (bound : ∀ u,Box (f u) 1)
    (a b : Fin g×Fin v→Bool) (L : List (Fin g)) (same : ∀ i,i∉L→a (i,x)=b (i,x)) :
    Box (((P.directionIndex a y x).map f).sum-((P.directionIndex b y x).map f).sum)
      (L.length:Rat) := by
  let hit := fun u => decide (P.image u=y ∧ P.guest u∈L)
  let unpaid := (List.finRange m).filter hit
  have h (u) (m : u∈unpaid) : P.image u=y ∧ P.guest u∈L :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have nd : (unpaid.map P.guest).Nodup :=
    nodup_key_of_injective_on _ _ ((List.nodup_finRange _).filter _)
      (fun a b e => P.no_repeat ((h _ a).1.trans (h _ b).1.symm) e)
  have cap : (unpaid.length:Rat)≤(L.length:Rat) := by
    apply Rat.natCast_le_natCast.mpr
    rw [←List.length_map (f:=P.guest)]
    apply nd.length_le_of_subset
    intro i hi
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp hi
    exact (h u n).2
  rw [TerminalRoster.directionIndex,TerminalRoster.directionIndex,sum_filter_as_ite,
    sum_filter_as_ite,←rat_sum_map_sub]
  apply Box.enlarge (B:=(L.length:Rat)) (A:=(unpaid.length:Rat)) _ cap
  have eq : (unpaid.length:Rat)=((List.finRange m).map fun u => if hit u then (1:Rat) else 0).sum :=
    by rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]
  rw [eq]
  apply sum_box
  intro u _
  by_cases e : P.image u=y
  · by_cases k : P.guest u∈L
    · have d := bound u
      cases p : a (P.guest u,x) <;> cases q : b (P.guest u,x) <;>
        simp [hit,e,k,Box] <;> unfold Box at d <;> grind
    · simp [hit,e,k,same _ k,Box,Rat.sub_self]
  · simp [hit,e,Box,Rat.sub_self]

theorem guest_change (P : TerminalRoster m v g) (t : EdgeTag v)
    (a b : Fin g×Fin v→Bool) (L : List (Fin g))
    (same : ∀ i,i∉L→a (i,t.arc.2)=b (i,t.arc.2)) :
    Box (((guestsAt P.queue a t).length:Rat)-((guestsAt P.queue b t).length:Rat))
      (L.length:Rat) := by
  have h := permission_change P t.arc.2 t.arc.1 (fun _ => 1)
    (fun _ => by unfold Box;decide) a b L same
  have exactCount (p) := direction_reindex P p t (fun _ => 1)
  rw [←exactCount a,←exactCount b,directionTest,directionTest,rat_sum_const,rat_sum_const,
    Rat.mul_one,Rat.mul_one] at h
  exact h

theorem positive_guest_transfer (P : TerminalRoster m v g) (t : EdgeTag v)
    (a b : Fin g×Fin v→Bool) (L : List (Fin g))
    (keep : ∀ i,i∉L→b (i,t.arc.2)=true→a (i,t.arc.2)=true) :
    ((guestsAt P.queue b t).length:Rat)≤((guestsAt P.queue a t).length:Rat)+(L.length:Rat) := by
  let c := fun x => a x && b x
  have same (i) (p : i∉L) : c (i,t.arc.2)=b (i,t.arc.2) := by
    cases e : b (i,t.arc.2) <;> simp [c,e]
    exact keep i p e
  have h := (guest_change P t c b L same).1
  have sub : guestsAt P.queue c t⊆guestsAt P.queue a t := by
    intro i m
    have d := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨d.1,Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp d.2).1,(Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp d.2).2).1⟩⟩
  have k : ((guestsAt P.queue c t).length:Rat)≤((guestsAt P.queue a t).length:Rat) := Rat.natCast_le_natCast.mpr
    (List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) sub)
  clear sub same keep
  change - (L.length:Rat) ≤ ((guestsAt P.queue c t).length:Rat)-((guestsAt P.queue b t).length:Rat) at h
  grind

end BHPT.TerminalMoments

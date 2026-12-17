module
public import BHPT.SmallCorePartnerFrame
public import BHPT.SmallCoreAnchorMass

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}


variable (Z) in
/-- A planted pivot partner or a free extra. In the latter case all
sites, including the root, are in the dedicated blocks. -/
structure Party (t : Nat) where
  i : Fin g
  b : LeafGroup F (m+1+p)
  ids : b.ids=[i]
  tree : b.tree=F i
  liveND : b.frame.live.Nodup
  range : ∀ x∈b.poses, x∈Z.dedicatedLabels ∨
    (slot F m i∈excluded F m D ∧ x=activeHost p (slot F m i))
  sees : slot F m i∈excluded F m D → activeHost p (slot F m i)∈b.poses
  rich : tall F n i=true →
    n≤10*(b.atTail (activeHost p (slot F m i))).length
  edges : b.old.length≤t
  tips : ∀ y∈Z.dedicatedLabels, 2*(b.atTail y).length≤n

namespace Party
variable (a : Z.Party t)
abbrev center := activeHost p (slot F m a.i)
abbrev seated := slot F m a.i∈excluded F m D
instance : Decidable a.seated := inferInstanceAs (Decidable (_∈excluded F m D))

theorem fringe : a.b.poses⊆Z.fringeLabels := by
  intro x xm
  rcases a.range _ xm with d|⟨u,e⟩
  · exact (Hall.mem_without.mp (Z.donor_sub_outer (Z.dedicated_sub_donors d))).1
  · exact Z.primary_sub_fringe (List.mem_map.mpr ⟨_,u,e.symm⟩)

theorem free (h : ¬a.seated) : a.b.poses⊆Z.dedicatedLabels :=
  fun _ m => (a.range _ m).resolve_right (fun g => h g.1)

theorem regular_empty : headLoss Z.regLabels a.b.poses=0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  exact fun _ m h => Z.reg_off_fringe (of_decide_eq_true h) (a.fringe m)

def seat (spare : Nat) (s : a.seated) : Z.Crown spare where
  guest := a.i
  tree := a.b.tree
  eq := a.tree
  frame := a.b.frame
  liveND := a.liveND
  used := s
  planted := a.sees s
  region := fun _ m => (a.range _ m).elim
    (fun h => .inr (.inl (Z.dedicated_sub_donors h))) (fun h => .inl h.2)
  few := Nat.le_trans (Nat.le_of_eq a.regular_empty) (Nat.zero_le _)
  tails := fun _ m => (a.range _ (a.b.tails_live m)).elim
    (fun h => .inr (Z.dedicated_sub_donors h)) (fun h => .inl h.2)

theorem seat_no_bans (s : a.seated) : (a.seat spare s).bans=[] :=
  List.length_eq_zero_iff.mp a.regular_empty

theorem seat_group (s : a.seated) : (a.seat spare s).group=a.b := by
  cases a with
  | mk i b ids tree liveND range sees rich edges tips =>
    cases b with
    | mk T names exp f =>
      change names=[i] at ids
      subst names
      rfl

theorem untouched {x : Fin (m+1+p)} (no : x∉a.b.poses) :
    debitTargets a.b.old x=[] :=
  a.b.frame.placed.payment_debit_zero _ (fun _ m e => no (List.mem_map.mpr ⟨_,m,e⟩))

theorem cost (x : Fin (m+1+p)) : (debitTargets a.b.old x).length≤t := by
  rw [debitTargets,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) a.edges

theorem pivot_only {x : Fin (m+1)} (xm : x∈excluded F m D) (ne : slot F m a.i≠x) :
    debitTargets a.b.old (activeHost p x)=[] := by
  apply a.untouched
  intro h
  rcases a.range _ h with d|⟨_,e⟩
  · exact Z.dedicated_outside_primary d (List.mem_map.mpr ⟨x,xm,rfl⟩)
  · exact ne (Fin.ext (congrArg (fun z : Fin (m+1+p) => z.val) e.symm))

end Party
end BHPT.SmallCore.Regular.Layout

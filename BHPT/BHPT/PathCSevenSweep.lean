module
public import BHPT.PathCSevenFrozen
public import BHPT.PathCEarlyDeck

@[expose] public section

/-! The C edit invoice is the list of genuine seven-crop endpoints
removed by the same paid C sweep used to construct the launch deck. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep CPrecharge
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

def rowSeven (i : Fin m) (a : CropAddress C) : Bool :=
  (a.1 == i) && (lengthAt a == 7)

def endsList (I : Exterior C b) (a : CropAddress C) : List V :=
  [startAt I a,stopAt I a]

def rawSeven (I : Exterior C b) (i : Fin m) : List V :=
  ((realAddresses C).filter (rowSeven i)).flatMap (endsList I)

def goneSeven (S : Sweep I) (i : Fin m) : List V :=
  (S.before.filter (rowSeven i)).flatMap (endsList I)

private theorem remaining_filter (U : LaunchDeck L S j q g n t) (i : Fin m) :
    ((List.finRange t).map U.eAddr).filter (rowSeven i) =
      (jobsAt U.seven i).map U.eAddr := by
  rw [List.filter_map]
  unfold jobsAt
  apply congrArg (fun p => (List.filter p (List.finRange t)).map U.eAddr)
  funext a
  simp [rowSeven,U.eLength,LaunchDeck.seven]

private theorem short_filter (U : LaunchDeck L S j q g n t) (i : Fin m) :
    ((DPair.addresses j q).map fun z =>
      (⟨U.dOwner z.1,U.dAddr z.1 z.2⟩ : CropAddress C)).filter (rowSeven i) = [] := by
  rw [List.filter_map]
  simp [rowSeven,lengthAt,U.dLength,Function.comp_def]

private theorem long_filter (U : LaunchDeck L S j q g n t) (i : Fin m) :
    ((List.finRange n).map U.fAddr).filter (rowSeven i) = [] := by
  rw [List.filter_map]
  simp [rowSeven,U.fLength,Function.comp_def]

theorem rawSeven_split (U : LaunchDeck L S j q g n t) (i : Fin m) :
    (rawSeven I i).Perm (sevenPins U.seven i ++ goneSeven S i) := by
  have h := (U.cover.filter (rowSeven i)).flatMap_right (endsList I)
  simp only [List.filter_append,short_filter,List.nil_append,long_filter,
    List.append_nil,remaining_filter,List.flatMap_append,List.flatMap_map] at h
  exact (h.symm.trans (List.perm_append_comm (l₁:=goneSeven S i)
    (l₂:=sevenPins U.seven i)))

private theorem row_mem (i : Fin m) {a : CropAddress C}
    (h : rowSeven i a=true) : a.1=i :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

private theorem addresses_simple : (realAddresses C).Nodup := by
  unfold realAddresses List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp (fun h eq => h (by injection eq))
  · apply (List.nodup_finRange _).imp
    intro i k ne x hx y hy Eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst Eq)

private theorem start_eq (a : CropAddress C) :
    startAt I a=OddActual.image I a.1 (a.2,false) := rfl

private theorem stop_eq (a : CropAddress C) :
    stopAt I a=OddActual.image I a.1 (a.2,true) := rfl

private theorem ends_disjoint (a c : CropAddress C) (row : a.1=c.1) (x : V)
    (ha : x∈endsList I a) (hc : x∈endsList I c) : a=c := by
  obtain ⟨i,a⟩ := a
  obtain ⟨k,c⟩ := c
  change i=k at row
  subst k
  simp only [endsList,start_eq,stop_eq,List.mem_cons,List.not_mem_nil,or_false] at ha hc
  rcases ha with ea|ea <;> rcases hc with ec|ec <;>
    exact congrArg (Sigma.mk i) (congrArg Prod.fst
      (OddActual.image_inj I i (ea.symm.trans ec)))

theorem rawSeven_simple (I : Exterior C b) (i : Fin m) : (rawSeven I i).Nodup := by
  unfold rawSeven List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    have ne : startAt I a≠stopAt I a := by
      intro e
      rw [start_eq,stop_eq] at e
      have bad := congrArg Prod.snd (OddActual.image_inj I a.1 e)
      contradiction
    simp [endsList,ne]
  · have h := (addresses_simple (C:=C)).filter (rowSeven i)
    have rowPair := (List.pairwise_filter.mp h)
    apply List.pairwise_filter.mpr
    apply rowPair.imp
    intro a c nde ha hc x hx y hy eq
    subst y
    exact nde ha hc (ends_disjoint a c ((row_mem i ha).trans (row_mem i hc).symm) x hx hy)

/-- The charge-bearing copy is the actual paid addresses, not any
subset independently selected from the old census. -/
theorem sweep_pin_invoice (U : LaunchDeck L S j q g n t) (i : Fin m) :
    SevenPinEdit U.seven (rawSeven I) (goneSeven S) i :=
  ⟨rawSeven_simple I i,rawSeven_split U i⟩

theorem goneSeven_length (S : Sweep I) (i : Fin m) :
    (goneSeven S i).length = 2*(S.before.filter (rowSeven i)).length := by
  unfold goneSeven
  rw [List.length_flatMap]
  simp only [endsList,List.length_cons,List.length_nil,Nat.zero_add, Nat.reduceAdd]
  exact DegreeLedger.sum_map_const _ _

end BHPT.PathCase.StageG.CPanel

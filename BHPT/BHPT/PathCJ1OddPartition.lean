module
public import BHPT.PathCScalarFloors

@[expose] public section

/-! The J1 catalogue for the permutation is fixed after the odd sweep
and before the matched sweep. It uses the original J1 owner roster,
not the finally acquired walks or a later independence hypothesis. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep CPrecharge
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S T : Sweep I}
local notation "V" => Fin (hostOrder b)

def namedJ1 (owner : Fin g→Fin m) (a : CropAddress C) : Bool :=
  (lengthAt a==11) && decide (∃ i,owner i=a.1)

def oddLongPairs (S : Sweep I) (owner : Fin g→Fin m) : List (V×V) :=
  ((realAddresses C).filter fun a=>namedJ1 owner a && decide (a∉S.before)).map (endsAt I)

def oddSpentLong (S : Sweep I) (owner : Fin g→Fin m) : List (V×V) :=
  (S.before.filter (namedJ1 owner)).map (endsAt I)

/-- A literal length-seven matched leg cannot spend an original J1
request. This checks crop identity through the immutable work binding. -/
theorem matched_seven_addresses {W : List (Work S.remainder m)}
    (names : Binding I (S.W++S.liftWorks W))
    (lengths : ∀ J∈W,J.length=7) :
    ∀ x∈(S.liftWorks W).map names.owner,lengthAt x=7 := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have len := names.length a (List.mem_append_right _ ha)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact len.symm.trans (lengths z hz)

private theorem addresses_simple : (realAddresses C).Nodup := by
  unfold realAddresses List.Nodup
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp
      (fun ne eq => ne (eq_of_heq (Sigma.mk.inj (α:=Fin m)
        (β:=fun z => Fin (C z).count) eq).2)))
  · exact (List.nodup_finRange m).imp (fun ne a ha c hc eq => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hc
      exact ne (congrArg Sigma.fst eq))

theorem oddLong_retained (U : LaunchDeck L T j q g n t)
    {W : List (CropAddress C)} (before : T.before=S.before++W)
    (lengths : ∀ a∈W,lengthAt a=7) :
    (oddLongPairs S U.fOwner).Perm (requestsOf U.long) := by
  let p : CropAddress C → Bool := fun a=>namedJ1 U.fOwner a && decide (a∉S.before)
  have z := (U.cover.filter p).map (endsAt I)
  have D : ((DPair.addresses j q).map fun x =>
      (⟨U.dOwner x.1,U.dAddr x.1 x.2⟩ : CropAddress C)).filter p=[] := by
    have h (k : Fin j) : ¬(∃ i,U.fOwner i=U.dOwner k) := fun ⟨i,e⟩=> U.dF k i e.symm
    simp [p,namedJ1,List.filter_map,h,Function.comp_def]
  have E : ((List.finRange t).map U.eAddr).filter p=[] := by
    simp [p,namedJ1,List.filter_map,U.eLength,Function.comp_def]
  have O : T.before.filter p=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha hp
    rw [before] at ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2) ha
    · have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1
      rw [lengths a ha] at h
      contradiction
  have F : ((List.finRange n).map U.fAddr).filter p=(List.finRange n).map U.fAddr := by
    rw [List.filter_map]
    apply congrArg (List.map U.fAddr)
    apply List.filter_eq_self.mpr
    intro a _
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (U.fLength a),decide_eq_true ⟨U.fGuest a,(U.fGuestEq a).symm⟩⟩,?_⟩
    apply decide_eq_true
    intro h
    have nd := (List.nodup_append.mp (U.cover.nodup_iff.mpr (addresses_simple (C:=C)))).2.2
    have paid : U.fAddr a∈T.before := before.symm ▸ List.mem_append_left _ h
    exact nd _ paid _ (List.mem_append_right _
      (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩)) rfl
  simp only [List.filter_append,O,D,E,F,List.nil_append,List.map_map] at z
  exact z.symm

end BHPT.PathCase.StageG.CPanel

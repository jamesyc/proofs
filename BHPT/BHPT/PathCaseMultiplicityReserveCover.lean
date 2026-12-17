module
public import BHPT.PathCaseMultiplicityBackupPlan
public import BHPT.PathCaseMultiplicityDateCover

@[expose] public section

/-! A final backed-up choice has the fixed chronological date of its
own original atom. No date choice depending on earlier uncovered
jobs remains after taking the fixed roster. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary PathCase
variable {v g j : Nat} {S : Fin j→AtomTemplate v g} {M K : Nat} {p q : Rat}
variable {T : List (AtomChoice S)} {U : List (Fin j)} (P : NativeReserveSchedule T U M K p q)

theorem NativeReserveSchedule.purchase_origin (a : Fin j) (B : BackupSnapshot T U M)
    (y : BackupSnapshot T U M×Rat) (hy : y∈P.reserveTrial a B)
    (t : AtomChoice S) (paid : t∈y.1.paid.paid) (new : t∉B.paid.paid) :
    t.1=a ∧ ∃ f,y.1.last=some f ∧ T[f.val]=t := by
  unfold reserveTrial at hy
  split at hy
  · rename_i ha
    split at hy
    · rcases List.mem_singleton.mp hy with rfl
      exact False.elim (new paid)
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp hy
      change t∈_::_ at paid
      have hit := (List.mem_cons.mp paid).resolve_right new
      subst t
      exact ⟨rfl,⟨f.1,rfl,(Classical.choose_spec (_ : ∃ R : AtomRealization (S a),
        T[f.val.val]=⟨a,R⟩ ∧ _)).1⟩⟩
  · rcases List.mem_singleton.mp hy with rfl
    exact False.elim (new paid)

theorem NativeReserveSchedule.slot_from_purchase (a : Fin j) (B : BackupSnapshot T U M)
    (y : BackupSnapshot T U M×Rat) (hy : y∈P.reserveTrial a B)
    (t : AtomChoice S) (paid : t∈y.1.paid.paid) (new : t∉B.paid.paid)
    (z : Fin v) (slot : z∈t.2.slots) : t.1=a ∧ BackupSnapshot.namedSlot a z y.1=true := by
  obtain ⟨owner,f,h,e⟩ := P.purchase_origin a B y hy t paid new
  refine ⟨owner,?_⟩
  unfold BackupSnapshot.namedSlot
  rw [h]
  change decide (freeSlotToken j (S a).guest z ∈ (T[f.val]).2.footprint (T[f.val]).1)=true
  rw [e,←owner]
  exact decide_eq_true (t.2.slot_in_footprint t.1 slot)

theorem NativeReserveSchedule.reserve_trace_paid
    (A : List (Fin j)) (B : BackupSnapshot T U M)
    (h : List (BackupSnapshot T U M)×Rat)
    (hh : h∈histories (A.map P.reserveTrial) B)
    (Z : BackupSnapshot T U M) (last : h.1.getLast?=some Z)
    (t : AtomChoice S) (paid : t∈Z.paid.paid) (new : t∉B.paid.paid)
    (z : Fin v) (slot : z∈t.2.slots) :
    ∃ k,A[k]?=some t.1 ∧ (pairAt h.1 k).any (fun w=>BackupSnapshot.namedSlot t.1 z w.2)=true := by
  induction A generalizing B h Z with
  | nil =>
    have e := List.mem_singleton.mp hh
    have f : B=Z := Option.some.inj (by simpa [e] using last)
    exact False.elim (new (f.symm ▸ paid))
  | cons a A ih =>
    obtain ⟨y,hy,h₁⟩ := List.mem_flatMap.mp hh
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h₁
    have root := histories_root (A.map P.reserveTrial) y.1 w hw
    cases h : w.1 with
    | nil => simp [h] at root
    | cons x L =>
      have e : x=y.1 := Option.some.inj (by simpa [h] using root)
      have tail : w.1.getLast?=some Z := by simpa only [h,List.getLast?_cons_cons] using last
      by_cases mem : t∈y.1.paid.paid
      · obtain ⟨who,read⟩ := P.slot_from_purchase a B y hy t mem new z slot
        refine ⟨0,congrArg some who.symm,?_⟩
        change BackupSnapshot.namedSlot t.1 z x=true
        simpa only [e,who] using read
      · obtain ⟨k,loc,what⟩ := ih y.1 w hw Z tail paid mem
        exact ⟨k+1,loc,by simpa only [h,pairAt,List.getElem?_cons_succ] using what⟩

theorem NativeReserveSchedule.reserve_cover (ask : Fin j→Option (Fin v))
    (h : List (BackupSnapshot T U M)×Rat)
    (hh : h∈histories ((P.steps (fun _=>none)).map BoundedStep.trial) (BackupSnapshot.start T U M))
    (Z : BackupSnapshot T U M) (last : h.1.getLast?=some Z)
    (wanted : ∀ a z,ask a=some z→∃ t∈Z.paid.paid,t.1=a ∧ z∈t.2.slots) :
    passes ((P.steps ask).map BoundedStep.guard) h.1=true := by
  apply (passes_local _ _).mpr
  intro n f hf
  have n' : n<j := by
    have h := (List.getElem?_eq_some_iff.mp hf).1
    simpa [NativeReserveSchedule.steps] using h
  let a : Fin j := ⟨n,n'⟩
  have e : (List.finRange j)[n]?=some a := by simp [List.getElem?_eq_getElem
    (show n<(List.finRange j).length by simpa using n'),a]
  have ff : f=(P.stoppedStep a (ask a)).guard := by
    unfold NativeReserveSchedule.steps at hf
    rw [List.getElem?_map,List.getElem?_map,e] at hf
    exact (Option.some.inj hf).symm
  rw [ff]
  cases request : ask a with
  | none =>
    change (pairAt h.1 n).any (fun _=>true)=true
    have k : passes (((P.steps (fun _=>none)).map BoundedStep.guard)) h.1=true := by
      have all : ∀ (A : List (Fin j)) (B : BackupSnapshot T U M)
          (w : List (BackupSnapshot T U M)×Rat),w∈histories (A.map P.reserveTrial) B→
          passes (A.map (fun _ _ _=>true)) w.1=true := by
        intro A
        induction A with
        | nil => simp [passes]
        | cons a A ih =>
          intro B w mem
          obtain ⟨y,hy,g⟩ := List.mem_flatMap.mp mem
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp g
          have root := histories_root (A.map P.reserveTrial) y.1 x hx
          change passes ((fun _ _=>true)::(A.map (fun _ _ _=>true))) (B::x.1)=true
          rw [passes_step B y.1 x.1 root,Bool.true_and]
          exact ih y.1 x hx
      have hx := hh
      rw [P.same_trial_steps] at hx
      simpa only [NativeReserveSchedule.steps,List.map_map,Function.comp_def,NativeReserveSchedule.stoppedStep] using
        all (List.finRange j) (BackupSnapshot.start T U M) h hx
    have hh' := (passes_local _ _).mp k n (P.stoppedStep a none).guard
    apply hh'
    rw [NativeReserveSchedule.steps,List.getElem?_map,List.getElem?_map,e]
    rfl
  | some z =>
    obtain ⟨t,ht,owner,slot⟩ := wanted a z request
    rw [P.same_trial_steps] at hh
    obtain ⟨k,kid,found⟩ := P.reserve_trace_paid (List.finRange j) _ h hh Z last t ht
      (fun e=>nomatch e) z slot
    rw [owner] at kid found
    have k' : k<(List.finRange j).length := (List.getElem?_eq_some_iff.mp kid).1
    have ka : k=n := by
      rw [List.getElem?_eq_getElem k',List.getElem_finRange] at kid
      exact congrArg Fin.val (Option.some.inj kid)
    change (pairAt h.1 n).any (fun w=>(P.stoppedStep a (some z)).guard w.1 w.2)=true
    rw [←ka]
    exact found

end BHPT.AtomPrep

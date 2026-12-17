module
public import BHPT.PathCaseMultiplicityNativeBackup
public import BHPT.PathCaseMultiplicityChain

@[expose] public section

/-! A real reserve purchase as a normalized transition. The successor
is the original BackupLedger update, retaining the table index of the
actual accepted purchase. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g} {U : List (Fin j)} {M : Nat}

structure BackupSnapshot (T : List (AtomChoice S)) (U : List (Fin j)) (M : Nat) where
  done : List (Fin j)
  paid : BackupLedger S M done
  distinct : done.Nodup
  allowed : done⊆U
  fromTable : paid.paid⊆T
  last : Option (Fin T.length)

def BackupSnapshot.start (T : List (AtomChoice S)) (U : List (Fin j)) (M : Nat) :
    BackupSnapshot T U M :=
  ⟨[],BackupLedger.empty S M,(by simp),(fun _ h=>nomatch h),(fun _ h=>nomatch h),none⟩

namespace BackupSnapshot
variable {T : List (AtomChoice S)} (B : BackupSnapshot T U M)

def buy (a : Fin j) (ha : a∈U) (new : a∉B.done) (f : Fin T.length)
    (R : AtomRealization (S a)) (e : T[f.val]=⟨a,R⟩)
    (free : ∀ q∈R.footprint a,q∉backupBarrier B.paid.paid a M) :
    BackupSnapshot T U M where
  done := a::B.done
  paid := B.paid.purchase a R free
  distinct := List.nodup_cons.mpr ⟨new,B.distinct⟩
  allowed := fun _ h=>(List.mem_cons.mp h).elim (fun k=>k.symm ▸ ha) (fun q=>B.allowed q)
  fromTable := fun _ h=>(List.mem_cons.mp h).elim
    (fun k=>k.symm ▸ e ▸ List.getElem_mem f.isLt) (fun q=>B.fromTable q)
  last := some f

variable (a : Fin j) (ha : a∈U) (new : a∉B.done)
variable (A : List (Fin T.length))
    (buyable : ∀ f∈A,∃ R : AtomRealization (S a),T[f.val]=⟨a,R⟩ ∧
      ∀ q∈R.footprint a,q∉backupBarrier B.paid.paid a M)

noncomputable def next (f : {f // f∈A}) : BackupSnapshot T U M :=
  B.buy a ha new f.1 (Classical.choose (buyable f.1 f.2))
    (Classical.choose_spec (buyable f.1 f.2)).1
    (Classical.choose_spec (buyable f.1 f.2)).2

noncomputable def trial (w : Fin T.length→Rat) : List (BackupSnapshot T U M×Rat) :=
  A.attach.map (fun f=>(B.next a ha new A buyable f,w f.1))

theorem trial_weight_total (w : Fin T.length→Rat) :
    ((B.trial a ha new A buyable w).map Prod.snd).sum=(A.map w).sum := by
  simp [trial,List.map_map,Function.comp_def]

theorem trial_weight_nonneg (w : Fin T.length→Rat)
    (p : ∀ f∈A,0≤w f) (h : BackupSnapshot T U M×Rat)
    (hh : h∈B.trial a ha new A buyable w) : 0≤h.2 := by
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hh
  exact p f.1 f.2

noncomputable def namedSlot (a : Fin j) (z : Fin v) (B : BackupSnapshot T U M) : Bool :=
  match B.last with
  | none => false
  | some f=>decide (freeSlotToken j (S a).guest z∈(atomChoiceHypergraph T).support f)

theorem trial_weight_named_slot (w : Fin T.length→Rat) (z : Fin v) :
    ((B.trial a ha new A buyable w).map (fun h=>if namedSlot a z h.1 then h.2 else 0)).sum=
      backupResourceLoad (atomChoiceHypergraph T) A w (freeSlotToken j (S a).guest z) := by
  unfold backupResourceLoad
  simp [trial,List.map_map,Function.comp_def,namedSlot,next,buy]

end BackupSnapshot
end BHPT.AtomPrep

module
public import BHPT.PhysicalPrimaryColor

@[expose] public section

/-! Every primary with a non-empty boundary belongs to an actual new
anchor, an original hub tip, or one of the skeleton roles already
charged by the exceptional-primary invoice. This classification does
not replace the atom ownership after the crop. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor Decomp
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) (X : U.Scaffold v) (z : Fin v)
    {L : Fin g→Nat} (cost : D.Costed w v L)
    (sk : ∀ i,(D i).skeleton=(U i).skeleton)
    (old : ∀ i,(D i).old=(U i).old)

include cost sk old in
theorem primary_cover {a : Fin D.jobs.length} (p : 0<(D.job a).2.fixed.length) :
    R.NewPrimary a ∨ (∃ h,R.Held X a h) ∨ R.ExceptionalPrimary a := by
  let i := (D.job a).1
  let x := (D.job a).2.fixed.get ⟨_,(R.origin a).index p⟩
  have pin : R.Primary a x := ⟨_,rfl⟩
  have hit : x∈R.roster i .primary [] a := by
    rw [R.roster_here]
    exact (R.primary_iff a x).mpr pin
  obtain ⟨scope,away⟩ := cost.active i _ (D.job_mem a) x (List.get_mem ..)
  rcases List.mem_append.mp scope with here|fresh
  · have m := (old i) ▸ here
    rcases List.mem_append.mp (show x∈(U i).old from m) with s|t
    · have ok : x∈(D i).skeleton := (sk i).symm ▸ s
      exact .inr (.inr ⟨x,pin,List.mem_append_left _ (List.mem_filter.mpr ⟨ok,decide_eq_true away⟩)⟩)
    obtain ⟨h,_,atPin⟩ := List.mem_flatMap.mp t
    have e := X.pin_site_inv atPin
    refine .inr (.inl ⟨X.hostHub (X.hubOf atPin),X.pinIndex atPin,?_,?_⟩)
    · rw [e]
    · rw [e]; exact hit
  exact .inl ⟨x,hit,fresh⟩

open scoped Classical in
include cost z in
theorem primary_bound_guest (i : Fin g) :
    w*((D.atGuest i).filter (fun a=>decide (R.ExceptionalPrimary a))).length≤v := by
  classical
  let f (i : Fin g) (_ : Fin (F i).order) := z
  let t := R.table f (fun _ _=>true) (fun _=>true)
  have pos (a : Fin D.jobs.length) : 1≤(t a).rowWeight := by
    have cnt := DegreeLedger.sum_map_le (List.finRange (t a).free) (fun _ => 1)
      (t a).siteWeight (fun _ _ => Nat.le_add_right 1 _)
    rw [DegreeLedger.sum_map_const,Nat.one_mul,List.length_finRange] at cnt
    exact Nat.le_trans (R.free_pos f (fun _ _=>true) (fun _=>true) a) cnt
  have q := R.primary_charge f (fun _ _=>true) (fun _=>true) cost i
  have x := cost.primary i
  have h := Nat.mul_le_mul_left w q
  rw [show w*(5*K*(D i).exceptionalCharge)=5*(w*(K*(D i).exceptionalCharge)) by ac_rfl] at h
  rw [Nat.mul_assoc] at x
  apply Nat.le_trans _ (Nat.le_trans h (by omega))
  apply Nat.mul_le_mul_left
  rw [atGuest,vertices,List.filter_filter]
  generalize r : List.finRange D.jobs.length = l
  clear r
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    by_cases m : D.here i a ∧ R.ExceptionalPrimary a
    · rw [ite_eq_left m]
      have p := pos a
      simp only [m.1,m.2,decide_true,Bool.and_self,ite_true,List.length_cons]
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add p ih)
    rw [ite_eq_right m]
    have e : ¬ (R.ExceptionalPrimary a ∧ D.here i a) := fun p=>m ⟨p.2,p.1⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,e,ite_false,Nat.zero_add]
    exact ih

open scoped Classical in
include cost z in
theorem primary_outstanding (w0 : 0<w) :
    ((List.finRange D.jobs.length).map fun a=>if R.ExceptionalPrimary a then (2:Rat) else 0).sum≤
       (g:Rat)*(2*(v:Rat)/(w:Rat)) := by
  classical
  rw [←BulkBoard.all_guests]
  conv => rhs; rw [←show (List.finRange g).length=g from List.length_finRange]
  conv => rhs; rw [←rat_sum_const]
  apply rat_sum_map_le
  intro i _
  have a := Rat.natCast_le_natCast.mpr (R.primary_bound_guest z cost i)
  rw [Rat.natCast_mul] at a
  rw [show (fun a=>if R.ExceptionalPrimary a then (2:Rat) else 0)=
    (fun a=>if decide (R.ExceptionalPrimary a) then (2:Rat) else 0) by simp,
    ←sum_filter_as_ite,rat_sum_const]
  have p := Rat.natCast_pos.mpr w0
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  grind only

include cost in
open scoped Classical in
theorem raw_ledger (p : Rat) (sound : D.Sound) :
    R.rawPrimary p=((List.finRange D.jobs.length).map fun a=>
      if R.NewPrimary a then p else 0).sum := by
  classical
  rw [rawPrimary,←BulkBoard.all_guests]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [R.source_count cost sound,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  split
  · exact Rat.mul_one _
  exact Rat.mul_zero _

end BHPT.AtomPrep.AtomDecomposition.Expansion

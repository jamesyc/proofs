module
public import BHPT.SmallCoreSelectedJointBalance
public import BHPT.SmallCoreExceptionalLightDateStock
public import BHPT.SmallCoreExceptionalLightFamilyEntries
public import BHPT.SmallCoreExceptionalLightEndgame

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light HeavyDateRoster
variable {m t g : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {fam : Family t} (jobs₀ : ∀ i,Z.HeavyDatedJob (fam i))
variable (Q W : List (Fin (m+1+p))) (cap s r : Nat)

theorem LightRun.jump_cap {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (run : Z.LightRun jobs₀ Q W I S U)
    (limit : Nat) (top : ∀ i∈I,∀ u∈(jobs₀ i).originalSelected,tipCount (fam i) u≤limit)
    (a : LightMark t (m+1+p)) (am : a∈U.paidMarks) :
    a∈S.paidMarks ∨ (∀ x,LightMark.single x a≤limit) ∧ ∀ x y,LightMark.pair x y a≤limit := by
  induction run with
  | done => exact .inl am
  | @step i I S U qBan wBan C B rest ih =>
    rcases ih (fun j jm=>top j (List.mem_cons_of_mem _ jm)) am with old|bound
    · rcases List.mem_append.mp old with prev|fresh
      · exact .inl prev
      obtain ⟨e,em,rfl⟩ := List.mem_map.mp fresh
      have b := B.original_jump_range Z limit (top i List.mem_cons_self) e em
      refine .inr ⟨fun x=>?_,b.2⟩
      change (if e.label=x then e.weight else 0)≤limit
      split
      · exact b.1
      · exact Nat.zero_le _
    exact .inr bound

variable (valid : List (Fin t)→Z.LightWorld (t:=t)→Prop)
variable (offer : ∀ i I (S : Z.LightWorld (t:=t)),valid (i::I) S→¬S.alert Z Q cap→
  ∃ wBan,∃ C : HeavyDatedJob.LightChoice Z (jobs₀ i) S.history Q W [] wBan,
    ∀ B : C.Payment,valid I (S.advance Z jobs₀ i B))

theorem light_fit_all (I : List (Fin t)) (S : Z.LightWorld (t:=t)) (ready : valid I S)
    (s0 : 0<s) (r0 : 0<r) (top : ∀ i∈I,∀ u∈(jobs₀ i).originalSelected,tipCount (fam i) u≤s/r)
    (empty : S.paidMarks=[])
    (tr : List (Fin (m+1+p))) (es : List (Option (LightMark t (m+1+p))))
    (A : Z.LightOutcome jobs₀ Q W cap valid I S)
    (seen : (Z.light_program jobs₀ Q W cap valid offer I S ready).read tr=some (es,A))
    (e) (em : e∈es) (a) (ea : e=some a) :
    (∀ x,charge s (LightMark.single x a)≤1/(11000*(r:Rat))) ∧
    ∀ x y,charge s (LightMark.pair x y a)≤1/(11000*(r:Rat)) := by
  have sub : ∀ i∈A.done,i∈I := fun i hi=>A.all ▸ List.mem_append_left _ hi
  have member : a∈A.last.paidMarks := by
    rw [(Z.light_program_reads jobs₀ Q W cap valid offer I S ready tr es A seen).2]
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨e,em,ea⟩)
  have b := A.exact.jump_cap Z jobs₀ Q W (s/r) (fun i im=>top i (sub i im)) a member
  have z := b.resolve_left (by simp [empty])
  exact ⟨fun x=>(light_charge_jump s0 r0 ((Nat.le_div_iff_mul_le r0).mp (z.1 x))).2,
    fun x y=>(light_charge_jump s0 r0 ((Nat.le_div_iff_mul_le r0).mp (z.2 x y))).2⟩

namespace SelectedInputFamily
variable (A : Z.NativeAuxTape) (V : Z.SelectedInputFamily A)

theorem light_limit {r : Nat} (r0 : 0<r) (lo : r^100≤A.U.length)
    (paint : (i : Fin A.U.length)→Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3)
    (i) (im : i∈V.lightIds Z A) (u) (um : u∈(jobs Z (V.roster Z A paint) (cells Z A) i).originalSelected) :
    tipCount (Z.exceptionalFamily (A.U.get i)) u≤A.U.length/r := by
  apply (Nat.le_div_iff_mul_le r0).mpr
  apply light_integral_ceiling lo
  rw [V.exactClass i u (List.mem_append_left _ ((V.row i).date.sampled_todo.mem_iff.mp um))]
  simpa using (List.mem_filter.mp im).2

end SelectedInputFamily
end BHPT.SmallCore.Regular.Layout

module
public import BHPT.SmallCoreExceptionalLightSingleRun

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light BlockEligibility.Weighted
open HeavyDatedJob.LightChoice.Payment
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {fam : Family t} (jobs : ∀ i,Z.HeavyDatedJob (fam i))
    (Q W : List (Fin (m+1+p))) (s r : Nat)

theorem LightRun.single_menu_fits {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
    (A : Z.LightRun jobs Q W I S U) (s0 : 0<s) (r0 : 0<r)
    (top : ∀ i∈I,∀ u∈(jobs i).originalSelected,tipCount (fam i) u≤s/r) (x : Fin (m+1+p)) :
    ∀ e∈A.paidEntries Z jobs Q W,∀ a : {a // a∈(e : Tape.Entry _ _).keys},
      ∀ v,e.event a=some v→charge s (LightMark.single x v)≤1/(11000*(r:Rat)) := by
  induction A with
  | done => simp [LightRun.paidEntries]
  | @step i I S U qBan wBan C B rest ih =>
    intro e em a v eq
    rw [LightRun.paidEntries] at em
    rcases List.mem_append.mp em with head|tail
    · obtain ⟨src,mem,ids⟩ := List.mem_map.mp head
      subst e
      change some (LightMark.fromDate i (src.event a))=some v at eq
      obtain rfl := Option.some.inj eq
      let J := jobs i
      have nd := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
      obtain ⟨⟨N⟩,u,um,uu⟩ := CoreRun.entered_original C.walk J.originalSelected J.originalAux
        Q qBan J.cell (333*Q.length/1000) C.exactCells C.localStock (List.nodup_append.mp nd).2.1
        B.original.draws B.original.events B.original.last B.original.read src mem
      have h : N.source=u := (congrArg NamedEvent.source (N.row a)).symm.trans (uu a)
      have weight : (src.event a).weight=tipCount (fam i) u := by rw [N.row a,h]
      have cap : LightMark.single x (LightMark.fromDate i (src.event a))≤s/r := by
        change (if (src.event a).label=x then (src.event a).weight else 0)≤s/r
        split
        · rw [weight]
          exact top i List.mem_cons_self _ (J.selectedExact ▸ um)
        · exact Nat.zero_le _
      exact (light_charge_jump s0 r0 ((Nat.le_div_iff_mul_le r0).mp cap)).2
    · exact ih (fun i im=>top i (List.mem_cons_of_mem _ im)) e tail a v eq

private theorem normalize_single_rows {t w s : Nat} {B : Rat}
    (L : List (Tape.Entry (Option (LightMark t w)) w)) (s0 : 0<s) (x : Fin w)
    (fit : ∀ e∈L,∀ a : {a // a∈(e : Tape.Entry _ _).keys},∀ v,e.event a=some v→charge s (LightMark.single x v)≤B) :
    rowMass L (fun e=>e.center (readLight s B (LightMark.single x)))*(11000*(s:Rat))=
      rowMass L (fun e=>e.center (fun v=>((v.map (LightMark.single x)).getD 0:Rat))) := by
  let f := fun v : Option (LightMark t w)=>((v.map (LightMark.single x)).getD 0:Rat)
  let N := 11000*(s:Rat)
  have pos : 0<N := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr s0)
  have each (e) (em : e∈L) : e.center (readLight s B (LightMark.single x))=N⁻¹*e.center f := by
    change (uniform e.positive).average _=N⁻¹*(uniform e.positive).average _
    rw [←Law.average_scale]
    apply Law.average_eq
    intro a
    cases h : e.event a with
    | none => simp [readLight,f]
    | some v =>
      change min B (charge s (LightMark.single x v))=N⁻¹*(LightMark.single x v:Rat)
      have b := fit e em a v h
      have eq : min B (charge s (LightMark.single x v))=charge s (LightMark.single x v) := by
        rw [Rat.min_def]
        split
        · exact Rat.le_antisymm (by assumption) b
        · rfl
      rw [eq]
      exact Rat.mul_comm _ _
  rw [rowMass_congr L _ _ each,rowMass_scale,Rat.mul_comm N⁻¹,←Rat.div_def,
    Rat.div_mul_cancel (Rat.ne_of_gt pos)]

variable (valid : List (Fin t)→Z.LightWorld (t:=t)→Prop)
variable (offer : ∀ i I (S : Z.LightWorld (t:=t)),valid (i::I) S→¬S.alert Z Q (10200*s)→
  ∃ wBan,∃ C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W [] wBan,
    ∀ B : C.Payment,valid I (S.advance Z jobs i B))

theorem measured_light_single_mean
    (I : List (Fin t)) (S : Z.LightWorld (t:=t)) (ready : valid I S)
    (s0 : 0<s) (r0 : 0<r)
    (top : ∀ i∈I,∀ u∈(jobs i).originalSelected,tipCount (fam i) u≤s/r)
    (x : Fin (m+1+p)) (below : Bool) {B : Rat}
    (bEq : B=1/(11000*(r:Rat))) (B0 : 0≤B)
    (tr : List (Fin (m+1+p))) (es : List (Option (LightMark t (m+1+p))))
    (A : Z.LightOutcome jobs Q W (10200*s) valid I S) :
    let T := Z.light_program jobs Q W (10200*s) valid offer I S ready
    T.run.Reached tr→T.read tr=some (es,A)→
    ((T.score (lightTest s B B0 (LightMark.single x) below).val
      (lightTest s B B0 (LightMark.single x) below).box).observed tr).2 *
      (11000*(s:Rat))=A.exact.singleMean Z jobs x := by
  intro T reached read
  obtain ⟨zeros,entry,inactive⟩ := Z.light_program_entered jobs Q W (10200*s) valid offer I S ready tr es A read
  have sub : A.done⊆I := fun _ h=>A.all ▸ List.mem_append_left _ h
  have range := A.exact.single_menu_fits Z jobs Q W s r s0 r0 (fun i im=>top i (sub im)) x
  let g := fun v : Option (LightMark t (m+1+p))=>readLight s B (LightMark.single x) v
  have zero : rowMass zeros (fun e=>e.center g)=0 := by
    apply Eq.trans (b:=rowMass zeros (fun _=>0))
    · apply rowMass_congr
      intro e em
      change (uniform e.positive).average (fun a=>g (e.event a))=0
      rw [←Law.average_const (uniform e.positive) 0]
      exact Law.average_eq _ _ _ (fun a=>by rw [inactive e em a];rfl)
    · rw [rowMass_const,Rat.zero_mul]
  change ((T.score _ _).observed tr).2*_ = _
  rw [T.entry_means _ _ tr reached,entry]
  change rowMass (A.exact.paidEntries Z jobs Q W++zeros) (fun e=>e.center g)*_ = _
  have split : rowMass (A.exact.paidEntries Z jobs Q W++zeros) (fun e=>e.center g)=
      rowMass (A.exact.paidEntries Z jobs Q W) (fun e=>e.center g)+rowMass zeros (fun e=>e.center g) := by
    simp only [rowMass,List.map_append,List.sum_append]
  rw [split,zero,Rat.add_zero]
  exact normalize_single_rows _ s0 x (fun e em a v h=> bEq.symm ▸ range e em a v h)

end BHPT.SmallCore.Regular.Layout

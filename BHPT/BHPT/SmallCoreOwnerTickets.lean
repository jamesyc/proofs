module
public import BHPT.SmallCoreOwnerThreshold
public import BHPT.SmallCoreExceptionalSerial

@[expose] public section

/-! Retaining original sites, rather than just their host occupancy,
connects the initial diffuse owner stocks with exact leaf tickets. -/
namespace BHPT.SmallCore.BlockEligibility
variable {F : Family b}

def State.KeepsOriginal (S T : State F) : Prop :=
  ∀ i u,u∈S.live i→u∈T.live i ∧ (T.placement i).image u=(S.placement i).image u

theorem State.KeepsOriginal.refl (S : State F) : S.KeepsOriginal S :=
  fun _ _ h => ⟨h,rfl⟩

theorem State.KeepsOriginal.trans {S T U : State F}
    (a : S.KeepsOriginal T) (c : T.KeepsOriginal U) : S.KeepsOriginal U := by
  intro i u h
  obtain ⟨p,e⟩ := a i u h
  obtain ⟨q,f⟩ := c i u p
  exact ⟨q,f.trans e⟩

theorem State.StepRecord.keepsOriginal {S : State F} {i : Fin b} {u : Fin (F i).order}
    {a : Fin b} (R : S.StepRecord i u a) : S.KeepsOriginal R.next := by
  intro j v live
  refine ⟨?_,R.oldImages j v live⟩
  by_cases equal : j=i
  · subst j
    rw [R.liveHere]
    exact List.mem_cons_of_mem _ live
  · rwa [R.liveAway j equal]

namespace Chronology.Trace
variable {r p : Nat} {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {start finish : Ledger F r} {L : List (Task F p r)} {tr : List (Fin b)}

theorem keeps_original (T : Trace P mode start L tr finish) :
    start.block.KeepsOriginal finish.block := by
  induction T with
  | done S => exact State.KeepsOriginal.refl S.block
  | step S t L pay a tr finish tail ih =>
    exact (one P mode S t pay a).recorded.keepsOriginal.trans ih

theorem no_seed_task (T : Trace P mode start L tr finish) :
    ∀ t∈L,t.original∉start.block.live t.read.guest := by
  induction T with
  | done => simp
  | step S t L pay a tr finish tail ih =>
    intro k km live
    rcases List.mem_cons.mp km with rfl | inL
    · exact pay.1 live
    · exact ih k inL (((one P mode S t pay a).recorded.keepsOriginal _ _ live).1)

end Chronology.Trace

namespace Weighted.Hybrid.Walk
open Chronology (Ledger Task)
variable {r p : Nat} {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {start : Ledger F r} {stop : Ledger F r→Bool} {a : Fin b}
variable {policy : Policy P mode F r} {L : List (Task F p r)} {R : Run b L.length}

theorem keeps_original (D : Walk P mode a stop policy start L R) (tr : List (Fin b))
    (live : R.Reached tr) : start.block.KeepsOriginal (D.realized tr).block := by
  induction D generalizing tr with
  | finish | frozen => exact State.KeepsOriginal.refl _
  | move S t L alive okay row sound branches rest ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [realized,dite_eq_left x.property]
      exact (Chronology.one P mode S t okay (row.lift x)).recorded.keepsOriginal.trans (ih x tr went)

theorem no_seed_entered (D : Walk P mode a stop policy start L R) (tr : List (Fin b))
    (live : R.Reached tr) : ∀ v∈D.entered tr,
      v.base.task.original∉start.block.live v.base.task.read.guest := by
  induction D generalizing tr with
  | finish | frozen => simp [entered]
  | move S t L alive okay row sound branches rest ih =>
    cases live with
    | @step _ _ _ _ _ x tr went =>
      simp only [entered,dite_eq_left x.property,List.mem_cons]
      intro v inV pre
      rcases inV with rfl | back
      · exact okay.1 pre
      · exact ih x tr went v back
          (((Chronology.one P mode S t okay (row.lift x)).recorded.keepsOriginal _ _ pre).1)

end Weighted.Hybrid.Walk
end BHPT.SmallCore.BlockEligibility

namespace BHPT.SmallCore.DiffuseOwner.Prepared
open BlockEligibility SampleFactorial.Tickets
variable {F : Family b} {t ρ : Rat} (C : Prepared F t ρ)

theorem actual_owner_ticket_stock (S : State F) (kept : C.initial.KeepsOriginal S)
    (root : (i : Fin b)→Fin (F i).order) (anchor : ∀ i,root i∈S.live i)
    (branch : ∀ i x,2≤(F i).graph.degree x→x∈S.live i)
    (onlyCore : ∀ i x,x∈S.live i→2≤(F i).graph.degree x)
    (R : Internal.TicketRows (MultiLeaf.copies (S.toFrames root anchor branch)))
    (kind : ∀ e,((MultiLeaf.copies (S.toFrames root anchor branch)).left e)∈C.labels.all→
      R.ordinary e=false)
    (unpaid : ∀ e,(parentOf (S.toFrames root anchor branch) e).2∈
      C.initial.live (parentOf (S.toFrames root anchor branch) e).1→R.sample e=false)
    (i x : Fin b) (owns : i∈C.owners x) :
    C.threshold≤(R.candidates x i [] false).length := by
  let P := S.toFrames root anchor branch
  obtain ⟨u,start,there,room⟩ := C.original_owner_site i x owns
  obtain ⟨live,equality⟩ := kept i u start
  let L := bucket (S.pending i) (P i).parent u
  have old : L.Perm (withheldLeaves (F i).graph u) :=
    native_tip_exact S root anchor branch onlyCore i u
  have cap : C.threshold≤L.length := by rwa [old.length_eq]
  have nd : L.Nodup := (P i).pendingND.filter _
  let ids (z : {z // z∈L}) : Copy P := MultiLeaf.identify P (List.mem_filter.mp z.property).1
  have identified (z : {z // z∈L}) : MultiLeaf.atCopy P (ids z)=⟨i,z.val⟩ :=
    MultiLeaf.identify_site P (List.mem_filter.mp z.property).1
  have inj {z w : {z // z∈L}} (eq : ids z=ids w) : z=w := by
    have m := (identified z).symm.trans ((congrArg (MultiLeaf.atCopy P) eq).trans (identified w))
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj m).2)
  have attN : L.attach.Nodup := by
    have keep : (L.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact List.Pairwise.of_map Subtype.val (fun _ _ no eq => no (congrArg Subtype.val eq)) keep
  have unique : (L.attach.map ids).Nodup :=
    List.Pairwise.map _ (fun _ _ no eq => no (inj eq)) attN
  have subset : L.attach.map ids ⊆ R.candidates x i [] false := by
    intro e em
    obtain ⟨z,zm,rfl⟩ := List.mem_map.mp em
    have h : (P i).parent z.val=u := of_decide_eq_true (List.mem_filter.mp z.property).2
    have parent : parentOf P (ids z)=⟨i,u⟩ := by
      unfold parentOf
      rw [identified z]
      change (⟨i,(P i).parent z.val⟩ : SmallCore.Site F)=_
      rw [h]
    have inParent := (at_parent_iff P).mpr parent
    have edges := ticket_parent_names P inParent
    have tail : (MultiLeaf.copies P).right (ids z)=x := edges.2.trans (equality.trans there)
    have ownAll : i∈C.labels.all := C.labels.roster_all C.design owns
    apply (R.candidates_iff x i [] false (ids z)).mpr
    refine ⟨tail,edges.1,List.not_mem_nil,kind _ (edges.1.symm ▸ ownAll),unpaid _ ?_⟩
    rw [parent]
    exact start
  have bound := unique.length_le_of_subset subset
  rw [List.length_map,List.length_attach] at bound
  exact Nat.le_trans cap bound

end BHPT.SmallCore.DiffuseOwner.Prepared

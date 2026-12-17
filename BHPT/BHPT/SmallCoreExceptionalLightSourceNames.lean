module
public import BHPT.SmallCoreExceptionalLightOmission
public import BHPT.SmallCoreExceptionalHeavyMissSum

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open SafePairs Assisted DiffuseOwner
variable {T : Tree} {w : Nat}

def Tape.Entry.originalName (e : Tape.Entry (NamedEvent T w) w) : Fin T.order :=
  (e.event ⟨e.keys.head (List.ne_nil_of_length_pos e.positive),List.head_mem _⟩).source

theorem Tape.Linked.map_same {Evt : Type} {k : Nat} {L : List (Tape.Entry Evt k)} {E : List Evt}
    (A : Tape.Linked L E) {α : Type} (f : Tape.Entry Evt k→α) (g : Evt→α)
    (read : ∀ e∈L,∀ x : {x // x∈(e : Tape.Entry Evt k).keys},f e=g (e.event x)) : L.map f=E.map g := by
  induction A with
  | nil => rfl
  | @cons e a E B key rest ih =>
    obtain ⟨r,facts⟩ := key
    have main := read e List.mem_cons_self r
    rw [facts] at main
    simp only [List.map_cons,main,ih (fun p h x=>read p (List.mem_cons_of_mem _ h) x)]

end BHPT.SmallCore.ExceptionalSelected.Light

namespace BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))}
  {Q W qBan wBan : List (Fin (m+1+p))}
  {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (B : C.Payment)

noncomputable abbrev originalEntries := C.rawTape.entries B.original.draws

theorem entered_selected :
    ((B.originalEntries Z).map Tape.Entry.originalName).Perm J.originalSelected := by
  have A := C.rawTape.entered_and_paid B.original.draws B.original.events B.original.last B.original.read
  have nd := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have entries := CoreRun.entered_original C.walk J.originalSelected J.originalAux Q qBan J.cell
    (333*Q.length/1000) C.exactCells C.localStock (List.nodup_append.mp nd).2.1
    B.original.draws B.original.events B.original.last B.original.read
  have eq := A.map_same Tape.Entry.originalName NamedEvent.source (fun e em a=>by
    obtain ⟨_,s,_,same⟩ := entries e em
    exact (same _).trans (same a).symm)
  rw [eq]
  exact List.Perm.of_eq ((CoreRun.lightTape_centers J.originalSelected J.originalAux C.walk
    B.original.draws B.original.events B.original.last B.original.read).1.trans J.selectedExact)

theorem entered_single (e : Tape.Entry (NamedEvent T (m+1+p)) (m+1+p))
    (em : e∈B.originalEntries Z) (x : Fin (m+1+p)) :
    e.center (fun z=>(if z.label=x then z.weight else 0:Nat))=
      if x∈e.keys then (tipCount T e.originalName:Rat)/(e.keys.length:Rat) else 0 := by
  have nd := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  obtain ⟨⟨S⟩,_,_,_⟩ := CoreRun.entered_original C.walk J.originalSelected J.originalAux
    Q qBan J.cell (333*Q.length/1000) C.exactCells C.localStock (List.nodup_append.mp nd).2.1
    B.original.draws B.original.events B.original.last B.original.read e em
  have h : e.originalName=S.source := congrArg NamedEvent.source (S.row _)
  rw [h]
  exact S.load_center x

theorem entered_cell (e : Tape.Entry (NamedEvent T (m+1+p)) (m+1+p))
    (em : e∈B.originalEntries Z) :
    e.keys⊆J.cell e.originalName ∧ 333*Q.length/1000≤e.keys.length := by
  have nd := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  obtain ⟨⟨S⟩,_,_,_⟩ := CoreRun.entered_original C.walk J.originalSelected J.originalAux
    Q qBan J.cell (333*Q.length/1000) C.exactCells C.localStock (List.nodup_append.mp nd).2.1
    B.original.draws B.original.events B.original.last B.original.read e em
  have h : e.originalName=S.source := congrArg NamedEvent.source (S.row _)
  rw [h]
  refine ⟨?_,S.enough⟩
  intro x xh
  have good : x∈(centerChoices S.placed S.source Q qBan).filter (fun y=>decide (y∈J.cell S.source)) := S.menu ▸ xh
  exact of_decide_eq_true (List.mem_filter.mp good).2

noncomputable def missedSources (x : Fin (m+1+p)) : List (Fin T.order) := by
  classical
  exact ((B.originalEntries Z).filter (fun e=>decide (x∈J.cell e.originalName ∧ x∉e.keys))).map
    Tape.Entry.originalName

theorem missedSources_sub (x : Fin (m+1+p)) : B.missedSources Z x ⊆ J.originalSelected :=
  fun _ h=>(B.entered_selected Z).mem_iff.mp (List.Sublist.subset ((List.filter_sublist).map _) h)

theorem missedSources_nd (x : Fin (m+1+p)) : (B.missedSources Z x).Nodup :=
  ((B.entered_selected Z).nodup_iff.mpr ((List.nodup_append.mp J.marked).1)).sublist ((List.filter_sublist).map _)

end BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment

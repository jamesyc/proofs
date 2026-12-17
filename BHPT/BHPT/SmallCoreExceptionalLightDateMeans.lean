module
public import BHPT.SmallCoreExceptionalLightEntryJoin
public import BHPT.SmallCoreExceptionalLightCompletion

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light.Tape.Linked
open SafePairs
variable {Event : Type} {w : Nat} {entries : List (Entry Event w)} {es : List Event}

theorem mem_event (A : Linked entries es) (v : Event) (h : v∈es) :
    ∃ e∈entries,∃ x : {x // x∈(e : Entry Event w).keys},e.event x=v := by
  induction A with
  | nil => contradiction
  | @cons e a E B key rest ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨e,List.mem_cons_self,key⟩
    · obtain ⟨e,em,hit⟩ := ih h
      exact ⟨e,List.mem_cons_of_mem _ em,hit⟩

theorem sum_le (A : Linked entries es) (f : Entry Event w→Rat) (g : Event→Rat)
    (point : ∀ e∈entries,∀ a : {a // a∈(e : Entry Event w).keys},f e≤g (e.event a)) :
    rowMass entries f≤rowMass es g := by
  induction A with
  | nil => exact Rat.le_refl
  | @cons e a E B key rest ih =>
    obtain ⟨r,read⟩ := key
    have main := point e List.mem_cons_self r
    rw [read] at main
    change f e+rowMass E f≤g a+rowMass B g
    have tail := ih (fun v h k=>point v (List.mem_cons_of_mem _ h) k)
    grind

end BHPT.SmallCore.ExceptionalSelected.Light.Tape.Linked

namespace BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light BlockEligibility.Weighted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))}
  {Q W qBan wBan : List (Fin (m+1+p))}
  {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (B : C.Payment)

theorem actual_date_pair_mean (x y : Fin (m+1+p)) (apart : x≠y)
    (floor : 0<333*Q.length/1000) :
    let K := C.rawTape.entries B.original.draws
    let cap := ((333*Q.length/1000:Nat):Rat)
    let last := siteBook B.original.last.frame J.originalSelected J.originalAux
    rowMass K (fun e=>e.center (fun z=>(increment z.before x y z.label z.weight:Rat)))≤
      (if planted last y then (mass B.original.events NamedEvent.weight:Rat)/cap else 0)+
        ((B.original.events.length*Light.load last x:Nat):Rat)/cap := by
  let tape := C.rawTape
  let K := tape.entries B.original.draws
  let q := 333*Q.length/1000
  let last := siteBook B.original.last.frame J.originalSelected J.originalAux
  have nd := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have oldND := (List.nodup_append.mp nd).2.1
  let g (e : NamedEvent T (m+1+p)) :=
    if planted e.before y then (e.weight:Rat)/(q:Rat) else (Light.load e.before x:Rat)/(q:Rat)
  let f (e : Tape.Entry (NamedEvent T (m+1+p)) (m+1+p)) :=
    e.center (fun z=>(increment z.before x y z.label z.weight:Rat))
  have paired := tape.entered_and_paid B.original.draws B.original.events B.original.last B.original.read
  have installed := ExceptionalSelected.Light.CoreRun.entered_original C.walk J.originalSelected J.originalAux
    Q qBan J.cell q C.exactCells C.localStock oldND B.original.draws B.original.events B.original.last B.original.read
  have step (e) (eh : e∈K) (a : {a // a∈(e : Tape.Entry _ _).keys}) : f e≤g (e.event a) := by
    obtain ⟨⟨S⟩,_⟩ := installed e eh
    unfold f g Tape.Entry.center
    rw [S.row a]
    rw [Law.average_eq _ _ _ (fun z=>by rw [S.row z])]
    exact uniform_pair_cap e.nd e.positive (siteBook S.placed J.originalSelected J.originalAux)
      x y (tipCount T S.source) q apart floor S.enough
  have finalOcc (a) (am : a∈B.original.events) (occ : planted a.before y) : planted last y := by
    obtain ⟨e,em,k,eq⟩ := paired.mem_event a am
    obtain ⟨⟨S⟩,_⟩ := installed e em
    rw [←eq,S.row k] at occ
    exact S.resident_retained y occ
  have finalLoad (a) (am : a∈B.original.events) : Light.load a.before x≤Light.load last x := by
    obtain ⟨e,em,k,eq⟩ := paired.mem_event a am
    obtain ⟨⟨S⟩,_⟩ := installed e em
    rw [←eq,S.row k]
    exact S.load_retained nd x
  exact Rat.le_trans (paired.sum_le f g step)
    (pair_means_of_row B.original.events x y last q finalOcc finalLoad g (fun _ _=>Rat.le_refl) floor)

end BHPT.SmallCore.Regular.Layout.HeavyDatedJob.LightChoice.Payment

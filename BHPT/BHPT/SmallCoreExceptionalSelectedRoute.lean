module
public import BHPT.SmallCoreExceptionalSelectedStock

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected

/-- Orient a complete panel by the three-cell cycle, breaking ties
inside a cell by the original host index. Every head has incoming
tail stock in at most two cells. -/
def pointsTo (cell : Fin m→Fin 3) (x y : Fin m) : Prop :=
  ((cell x).val=(cell y).val ∧ x.val<y.val) ∨
  (cell x).val+1=(cell y).val ∨ ((cell x).val=2 ∧ (cell y).val=0)

instance (cell : Fin m→Fin 3) (x y : Fin m) : Decidable (pointsTo cell x y) := by
  unfold pointsTo
  infer_instance

theorem never_loop (cell : Fin m→Fin 3) (x : Fin m) : ¬pointsTo cell x x := by
  unfold pointsTo
  omega

theorem exactly_one_direction (cell : Fin m→Fin 3) {x y : Fin m} (ne : x≠y) :
    (pointsTo cell x y ∧ ¬pointsTo cell y x) ∨ (pointsTo cell y x ∧ ¬pointsTo cell x y) := by
  have v := (cell x).isLt
  have w := (cell y).isLt
  have nn : x.val≠y.val := fun h => ne (Fin.ext h)
  unfold pointsTo
  omega

def incoming (cell : Fin m→Fin 3) (y : Fin m) : List (Fin m) :=
  (List.finRange m).filter (fun x => decide (pointsTo cell x y))

@[simp] theorem mem_incoming (cell : Fin m→Fin 3) (x y : Fin m) :
    x∈incoming cell y ↔ pointsTo cell x y := by simp [incoming]

theorem incoming_cells (cell : Fin m→Fin 3) (x y : Fin m) (h : x∈incoming cell y) :
    (cell x).val=(cell y).val ∨ (cell x).val+1=(cell y).val ∨
      ((cell x).val=2 ∧ (cell y).val=0) := by
  have q := (mem_incoming cell x y).mp h
  unfold pointsTo at q
  grind

variable {α β τ η : Type} [DecidableEq α] [DecidableEq β] [DecidableEq τ]

/-- Literal processed heads in the fixed order, with the selected
original copy at each incoming tail and its corresponding dated
history. -/
inductive SelectedRun (tape : List τ) (tail : τ→α) (guest : τ→β)
    (guests : List β) (legal : τ→η→Bool) (incoming : η→List α) :
    {r : Nat}→List η→SelectedHistory tape tail r→List (η×τ)→Type
  | done (history : SelectedHistory tape tail r) :
      SelectedRun tape tail guest guests legal incoming [] history []
  | pay (h : η) (later : List η) (history : SelectedHistory tape tail r)
      (B : IncomingBooking (incoming h) guests (Hall.without (permitted tape legal h) history.spent) tail guest)
      (next : SelectedHistory tape tail (r+1))
      (step : next.spent=history.spent++(incoming h).attach.map B.atTail)
      (future : SelectedRun tape tail guest guests legal incoming later next out) :
      SelectedRun tape tail guest guests legal incoming (h::later) history
        (((incoming h).attach.map (fun x => (h,B.atTail x)))++out)

theorem run_selected (tape : List τ) (tail : τ→α) (guest : τ→β)
    (gs : List β) (legal : τ→η→Bool) (tails : η→List α) (heads : List η)
    (m r : Nat) (m0 : 0<m) (early : r+heads.length≤m)
    (T : SelectedHistory tape tail r) (nd : tape.Nodup) (gn : gs.Nodup)
    (tn : ∀ h∈heads,(tails h).Nodup) (covers : ∀ e∈tape,guest e∈gs)
    (low : ∀ h∈heads,∀ x∈tails h,9780*m≤(atTail (permitted tape legal h) tail x).length)
    (hi : ∀ h∈heads,∀ i∈gs,mass (tails h)
      (fun x => ticketWeight (permitted tape legal h) tail guest x i)≤6800*m) :
    ∃ out,Nonempty (SelectedRun tape tail guest gs legal tails heads T out) := by
  induction heads generalizing r with
  | nil => exact ⟨[],⟨.done T⟩⟩
  | cons h later ih =>
    obtain ⟨B,N,step,_⟩ := selected_step tape tail guest gs legal (tails h) h m r m0
      (by omega) T nd gn (tn h List.mem_cons_self) covers
      (low h List.mem_cons_self) (hi h List.mem_cons_self)
    have mv : r+1+later.length≤m := by simp only [List.length_cons] at early; omega
    obtain ⟨out,⟨future⟩⟩ := ih (r+1) mv N
      (fun h j => tn h (List.mem_cons_of_mem _ j))
      (fun h j => low h (List.mem_cons_of_mem _ j))
      (fun h j => hi h (List.mem_cons_of_mem _ j))
    exact ⟨_,⟨.pay h later T B N step future⟩⟩

namespace SelectedRun
variable {tape : List τ} {tail : τ→α} {guest : τ→β} {gs : List β}
    {legal : τ→η→Bool} {tails : η→List α} {r : Nat}
    {heads : List η} {T : SelectedHistory tape tail r} {out : List (η×τ)}
    (D : SelectedRun tape tail guest gs legal tails heads T out)
include D

theorem literal :
    ∀ x∈out,x.1∈heads ∧ x.2∈tape ∧ legal x.2 x.1=true ∧ tail x.2∈tails x.1 ∧ guest x.2∈gs := by
  induction D with
  | done => simp
  | pay h later history B next step future ih =>
    intro x xm
    rcases List.mem_append.mp xm with x|x
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp x
      have spec := B.literal z
      have base := (List.mem_filter.mp (Hall.mem_without.mp spec.1).1)
      exact ⟨List.mem_cons_self,base.1,base.2,spec.2.1.symm ▸ z.property,spec.2.2⟩
    · have spec := ih _ x
      exact ⟨List.mem_cons_of_mem _ spec.1,spec.2⟩

theorem coverage :
    ∀ h∈heads,∀ x∈tails h,∃ t,(h,t)∈out ∧ tail t=x := by
  induction D with
  | done => simp
  | pay h later history B next step future ih =>
    intro k km x xm
    rcases List.mem_cons.mp km with eq|later
    · subst k
      exact ⟨B.atTail ⟨x,xm⟩,List.mem_append_left _
        (List.mem_map.mpr ⟨⟨x,xm⟩,List.mem_attach _ _,rfl⟩),(B.literal ⟨x,xm⟩).2.1⟩
    · obtain ⟨t,tm,eq⟩ := ih _ later _ xm
      exact ⟨t,List.mem_append_right _ tm,eq⟩

theorem ticket_nodup : (T.spent++out.map Prod.snd).Nodup := by
  induction D with
  | done history => simpa using history.distinct
  | pay h later history B next step future ih =>
    simp only [List.map_append,List.map_map,Function.comp_def]
    rw [step] at ih
    simpa only [List.append_assoc] using ih

theorem one_guest_per_head (nd : heads.Nodup) :
    ∀ h t t',(h,t)∈out→(h,t')∈out→guest t=guest t'→t=t' := by
  induction D with
  | done => simp
  | pay h later history B next step future ih =>
    intro a t s hit hit' eq
    rcases List.mem_append.mp hit with ht|ht <;> rcases List.mem_append.mp hit' with hs|hs
    · obtain ⟨x,_,ex⟩ := List.mem_map.mp ht
      obtain ⟨y,_,ey⟩ := List.mem_map.mp hs
      have tx : B.atTail x=t := congrArg Prod.snd ex
      have sy : B.atTail y=s := congrArg Prod.snd ey
      have e := B.distinctGuest ((congrArg guest tx).trans (eq.trans (congrArg guest sy).symm))
      exact tx.symm.trans (e ▸ sy)
    · obtain ⟨x,_,px⟩ := List.mem_map.mp ht
      have z : h=a := congrArg Prod.fst px
      exact False.elim ((List.nodup_cons.mp nd).1 (z.symm ▸ (future.literal _ hs).1))
    · obtain ⟨x,_,px⟩ := List.mem_map.mp hs
      have z : h=a := congrArg Prod.fst px
      exact False.elim ((List.nodup_cons.mp nd).1 (z.symm ▸ (future.literal _ ht).1))
    · exact ih (List.nodup_cons.mp nd).2 a t s ht hs eq

end SelectedRun
end BHPT.SmallCore.ExceptionalSelected

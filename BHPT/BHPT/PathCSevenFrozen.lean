module
public import BHPT.PathCSevenOld

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b m t : Nat} {G H : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

private theorem edits_witness {α : Type} {W K : List α} (nd : W.Nodup)
    (f g : α→Bool) (bill : ∀ i∈W, f i ≠ g i → i∈K) :
    edits W f g ≤ K.length := by
  unfold edits
  rw [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro i mi
  have h := List.mem_filter.mp mi
  exact bill i h.1 (by simpa using h.2)

/-- The estimate on changed free masks counts affected original guest IDs;
the multiplicity of a touched host is charged by the physical trace. -/
theorem column_edits (E : EBook I G t) (pre : Fin m→V→Bool) (x : V)
    (touch : List (Fin m)) (changed : ∀ i,pre i x≠E.free i x → i∈touch) :
    edits (List.finRange m) (fun i=>pre i x) (fun i=>E.free i x) ≤ touch.length :=
  edits_witness (List.nodup_finRange _) _ _ (fun i _ => changed i)

/-- Lost anchor memberships are not guessed from a row-length difference.
They are charged to the actual deleted original pin occurrences at x. -/
theorem anchor_edits (E : EBook I G t) (pins gone : Fin m→List V)
    (X : ∀ i,SevenPinEdit E pins gone i) (x : V) :
    edits (List.finRange m) (fun i=>decide (x∈pins i)) (fun i=>anchorGate E i x) ≤
      ((List.finRange m).filter fun i => decide (x∈gone i)).length := by
  apply edits_witness (List.nodup_finRange _)
  intro i mi diff
  apply List.mem_filter.mpr
  refine ⟨mi,decide_eq_true ?_⟩
  by_cases p : x∈pins i
  · apply (X i).loss x p
    intro hit
    exact diff (by simp [p,(mem_sevenPins E i x).mp hit])
  · have absent : x∉sevenPins E i := fun hit => p ((X i).keep x hit)
    have post : anchorGate E i x=false := Bool.eq_false_iff.mpr
      (fun h => absent ((mem_sevenPins E i x).mpr h))
    exact False.elim (diff (by simp [p,post]))

theorem SevenPinEdit.count_exact {E : EBook I G t} {pins gone : Fin m→List V} {i : Fin m}
    (T : SevenPinEdit E pins gone i) :
    (pins i).length = 2*(jobsAt E i).length + (gone i).length := by
  simpa only [List.length_append,len_sevenPins] using T.exact.length_eq

/-- All three post-C measurements are expressed on genuine E jobs and masks.
A constant J2 row size before C, and fewer than that many deleted
endpoints, keep the J2 row catalogue literally unchanged. -/
theorem seven_frozen
    (E : EBook I G t) {L : SideLayout b} (live : Live L G)
    (pre : Fin m→V→Bool) (pins gone : Fin m→List V)
    (isJ2 : Fin m→Bool) {j h s k : Nat}
    (invoice : ∀ i, SevenPinEdit E pins gone i)
    (size : ∀ i, (pins i).length = if isJ2 i then 2*j else 0)
    (rowCap : ∀ i, (gone i).length≤h)
    (survive : 0<j ∧ h<2*j)
    (freeCap : ∀ x, x≠L.special →
      edits (List.finRange m) (fun i=>pre i x) (fun i=>E.free i x)≤s)
    (pinCap : ∀ x, x≠L.special →
      ((List.finRange m).filter fun i => decide (x∈gone i)).length≤k)
    {ξ : Rat} (q : GuestScale) (qj : q.jobs=(j:Rat))
    (rawMasks : ∀ x y : V, x≠y → x≠L.special → y≠L.special →
      Near (((List.finRange m).countP (fun i=> (pre i x && pre i y) && isJ2 i)):Rat) q.Y ξ)
    (rawEnds : ∀ x y : V, x≠y → x≠L.special → y≠L.special →
      Near (((List.finRange m).countP (fun i=> decide (x∈pins i) && pre i y)):Rat) q.Z ξ)
    (jobsPrice : (h:Rat)/2≤q.jobErr)
    (maskPrice : ((s+s:Nat):Rat)+ξ≤q.maskErr)
    (endPrice : ((k+s:Nat):Rat)+ξ≤q.endErr) : FrozenMasks E q := by
  have row_eq (i : Fin m) : isJ2 i = !(jobsAt E i).isEmpty := by
    have rr := (invoice i).count_exact
    have loss := rowCap i
    cases hi : isJ2 i
    · have sz := size i
      rw [hi] at sz
      simp only [Bool.false_eq_true,ite_false] at sz
      have z : (jobsAt E i).length=0 := by omega
      simp [List.length_eq_zero_iff.mp z]
    · by_cases e : jobsAt E i = []
      · have sz := size i
        simp [hi] at sz
        simp [e] at rr
        exfalso
        omega
      · simp [List.isEmpty_eq_false_iff.mpr e]
  constructor
  · intro i iok
    have on : isJ2 i=true := by rw [row_eq, List.isEmpty_eq_false_iff.mpr iok]; rfl
    have js := size i
    simp only [on,ite_true] at js
    have rr := (invoice i).count_exact
    have exactN : 2*j=2*(jobsAt E i).length+(gone i).length := js.symm.trans rr
    have exactR := congrArg (fun n : Nat => (n:Rat)) exactN
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at exactR
    have d := Rat.natCast_le_natCast.mpr (rowCap i)
    have d0 := Rat.natCast_nonneg (a:=(gone i).length)
    have price : (h:Rat)≤2*q.jobErr := by
      have a := Rat.mul_le_mul_of_nonneg_right jobsPrice (by decide : (0:Rat)≤2)
      rwa [Rat.div_mul_cancel (by decide : (2:Rat)≠0),Rat.mul_comm q.jobErr] at a
    rw [qj]
    constructor <;> grind only
  · intro e he
    have aa := live.active e he
    have ne : e.low≠e.high := Graph.adj_ne (G:=G) ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
    have base := rawMasks _ _ ne aa.1 aa.2
    have e1 := freeCap e.low aa.1
    have e2 := freeCap e.high aa.2
    let W := List.finRange m
    let f := fun i => (pre i e.low && pre i e.high) && isJ2 i
    let g := fun i => (E.free i e.low && E.free i e.high) && isJ2 i
    have ef : edits W f g≤s+s := by
      have step := both W (fun i => pre i e.low && pre i e.high)
        (fun i => E.free i e.low && E.free i e.high) isJ2 isJ2
      have inr := both W (fun i=>pre i e.low) (fun i=>E.free i e.low)
        (fun i=>pre i e.high) (fun i=>E.free i e.high)
      have id : edits W isJ2 isJ2=0 := by simp [edits]
      rw [id,Nat.add_zero] at step
      exact Nat.le_trans step (Nat.le_trans inr (Nat.add_le_add e1 e2))
    have cb := (cost W f g ef).combine base
    change Near ((pairGuests E e).length:Rat) q.Y q.maskErr
    unfold pairGuests bothAllowed
    rw [←List.countP_eq_length_filter]
    have eq : g = fun i =>
        (E.free i e.low && E.free i e.high) && !(jobsAt E i).isEmpty := by
      funext i; simp only [g,row_eq]
    rw [←eq]
    exact cb.grow maskPrice
  · intro x y edge
    have ax : x≠L.special ∧ y≠L.special := by
      obtain ⟨e,he,⟨l,r⟩|⟨l,r⟩⟩ := edge
      · exact ⟨l.symm ▸ (live.active e he).1,r.symm ▸ (live.active e he).2⟩
      · exact ⟨l.symm ▸ (live.active e he).2,r.symm ▸ (live.active e he).1⟩
    have base := rawEnds x y (Graph.adj_ne edge) ax.1 ax.2
    have e1 := Nat.le_trans (anchor_edits E pins gone invoice x) (pinCap x ax.1)
    have e2 := freeCap y ax.2
    have ef := Nat.le_trans
      (both (List.finRange m) (fun i=>decide (x∈pins i)) (fun i=>anchorGate E i x)
        (fun i=>pre i y) (fun i=>E.free i y)) (Nat.add_le_add e1 e2)
    have h := (cost _ _ _ ef).combine base
    unfold anchorGuests
    rw [←List.countP_eq_length_filter]
    exact h.grow endPrice

end BHPT.PathCase.StageG.CPanel

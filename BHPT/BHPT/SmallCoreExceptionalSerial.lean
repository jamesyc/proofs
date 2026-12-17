module
public import BHPT.SmallCoreExceptionalPayment

@[expose] public section

/-! Pay all ordinary and exceptional arcs on the same native
ticket ledger. The current head still counts toward unused
exceptional capacity until its exact ticket bill is entered. -/
namespace BHPT.SmallCore.BlockEligibility.Internal.TicketRows
open SafePairs
variable {m b p : Nat} {G : BipartiteCopies m b p} (P : TicketRows G)

namespace HeadPay
variable {P} {y : Fin b} {spent : List (Fin p)} {X Y : List (Fin b)}

def reorder (A : P.HeadPay y spent X) (perm : X.Perm Y) : P.HeadPay y spent Y := by
  let lift (x : {x // x∈Y}) : {x // x∈X} := ⟨x.val,perm.mem_iff.mpr x.property⟩
  exact ⟨fun x => A.take (lift x),fun x => A.tail (lift x),fun x => A.fresh (lift x),
    fun x => A.sample_kept (lift x),fun x => A.safe (lift x),
    fun e => Subtype.ext (congrArg (fun x : {x // x∈X} => x.val) (A.guest_distinct e))⟩

theorem combined_kind {A C : List (Fin b)} {X Y : List (Fin m)}
    (B : P.RowPay y spent true A X) (E : P.RowPay y spent false C Y)
    (sep : ∀ g∈X,g∉Y) (x : {x // x∈A++C}) :
    P.ordinary ((HeadPay.combine B E sep).take x)=decide (x.val∈A) := by
  unfold HeadPay.combine
  dsimp only []
  split
  · rename_i h
    rw [B.normal_kind,decide_eq_true h]
  · rename_i h
    rw [E.normal_kind,decide_eq_false h]

theorem paid_exception_cap (B : P.HeadPay y spent X) (nd : X.Nodup)
    (C : List (Fin b))
    (safe : ∀ a,P.ordinary (B.take a)=false→a.val∈C)
    (x : Fin b) : P.spentExceptional B.paid x≤if x∈C then 1 else 0 := by
  by_cases yes : x∈C
  · rw [ite_eq_left yes]
    have le := List.length_filter_le (fun e => !P.ordinary e) (bucket B.paid G.right x)
    unfold spentExceptional
    apply Nat.le_trans le
    rw [B.tail_paid_once nd]
    split <;> omega
  · rw [ite_eq_right yes]
    have no : (bucket B.paid G.right x).filter (fun e => !P.ordinary e)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      simp only [bucket,List.mem_filter,decide_eq_true_eq,Bool.not_eq_true'] at he
      obtain ⟨a,am,rfl⟩ := List.mem_map.mp he.1.1
      have h := B.tail a
      have turn := safe a he.2
      rw [←h,he.1.2] at turn
      exact yes turn
    unfold spentExceptional
    rw [no,List.length_nil]
    exact Nat.le_refl _

end HeadPay

noncomputable def ordinaryIncoming (H : Graph b) (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (y : Fin b) : List (Fin b) :=
  (incoming H y).filter (fun x => decide (x∉exceptionalIncoming H S w y))

theorem ordinary_incoming_iff (H : Graph b) (S : Fin m→List (Fin b))
    (w : Fin b→Fin m→Rat) (y x : Fin b) :
    x∈ordinaryIncoming H S w y ↔ x∈incoming H y ∧ x∉exceptionalIncoming H S w y := by
  simp [ordinaryIncoming]

theorem partition_incoming (H : Graph b) (S : Fin m→List (Fin b)) (w : Fin b→Fin m→Rat) (y : Fin b) :
    (ordinaryIncoming H S w y++exceptionalIncoming H S w y).Perm (incoming H y) := by
  classical
  let A := ordinaryIncoming H S w y
  let C := exceptionalIncoming H S w y
  have aN : A.Nodup := (incoming_nodup H y).filter _
  have cN : C.Nodup := (incoming_nodup H y).filter _
  have both : (A++C).Nodup := List.nodup_append.mpr ⟨aN,cN,fun a aA c cC eq =>
    ((ordinary_incoming_iff H S w y a).mp aA).2 (eq ▸ cC)⟩
  apply (List.perm_ext_iff_of_nodup both (incoming_nodup H y)).mpr
  intro x
  rw [List.mem_append]
  constructor
  · rintro (a | c)
    · exact ((ordinary_incoming_iff H S w y x).mp a).1
    · exact ((exceptional_incoming_iff H S w x y).mp c).1
  · intro yes
    by_cases c : x∈C
    · exact .inr c
    · exact .inl ((ordinary_incoming_iff H S w y x).mpr ⟨yes,c⟩)

noncomputable def remainingSpecial (H : Graph b) (S : Fin m→List (Fin b)) (w : Fin b→Fin m→Rat)
    (Y : List (Fin b)) (x : Fin b) : Nat := by
  classical
  exact (Y.filter (fun y => decide (x∈exceptionalIncoming H S w y))).length

theorem remaining_cons (H : Graph b) (S : Fin m→List (Fin b)) (w : Fin b→Fin m→Rat)
    (y : Fin b) (Y : List (Fin b)) (x : Fin b) :
    remainingSpecial H S w (y::Y) x=
      (if x∈exceptionalIncoming H S w y then 1 else 0)+remainingSpecial H S w Y x := by
  unfold remainingSpecial
  rw [List.filter_cons]
  by_cases h : x∈exceptionalIncoming H S w y <;> simp [h,Nat.add_comm]

theorem remaining_all (H : Graph b) (S : Fin m→List (Fin b)) (w : Fin b→Fin m→Rat) (x : Fin b) :
    remainingSpecial H S w (List.finRange b) x=(exceptionalOutgoing H S w x).length := rfl

theorem pay_mixed_head (H : Graph b) (S : Fin m→List (Fin b)) (w : Fin b→Fin m→Rat)
    (y : Fin b) (spent : List (Fin p)) (normal : Fin m→Bool)
    (eligible : ∀ e,P.ordinary e=true→normal (G.left e)=true)
    (τ t : Rat) (t0 : 0<t) (small : (b:Rat)≤(5:Rat)/100*t)
    (usedBound : ∀ x,(bucket spent G.right x).length≤b)
    (tailLoad : ∀ x∈ordinaryIncoming H S w y,(90:Rat)/100*t≤(P.near x).length)
    (blockedLoad : ∀ x∈ordinaryIncoming H S w y,((P.blocked x y).length:Rat)≤(10:Rat)/100*t)
    (cellLoad : ∀ i j,((P.guestCell i j).length:Rat)≤(49:Rat)/1000*t)
    (stock : ∀ x∈exceptionalIncoming H S w y,∀ i,(normal i=false)→P.owner x i=true→
      τ*t≤((P.candidates x i [] false).length:Rat))
    (used : ∀ x∈exceptionalIncoming H S w y,(P.spentExceptional spent x:Rat)<τ*t)
    (expand : ∀ X : List (Fin b),X.Nodup→X⊆exceptionalIncoming H S w y→
      3*X.length≤(Hall.neighbors (fun x i => P.owner x i=true) X
        ((List.finRange m).filter (fun i => !normal i))).length)
    (twoBlocked : ∀ x∈exceptionalIncoming H S w y,
      (((List.finRange m).filter (fun i => !normal i)).filter (fun i => decide
        (P.owner x i=true ∧ ¬P.permitted i y=true))).length≤2) :
    ∃ B : P.HeadPay y spent (incoming H y),
      ∀ x,P.spentExceptional B.paid x≤if x∈exceptionalIncoming H S w y then 1 else 0 := by
  let A := ordinaryIncoming H S w y
  let E := exceptionalIncoming H S w y
  let I := (List.finRange m).filter normal
  let J := (List.finRange m).filter (fun i => !normal i)
  have aN : A.Nodup := (incoming_nodup H y).filter _
  have eN : E.Nodup := (incoming_nodup H y).filter _
  have jN : J.Nodup := (List.nodup_finRange _).filter _
  obtain ⟨good⟩ := P.ordinary_on_subrow H y spent A aN (fun x h => ((ordinary_incoming_iff _ _ _ _ _).mp h).1)
    normal eligible t t0 small usedBound tailLoad blockedLoad cellLoad
  obtain ⟨rare⟩ := P.exceptional_payment_from_room y spent E J eN jN τ t (fun x ex i ij own =>
    stock x ex i (by simpa using (List.mem_filter.mp ij).2) own) used expand twoBlocked
  have sep (i : Fin m) (im : i∈I) : i∉J := by
    have a := (List.mem_filter.mp im).2
    intro j
    have b := (List.mem_filter.mp j).2
    rw [a] at b
    contradiction
  let B := HeadPay.combine good rare sep
  let C := B.reorder (partition_incoming H S w y)
  refine ⟨C,fun x => C.paid_exception_cap (incoming_nodup H y) _ ?_ x⟩
  intro v bad
  let z : {a // a∈A++E} := ⟨v.val,(partition_incoming H S w y).mem_iff.mpr v.property⟩
  change P.ordinary (B.take z)=false at bad
  have h := HeadPay.combined_kind good rare sep z
  rw [bad] at h
  exact (List.mem_append.mp z.property).resolve_left (of_decide_eq_false h.symm)

/-- All directed internal arcs, including the non-tiny exceptional
ones, are paid by actual original tickets. The input capacity is
per physical tail (ordinary and exceptional budgets are distinct);
there is no per-head resampling of the original owner assignment. -/
theorem all_mixed_internal (H : Graph b) (S : Fin m→List (Fin b)) (w : Fin b→Fin m→Rat)
    (normal : Fin m→Bool) (eligible : ∀ e,P.ordinary e=true→normal (G.left e)=true)
    (τ t : Rat) (t0 : 0<t) (small : (b:Rat)≤(5:Rat)/100*t)
    (outgoing : ∀ x,((exceptionalOutgoing H S w x).length:Rat)≤τ*t)
    (tailLoad : ∀ y,∀ x∈ordinaryIncoming H S w y,(90:Rat)/100*t≤(P.near x).length)
    (blockedLoad : ∀ y,∀ x∈ordinaryIncoming H S w y,((P.blocked x y).length:Rat)≤(10:Rat)/100*t)
    (cellLoad : ∀ i j,((P.guestCell i j).length:Rat)≤(49:Rat)/1000*t)
    (stock : ∀ y,∀ x∈exceptionalIncoming H S w y,∀ i,(normal i=false)→P.owner x i=true→
      τ*t≤((P.candidates x i [] false).length:Rat))
    (expand : ∀ y,∀ X : List (Fin b),X.Nodup→X⊆exceptionalIncoming H S w y→
      3*X.length≤(Hall.neighbors (fun x i => P.owner x i=true) X
        ((List.finRange m).filter (fun i => !normal i))).length)
    (twoBlocked : ∀ y,∀ x∈exceptionalIncoming H S w y,
      (((List.finRange m).filter (fun i => !normal i)).filter (fun i => decide
        (P.owner x i=true ∧ ¬P.permitted i y=true))).length≤2) :
    ∃ paid : List (Fin p × Fin b),
      ∃ D : P.Serial (incoming H) (List.finRange b) [] paid,
        (native_edges H D).Perm H.edges ∧ (paid.map Prod.fst).Nodup ∧
          (∀ v∈paid,P.sample v.1=false) := by
  let I (Y : List (Fin b)) (used : List (Fin p)) : Prop :=
    ∀ x,(bucket used G.right x).length+Y.length≤b ∧
      P.spentExceptional used x+remainingSpecial H S w Y x≤(exceptionalOutgoing H S w x).length
  have begin : I (List.finRange b) [] := by
    intro x
    simp [bucket,spentExceptional,remaining_all]
  have move (y : Fin b) (Y : List (Fin b)) (used : List (Fin p)) (h : I (y::Y) used) :
      ∃ B : P.HeadPay y used (incoming H y),I Y (B.paid++used) := by
    have a (x : Fin b) : (bucket used G.right x).length≤b := by
      have z := (h x).1
      omega
    have o (x : Fin b) (yes : x∈exceptionalIncoming H S w y) : (P.spentExceptional used x:Rat)<τ*t := by
      have rule := (h x).2
      rw [remaining_cons,ite_eq_left yes] at rule
      have rare : P.spentExceptional used x<(exceptionalOutgoing H S w x).length := by omega
      have z := Rat.natCast_lt_natCast.mpr rare
      have gu := outgoing x
      grind
    obtain ⟨B,extra⟩ := P.pay_mixed_head H S w y used normal eligible τ t t0 small a (tailLoad y)
      (blockedLoad y) cellLoad (stock y) o (expand y) (twoBlocked y)
    refine ⟨B,?_⟩
    intro x
    specialize h x
    have count := B.tail_paid_once (incoming_nodup H y) x
    constructor
    · change ((B.paid++used).filter (fun a => decide (G.right a=x))).length+Y.length≤b
      rw [List.filter_append,List.length_append]
      change (bucket B.paid G.right x).length+(bucket used G.right x).length+Y.length≤b
      rw [count]
      have g := h.1
      simp only [List.length_cons] at g
      split <;> omega
    · rw [P.exceptional_append]
      have g := h.2
      rw [remaining_cons] at g
      have e := extra x
      omega
  obtain ⟨paid,D⟩ := Serial.serial_pay (P:=P) (tails:=incoming H) (List.finRange b) [] I begin move
  exact ⟨paid,D,native_edges_exact H D,D.exact_copy_unique (fun y _ => incoming_nodup H y),
    fun v vm => (D.all_fresh v vm).2.1⟩

end BHPT.SmallCore.BlockEligibility.Internal.TicketRows

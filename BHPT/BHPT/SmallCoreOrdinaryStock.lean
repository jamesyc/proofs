module
public import BHPT.SmallCoreInternalCoverage

@[expose] public section

/-! Ordinary internal Hall stock from the actual ticket tape.
Each already paid head depleted at most one ticket at any given
physical tail, and only actual core masks charge blocked stock. -/
namespace BHPT.SmallCore.BlockEligibility.Internal.TicketRows
open SafePairs MaskCoins.GlobalPools.CyclicCells
variable {m b p : Nat} {G : BipartiteCopies m b p} (P : TicketRows G)

def raw : List (Fin p) := (List.finRange p).filter (fun e => P.ordinary e && !(P.sample e))

theorem raw_iff (e : Fin p) : e∈P.raw↔P.ordinary e=true ∧ P.sample e=false := by
  simp [raw,Bool.and_eq_true]

def near (x : Fin b) : List (Fin p) := bucket P.raw G.right x

def blocked (x y : Fin b) : List (Fin p) := (P.near x).filter (fun e => !(P.permitted (G.left e) y))

def live (x y : Fin b) (used : List (Fin p)) : List (Fin p) :=
  (P.near x).filter (fun e => P.permitted (G.left e) y && decide (e∉used))

theorem live_iff (x y : Fin b) (used : List (Fin p)) (e : Fin p) :
    e∈P.live x y used↔G.right e=x ∧ P.ordinary e=true ∧ P.sample e=false ∧
      P.permitted (G.left e) y=true ∧ e∉used := by
  simp only [live,near,bucket,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,P.raw_iff]
  grind

theorem available_count (x y : Fin b) (used : List (Fin p)) (i : Fin m) :
    P.available y used true x i=((bucket (P.live x y used) G.left i).length:Rat) := by
  have one (h : P.permitted i y=true) :
      (P.candidates x i used true).Perm (bucket (P.live x y used) G.left i) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((((List.nodup_finRange _).filter _).filter _).filter _ |>.filter _)).mpr
    intro a
    change a∈P.candidates x i used true ↔ a∈bucket (P.live x y used) G.left i
    rw [P.candidates_iff]
    change _ ↔ a∈(P.live x y used).filter (fun z => decide (G.left z=i))
    rw [List.mem_filter,P.live_iff,decide_eq_true_eq]
    constructor <;> intro v <;> grind
  have dis (h : ¬P.permitted i y=true) :
      bucket (P.live x y used) G.left i=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a am
    simp only [bucket,List.mem_filter,P.live_iff,decide_eq_true_eq] at am
    exact h (am.2 ▸ am.1.2.2.2.1)
  by_cases h : P.permitted i y=true
  · have count := (one h).length_eq
    unfold available support
    by_cases z : 0<(P.candidates x i used true).length
    · have owner : true=false→P.owner x i=true := by intro impossible; cases impossible
      rw [ite_eq_left ⟨h,owner,z⟩,count]
    · have Z : (P.candidates x i used true).length=0 := by omega
      have w : ¬(P.permitted i y=true ∧ (true=false→P.owner x i=true) ∧
          0<(P.candidates x i used true).length) := fun p => z p.2.2
      rw [ite_eq_right w,←count,Z]
      rfl
  · have w : ¬P.support y used true x i := fun e => h e.1
    rw [P.avail_blocked y used true x i w,dis h]
    rfl

theorem available_total (x y : Fin b) (used : List (Fin p)) :
    rowMass (List.finRange m) (P.available y used true x)=(P.live x y used).length := by
  rw [rowMass_congr _ _ _ (fun i _ => P.available_count x y used i)]
  rw [Weighted.Hybrid.TinyTape.rowMass_nat]
  have h := mass_bucket (List.finRange m) (List.nodup_finRange _) (P.live x y used) G.left
  rw [h]
  rw [List.filter_eq_self.mpr (fun e _ => decide_eq_true (List.mem_finRange _))]

theorem live_loss (x y : Fin b) (used : List (Fin p)) :
    (P.near x).length≤(P.live x y used).length+(P.blocked x y).length+(bucket used G.right x).length := by
  let L := P.near x
  let mask (e : Fin p) := P.permitted (G.left e) y && decide (e∉used)
  let bad := L.filter (fun e => !mask e)
  have sub : ∀ e∈bad,e∈P.blocked x y++bucket used G.right x := by
    intro e he
    have e0 := List.mem_filter.mp he
    by_cases pass : P.permitted (G.left e) y=true
    · have paid : e∈used := by
        by_cases n : e∈used
        · exact n
        · simp [mask,pass,n] at e0
      have right : G.right e=x := of_decide_eq_true (List.mem_filter.mp e0.1).2
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨paid,decide_eq_true right⟩)
    · have q : P.permitted (G.left e) y=false := by
        cases h : P.permitted (G.left e) y <;> simp_all
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨e0.1,by simp [q]⟩)
  have ln : L.Nodup := ((List.nodup_finRange _).filter _).filter _
  have badN : bad.Nodup := ln.filter _
  have count := badN.length_le_of_subset sub
  rw [List.length_append] at count
  have exact := Graph.length_filter_split L mask
  change (P.live x y used).length+bad.length=(P.near x).length at exact
  omega

def guestCell (i : Fin m) (j : Fin 21) : List (Fin p) :=
  P.raw.filter (fun e => decide (G.left e=i ∧ label (G.right e)=j))

theorem stock_cell_bound (tails : List (Fin b)) (nd : tails.Nodup) (x : Fin b)
    (i : Fin m) (j : Fin 21) (used : List (Fin p)) :
    rowMass (bucket tails label j) (fun tail => P.available x used true tail i)≤(P.guestCell i j).length := by
  let L := bucket tails label j
  let C := P.guestCell i j
  have ln : L.Nodup := nd.filter _
  have row (v : Fin b) (vm : v∈L) :
      P.available x used true v i≤((bucket C G.right v).length:Rat) := by
    rw [P.available_count v x used i]
    apply Rat.natCast_le_natCast.mpr
    have nd : (bucket (P.live v x used) G.left i).Nodup :=
      ((((List.nodup_finRange _).filter _).filter _).filter _).filter _
    apply nd.length_le_of_subset
    intro a hm
    simp only [bucket,List.mem_filter,decide_eq_true_eq,P.live_iff] at hm
    have ca : label v=j := of_decide_eq_true (List.mem_filter.mp vm).2
    have eq := hm.1.1
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨(P.raw_iff a).mpr ⟨hm.1.2.1,hm.1.2.2.1⟩,decide_eq_true ⟨hm.2,eq ▸ ca⟩⟩,decide_eq_true eq⟩
  have bound := rowMass_le L _ _ (fun v vm => row v vm)
  rw [Weighted.Hybrid.TinyTape.rowMass_nat] at bound
  rw [mass_bucket L ln C G.right] at bound
  exact Rat.le_trans bound (Rat.natCast_le_natCast.mpr (List.length_filter_le _ _))

theorem native_ordinary_payment (H : Graph b) (y : Fin b) (used : List (Fin p))
    (t : Rat) (t0 : 0<t) (small : (b:Rat)≤(5:Rat)/100*t)
    (usedBound : ∀ x,(bucket used G.right x).length≤b)
    (tailLoad : ∀ x∈incoming H y,(90:Rat)/100*t≤(P.near x).length)
    (blockedLoad : ∀ x∈incoming H y,((P.blocked x y).length:Rat)≤(10:Rat)/100*t)
    (cellLoad : ∀ i j,((P.guestCell i j).length:Rat)≤(49:Rat)/1000*t) :
    Nonempty (P.HeadPay y used (incoming H y)) := by
  have row (x : Fin b) (xm : x∈incoming H y) : (75:Rat)/100*t≤
      rowMass (List.finRange m) (P.available y used true x) := by
    rw [P.available_total x y used]
    have size := Rat.natCast_le_natCast.mpr (P.live_loss x y used)
    push_cast at size
    have lc := Rat.natCast_le_natCast.mpr (usedBound x)
    have lo := tailLoad x xm
    have up := blockedLoad x xm
    grind
  have column (i : Fin m) (_ : i∈List.finRange m) :
      rowMass (incoming H y) (fun x => P.available y used true x i)≤(59:Rat)/100*t :=
    incoming_weight (incoming H y) y _
      (fun x h => ((incoming_iff H y x).mp h).2) t (Rat.le_of_lt t0)
      (fun j => Rat.le_trans (P.stock_cell_bound (incoming H y) (incoming_nodup H y) y i j used) (cellLoad i j))
  obtain ⟨paid⟩ := P.ordinary_payment y used (incoming H y) (List.finRange m) (incoming_nodup H y)
    (List.nodup_finRange _) t t0 row column
  exact ⟨paid.headPay⟩

theorem all_ordinary_internal (H : Graph b) (t : Rat) (t0 : 0<t) (small : (b:Rat)≤(5:Rat)/100*t)
    (tailLoad : ∀ y,∀ x∈incoming H y,(90:Rat)/100*t≤(P.near x).length)
    (blockedLoad : ∀ y,∀ x∈incoming H y,((P.blocked x y).length:Rat)≤(10:Rat)/100*t)
    (cellLoad : ∀ i j,((P.guestCell i j).length:Rat)≤(49:Rat)/1000*t) :
    ∃ paid : List (Fin p × Fin b),
      ∃ D : P.Serial (incoming H) (List.finRange b) [] paid,
        (native_edges H D).Perm H.edges ∧ (paid.map Prod.fst).Nodup ∧
          (∀ v∈paid,P.sample v.1=false) := by
  let I (Y : List (Fin b)) (used : List (Fin p)) : Prop :=
    ∀ x,(bucket used G.right x).length+Y.length≤b
  have start : I (List.finRange b) [] := by
    intro x; simp [bucket]
  have next (y : Fin b) (Y : List (Fin b)) (used : List (Fin p)) (h : I (y::Y) used) :
      ∃ B : P.HeadPay y used (incoming H y),I Y (B.paid++used) := by
    have bd (x : Fin b) : (bucket used G.right x).length≤b := by
      have q := h x
      omega
    obtain ⟨B⟩ := P.native_ordinary_payment H y used t t0 small bd (tailLoad y) (blockedLoad y) cellLoad
    refine ⟨B,fun x => ?_⟩
    simp only [bucket,List.filter_append,List.length_append]
    change (bucket B.paid G.right x).length+(bucket used G.right x).length+Y.length≤b
    rw [B.tail_paid_once (incoming_nodup H y)]
    have g := h x
    simp only [List.length_cons] at g
    split <;> omega
  obtain ⟨paid,D⟩ := Serial.serial_pay (P:=P) (tails:=incoming H) (List.finRange b) [] I start next
  exact ⟨paid,D,native_edges_exact H D,D.exact_copy_unique (fun y _ => incoming_nodup H y),
    fun v vm => (D.all_fresh v vm).2.1⟩

end BHPT.SmallCore.BlockEligibility.Internal.TicketRows

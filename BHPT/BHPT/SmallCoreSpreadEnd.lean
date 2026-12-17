module
public import BHPT.SmallCoreSpreadDesk

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
namespace SpreadMarch
variable {w d : Nat} {Q : List (Fin w)} {book : List (Fin w×Nat)}

def readBook (Q : List (Fin w)) (book : List (Fin w×Nat)) :=
  fun i : Fin Q.length => forestLoad book (Q.get i)

theorem book_join (Q : List (Fin w)) (a b : List (Fin w×Nat)) (i : Fin Q.length) :
    readBook Q (a++b) i=readBook Q a i+readBook Q b i :=
  mass_append_exact _ _ _

theorem book_update {α : Type} (Q : List (Fin w)) (nd : Q.Nodup)
    (f : α→Fin w) (cost : α→Nat)
    (rows : List α) (moves : List (Move Q.length))
    (read : rows.map f=moves.map (fun m => Q.get m.host))
    (fee : moves.map Move.weight=rows.map cost) :
    ∀ book,final (readBook Q book) moves =
      readBook Q (rows.map (fun u => (f u,cost u))++book) := by
  induction rows generalizing moves with
  | nil =>
    cases moves with
    | nil => intro; rfl
    | cons e tail => simp at read
  | cons u rows ih =>
    cases moves with
    | nil => simp at read
    | cons e tail =>
      intro prior
      obtain ⟨im,rem⟩ := List.cons.inj read
      obtain ⟨weight,charge⟩ := List.cons.inj fee
      let z := (f u,cost u)
      have step : update (readBook Q prior) e=readBook Q (z::prior) := by
        funext i
        change readBook Q prior i+(if i=e.host then e.weight else 0)=
          (if f u=Q.get i then cost u else 0)+readBook Q prior i
        have eq : f u=Q.get i ↔ i=e.host :=
          ⟨fun h => Fin.ext (nd.eq_of_getElem_eq i.isLt e.host.isLt (h.symm.trans im)),fun h => h.symm ▸ im⟩
        rw [Nat.add_comm,weight];simp only [eq]
      change final (update (readBook Q prior) e) tail=_
      rw [step,ih tail rem charge]
      funext i
      exact capped_perm List.perm_middle (Q.get i)

theorem read_mass (nd : Q.Nodup) (support : ∀ z∈book,z.1∈Q) :
    mass (List.finRange Q.length) (readBook Q book)=mass book Prod.snd := by
  have main : mass (List.finRange Q.length) (readBook Q book)=mass Q (forestLoad book) := by
    unfold mass readBook
    change ((List.finRange Q.length).map ((forestLoad book) ∘ Q.get)).sum=_
    rw [←List.map_map]
    have eq : (List.finRange Q.length).map Q.get=Q := by
      apply List.ext_getElem <;> simp
    rw [eq]
  rw [main]
  clear main
  induction book with
  | nil => change mass Q (fun _ => 0)=0;rw [mass_const,Nat.zero_mul]
  | cons z L ih =>
    have h := support z List.mem_cons_self
    have row : forestLoad (z::L)=(fun x => (if z.1=x then z.2 else 0)+forestLoad L x) := rfl
    rw [row,mass_add,ih (fun t tm => support t (List.mem_cons_of_mem _ tm))]
    have eq : mass Q (fun x => if z.1=x then z.2 else 0)=z.2 := by
      have perm : (Q.filter (fun x => decide (z.1=x))).Perm [z.1] := by
        apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
        intro x; simp; grind
      have e := (perm.map (fun _ => z.2)).sum_nat
      rw [DegreeLedger.sum_filter_as_weight] at e
      simpa only [mass,decide_eq_true_eq,List.map_singleton,List.sum_singleton] using e
    rw [eq];rfl
end SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
  {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n R)
local notation "d₀" => (List.length (spreadLabels Z A))
local notation "q₀" => (qStop (List.length (spreadLabels Z A)))

structure SpreadRow where
  i : Z.SpreadID A
  f : PartialEmbedding (Z.exceptionalFamily i.val).graph Z.hostGraph (fullLive Z A S i.property)
  center : ∀ u∈bothSites Z A S i.property,f.image u∈Q
  donor : ∀ u∈fullLive Z A S i.property,u∉bothSites Z A S i.property→f.image u∈W

namespace SpreadRow
variable (a : Z.SpreadRow A S)
noncomputable def invoice := midCharge Z A S a.i.property a.f.image
noncomputable def paid := a.f.payment (fun _ => true)
noncomputable def trace := (centers Z A S a.i.property).map a.f.image
noncomputable def fees := SpreadMarch.Ledger.freshCharge a.f W d₀
  (spreadRoot Z A a.i.property) (auxList Z A S a.i.property) (S.source a.i.val a.i.property).chosen
noncomputable def ledger : List (Z.SpreadRow A S) → SpreadMarch.Ledger N
  | [] => ⟨[],[],[],[]⟩
  | row::rows => (fees Z A S row).add (ledger rows)

theorem invoice_sum :
    100*p≤mass (a.invoice Z A S) Prod.snd ∧ mass (a.invoice Z A S) Prod.snd≤100*p+p/AuxiliaryJ := by
  unfold invoice midCharge
  rw [bill_sum,mass,((both_sites_perm Z A S a.i.property).map _).sum_nat]
  exact (S.source a.i.val a.i.property).auxWeight

include r in
theorem account : SpreadMarch.Ledger.Account (Z.exceptionalFamily a.i.val) (fullLive Z A S a.i.property)
    (auxList Z A S a.i.property) (S.source a.i.val a.i.property).chosen n p A.U.length b₀ k :=
  middle_account Z A S r a.i.property (List.Subset.refl _) ((full_live_perm Z A S a.i.property).nodup_iff.mpr
    (joined_nd Z A S a.i.property))

include r in
theorem billed : Billed Q W n b₀ (a.paid Z A S) (a.fees Z A S).clip (a.invoice Z A S) := by
  have h := a.account Z A S r
  apply bill_frame a.f _ _ h.inc _ h.total
  · intro u um uq
    exact Classical.byContradiction fun ne => r.rates.apart _ (a.donor u um ne) uq
  · intro u um
    have xu := label_sub Z A.M .spread a.i.property
    exact ((A.M.original a.i.val xu).bounds u ((S.source a.i.val a.i.property).support
      (List.mem_append_left _ ((both_sites_perm Z A S a.i.property).subset um)))).2.2
  · rw [bothSites,List.length_append];exact site_count Z A S r a.i.property

variable (rows : List (Z.SpreadRow A S))
theorem invoice_bounds :
    100*p*rows.length≤mass (rows.flatMap (invoice Z A S)) Prod.snd ∧
      mass (rows.flatMap (invoice Z A S)) Prod.snd≤(100*p+p/AuxiliaryJ)*rows.length := by
  induction rows with
  | nil => simp [mass]
  | cons a rows ih =>
    rw [List.flatMap_cons,mass_append_exact,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    obtain ⟨l,h⟩ := a.invoice_sum Z A S
    omega

include r in
theorem costs : (ledger Z A S rows).Cost n p A.U.length b₀ rows.length := by
  induction rows with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | cons a rows ih =>
    rw [ledger,List.length_cons]
    exact SpreadMarch.Ledger.Cost.add a.f _ (a.account Z A S r) ih

include r in
theorem cover : Billed Q W n b₀ (rows.flatMap (paid Z A S))
    (ledger Z A S rows).clip (rows.flatMap (invoice Z A S)) := by
  induction rows with
  | nil => exact ⟨fun _ _ => Nat.zero_le _,fun _ _ => by simp [targetsInto,debitTargets],
      fun _ _ => by simp [targetsInto,debitTargets]⟩
  | cons a rows ih =>
    have c := ih.add (a.billed Z A S r)
    rw [List.flatMap_cons,List.flatMap_cons,ledger]
    constructor
    · intro y hy
      rw [(targets_into_perm List.perm_append_comm Q y).length_eq]
      exact c.wq y hy
    · intro y hy
      rw [(targets_into_perm List.perm_append_comm W y).length_eq]
      exact c.ww y hy
    intro y hy
    rw [(targets_into_perm List.perm_append_comm W y).length_eq]
    exact c.qw y hy
end SpreadRow

def InsideBook (labels : List (Fin w)) (bill : List (Fin w×Nat)) := ∀ z∈bill,z.1∈labels

structure SpreadEnd (B : Z.SpreadState A k t)
    (ids : List (Z.SpreadID A)) (tr : List (Fin N)) where
  rows : List (Z.SpreadRow A S)
  idsEq : rows.map (fun a => a.i)=ids
  trEq : rows.flatMap (SpreadRow.trace Z A S)=tr
  after : List (Edge N)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits after
  pay : after.Perm (B.prior++rows.flatMap (SpreadRow.paid Z A S))
  caps : ((SpreadRow.ledger Z A S rows).add (B.ledger Z A)).Caps n d₀ p A.U.length k
  start : Fin d₀→Nat
  initial : ∀ i,start i≤21*p
  moves : List (Move d₀)
  legal : Legal start moves
  supply : ∀ e∈moves,spreadFloor d₀≤e.allowed.length ∧ e.allowed.Nodup
  small : ∀ e∈moves,AuxiliaryJ*e.weight<p
  sync : final start moves=readBook Q (rows.flatMap (SpreadRow.invoice Z A S)++B.book)
  losses : ∀ j,LossLog (targetsInto (Z.internalDebits++after) W ((Q).get j)) p j
    (rows.flatMap (SpreadRow.invoice Z A S)) (SpreadRow.ledger Z A S rows).aux ((Q).get j) moves

variable {ids : List (Z.SpreadID A)} {tr : List (Fin (m+1+p))}
  (J : SpreadEnd Z A S B ids tr)

theorem SpreadEnd.inside (hb : InsideBook Q B.book) :
    InsideBook Q (J.rows.flatMap (SpreadRow.invoice Z A S)++B.book) := by
  intro z zm
  rcases List.mem_append.mp zm with a|a
  · obtain ⟨y,_,ym⟩ := List.mem_flatMap.mp a
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp ym
    exact y.center u um
  exact hb z a

theorem SpreadEnd.total (hb : InsideBook Q B.book) :
    mass (List.finRange d₀) J.start+weight J.moves=
      mass (J.rows.flatMap (SpreadRow.invoice Z A S)) Prod.snd+mass B.book Prod.snd := by
  rw [←total_final,J.sync,read_mass S.labelND (J.inside Z A S B hb),mass_append_exact]

noncomputable def SpreadEnd.desk (r : Z.SpreadHyp A k) (covered : B.Covered Z A) (hb : InsideBook Q B.book)
    (all : t+ids.length=d₀) : Z.SpreadDesk A k where
  before := J.after
  E := B.E++J.rows.flatMap (SpreadRow.paid Z A S)
  book := J.rows.flatMap (SpreadRow.invoice Z A S)++B.book
  ledger := (SpreadRow.ledger Z A S J.rows).add (B.ledger Z A)
  stage := J.run
  oldBill := J.pay.trans (by rw [B.eq,List.append_assoc])
  accounts := by
    have count : t+J.rows.length=d₀ := by simpa only [←J.idsEq,List.length_map] using all
    have z := (SpreadRow.costs Z A S r J.rows).join (SpreadState.balance Z A B) J.caps
    rw [count] at z;exact z
  cover := covered.add (SpreadRow.cover Z A S r J.rows)
  cap := by
    have fit : t+J.rows.length=d₀ := by simpa only [←J.idsEq,List.length_map] using all
    have t0 : 0<d₀ := by have := r.rates.active;have := S.positive;omega
    have sum : mass (List.finRange d₀) J.start+weight J.moves≤101*p*d₀ := by
      rw [J.total Z A S B hb,←fit,Nat.mul_add,Nat.add_comm]
      have cost := B.journal.qMass
      have upper := (SpreadRow.invoice_bounds Z A S J.rows).2
      have lt := Nat.div_le_self p AuxiliaryJ
      exact Nat.add_le_add (by rw [Nat.mul_assoc] at cost ⊢;omega) (Nat.le_trans upper (Nat.mul_le_mul_right _ (by omega)))
    have pp := S.positive
    have cap := interior_cap J.legal t0 (fun i => Nat.le_trans (J.initial i) (by omega)) sum
      (fun e em => by have h := J.small e em;unfold AuxiliaryJ at h;omega)
      (fun e em => ⟨by have h := (J.supply e em).1;unfold spreadFloor at h;omega,(J.supply e em).2⟩)
    intro y ym
    obtain ⟨i,rfl⟩ := List.get_of_mem ym
    rw [J.sync] at cap
    exact cap i

end BHPT.SmallCore.Regular.Layout

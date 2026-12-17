module
public import BHPT.SmallCoreSpreadEnd

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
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

theorem empty_end : Nonempty (SpreadEnd Z A S B [] []) := by
  refine ⟨⟨[],rfl,rfl,B.prior,B.stage,by simp, (B.balance Z A).toCaps,readBook Q B.book,
    fun i => B.journal.qCap _,[],.done _,by simp,by simp,rfl,?_⟩⟩
  intro i
  exact ⟨0,by simp, Nat.zero_le _⟩

variable {tr rest : List (Fin (m+1+p))} (C : SpreadReceipt Z A S B hx tr)
  {tail : List (Z.SpreadID A)} (J : SpreadEnd Z A S C.stop tail rest)
  (H : C.stop.Covered Z A) (inside : InsideBook (spreadLabels Z A) C.stop.book)
  (room : t+1+tail.length=(spreadLabels Z A).length)
local notation "T₀" => (Z.exceptionalFamily x)
noncomputable abbrev continuationDesk := J.desk Z A S C.stop r H inside room

variable (M : MiddleReceipt Z A S B hx (continuationDesk Z A S r B hx C J H inside room) C)
noncomputable def middleRow : Z.SpreadRow A S := ⟨⟨x,hx⟩,M.out,M.center,M.donor⟩

local notation "a₀" => (middleRow Z A S r B hx C J H inside room M)
local notation "K₀" => (continuationDesk Z A S r B hx C J H inside room)

theorem rejoin_payment :
    M.after.Perm (B.prior++((a₀).paid Z A S++J.rows.flatMap (SpreadRow.paid Z A S))) := by
  have nd := (List.nodup_append.mp (M.run.disjoint Z Z.internal_debits_nodup)).2.1
  have pre := J.pay
  rw [C.log] at pre
  rw [←List.append_assoc]
  exact rejoin C.f M.out pre M.pay nd M.keep (List.subset_append_right _ _)

theorem rejoin_caps :
    ((SpreadRow.ledger Z A S (a₀::J.rows)).add (B.ledger Z A)).Caps n d₀ p A.U.length k := by
  let old := finalLive [] (occ Z A S hx)
  let fresh := (still Z A S hx).reverse.map Prod.fst
  have money : C.stop.ledger Z A=
      (SpreadMarch.Ledger.freshCharge C.f W d₀ (spreadRoot Z A hx) (auxList Z A S hx)
        (S.source x hx).chosen).add (B.ledger Z A) := by
    unfold SpreadState.ledger;rw [C.donorInvoice,C.clipInvoice,C.childInvoice];rfl
  have joint := (a₀).account Z A S r
  have new := middle_account Z A S r hx (live:=fresh) (List.subset_append_left _ _)
    (List.nodup_append.mp joint.nd).1
  have caps := SpreadMarch.Ledger.Caps.step (delta (first:=old) (extra:=fresh) M.out)
    (spreadRoot Z A hx) new (K₀).accounts.toCaps M.guard
  apply caps.perm
  change SpreadMarch.Ledger.Perm
    ((SpreadMarch.Ledger.freshCharge (delta (first:=old) (extra:=fresh) M.out) W d₀
      (spreadRoot Z A hx) (auxList Z A S hx) (S.source x hx).chosen).add
      ((SpreadRow.ledger Z A S J.rows).add (C.stop.ledger Z A))) _
  rw [money,SpreadRow.ledger]
  exact SpreadMarch.Ledger.resume_perm C.f M.out M.keep W d₀ _ _ _ _ _

theorem orig_kept (u) (hu : u∈centers Z A S hx) : M.out.image u=C.f.image u := by
  apply M.keep u
  rw [finalLive,List.map_reverse,List.append_nil,List.mem_reverse,occ,spread_move_sites]
  exact (List.mem_filter.mp hu).1

theorem rejoin_sync :
    final J.start (J.moves++M.tape)=
      readBook Q (((a₀).invoice Z A S++J.rows.flatMap (SpreadRow.invoice Z A S))++B.book) := by
  have inj := book_update Q S.labelND M.out.image (tipCount T₀) _ _ M.place M.price
  rw [final_append,J.sync,inj]
  let old := (centers Z A S hx).map (fun u => (C.f.image u,tipCount T₀ u))
  let more := (nowSites Z A S hx).map (fun u => (M.out.image u,tipCount T₀ u))
  have eq : ((a₀).invoice Z A S).Perm (more++old) := by
    change ((centers Z A S hx++nowSites Z A S hx).map (fun u => (M.out.image u,tipCount T₀ u))).Perm _
    rw [List.map_append]
    apply List.Perm.trans List.perm_append_comm
    apply List.Perm.append_left
    exact List.Perm.of_eq (List.map_congr_left (fun u h => by
      rw [orig_kept Z A S r B hx C J H inside room M u h]))
  rw [C.invoice]
  funext i
  exact capped_perm ((regroup (show more++old=more++old from rfl)
    B.book (J.rows.flatMap (SpreadRow.invoice Z A S))).trans
      ((eq.symm.append_right _).append_right _)) _

theorem rejoin_losses (j : Fin d₀) :
    LossLog (targetsInto (Z.internalDebits++M.after) W ((Q).get j)) p j
      ((a₀).invoice Z A S++J.rows.flatMap (SpreadRow.invoice Z A S))
      (SpreadRow.ledger Z A S (a₀::J.rows)).aux ((Q).get j) (J.moves++M.tape) := by
  have same := targets_into_perm (M.pay.append_left Z.internalDebits) W ((Q).get j)
  apply LossLog.perm _ same.symm
  apply LossLog.widen
    (LossLog.add (J.losses j) (M.loss j))
  apply target_sub
  rw [←List.append_assoc]
  exact List.sublist_append_left _ _

theorem concatenate {s : Fin d→Nat} {l t : List (Move d)} (a : Legal s l)
    (b : Legal (final s l) t) : Legal s (l++t) := by
  induction a with
  | done => exact b
  | step s e L h min _ ih => exact .step _ _ _ h min (ih b)

theorem rejoin_legality : Legal J.start (J.moves++M.tape) := by
  have late : Legal (final J.start J.moves) M.tape := by rw [J.sync];exact M.legal
  exact concatenate J.legal late

theorem rejoin_end (M : MiddleReceipt Z A S B hx (continuationDesk Z A S r B hx C J H inside room) C) :
    Nonempty (SpreadEnd Z A S B (⟨x,hx⟩::tail) (tr++rest)) := by
  let a := middleRow Z A S r B hx C J H inside room M
  refine ⟨⟨a::J.rows,?_,?_,M.after,M.run,rejoin_payment Z A S r B hx C J H inside room M,
    rejoin_caps Z A S r B hx C J H inside room M,J.start,J.initial,J.moves++M.tape,
    rejoin_legality Z A S r B hx C J H inside room M,?_,?_,
    rejoin_sync Z A S r B hx C J H inside room M,rejoin_losses Z A S r B hx C J H inside room M⟩⟩
  · rw [List.map_cons,J.idsEq];rfl
  · rw [List.flatMap_cons,J.trEq]
    have eq : a.trace Z A S=tr := by
      rw [←C.hits]
      exact List.map_congr_left (orig_kept Z A S r B hx C J H inside room M)
    rw [eq]
  · intro e em
    exact (List.mem_append.mp em).elim (J.supply e) (M.supply e)
  intro e em
  rcases List.mem_append.mp em with h|h
  · exact J.small e h
  have mem := List.mem_map_of_mem (f:=Move.weight) h
  rw [M.price] at mem
  obtain ⟨u,um,eq⟩ := List.mem_map.mp mem
  rw [←eq]
  exact (S.source x hx).eachAux u (of_decide_eq_true (List.mem_filter.mp um).2)

include r in
theorem complete_middles {ids : List (Z.SpreadID A)} (hist : SpreadHistory Z A S B ids tr)
    (covered : B.Covered Z A) (hb : InsideBook Q B.book) (all : t+ids.length=d₀) :
    Nonempty (SpreadEnd Z A S B ids tr) := by
  induction hist with
  | nil => exact empty_end Z A S _
  | @step a old i l first last recpt next ih =>
    have h := spread_receipt_cover Z A S r old i.property recpt covered
    have inside' : InsideBook Q recpt.stop.book := by
      rw [recpt.invoice]
      intro z zm
      rcases List.mem_append.mp zm with y|y
      · obtain ⟨u,um,rfl⟩ := List.mem_map.mp y
        exact (recpt.center u um).1
      exact hb z y
    have room' : a+1+l.length=d₀ := by rw [List.length_cons] at all;omega
    obtain ⟨tailDone⟩ := ih h inside' room'
    obtain ⟨M⟩ := resume_offer Z A S r old i.property
      (continuationDesk Z A S r old i.property recpt tailDone h inside' room') recpt
    exact rejoin_end Z A S r old i.property recpt tailDone h inside' room' M

section Endgame
variable (tips : List (Fin (m+1+p)×Nat))
  (size : mass tips Prod.snd+4*n*(spreadLabels Z A).length≤tipStop n*(Z.restLabels.length/100))
  (cap : ∀ y,forestLoad tips y≤tipStop n+k/2)

theorem initial_cover : (spread_begin Z A tips size cap).Covered Z A :=
  ⟨fun _ _ => Nat.zero_le _,fun _ _ => by simp [spread_begin,targetsInto,debitTargets],
   fun _ _ => by simp [spread_begin,targetsInto,debitTargets]⟩

theorem initial_support : InsideBook Q (spread_begin Z A tips size cap).book := by
  intro z h;cases h

variable {trace : List (Fin (spreadLabels Z A).length)}
  (Y : SpreadEnd Z A S (spread_begin Z A tips size cap) (spreadLabels Z A).attach
    (trace.map (spreadLabels Z A).get))

include r in
theorem final_omitted (tiny : 10^30*b₀≤n) (j : Fin d₀) :
    (omitted Y.moves (allowedAt j):Rat)≤(p:Rat)/20000*(d₀:Rat) := by
  let start := spread_begin Z A tips size cap
  let D₁ := Y.desk Z A S start r (initial_cover Z A tips size cap) (initial_support Z A tips size cap)
    (by simp)
  have yq := List.get_mem Q j
  have a := D₁.cap _ yq
  have c := D₁.accounts.aux
  have u := D₁.cover.qw _ yq
  change forestLoad (Y.rows.flatMap (SpreadRow.invoice Z A S)++[]) _≤_ at a
  change ∀ z,forestLoad ((SpreadRow.ledger Z A S Y.rows).aux++[]) z≤_ at c
  change n*(targetsInto ([]++Y.rows.flatMap (SpreadRow.paid Z A S)) W _).length≤
    100*b₀*forestLoad (Y.rows.flatMap (SpreadRow.invoice Z A S)++[]) _ at u
  rw [List.append_nil] at a
  simp only [List.append_nil] at c
  rw [List.nil_append,List.append_nil] at u
  apply (Y.losses j).finish r.scale.npos tiny r.rates.active a
  · rw [(targets_into_perm (Y.pay.append_left _) W ((Q).get j)).length_eq,←List.append_assoc,
      target_into_append]
    change n*(targetsInto (Z.internalDebits++A.last) W ((Q).get j)++_).length≤_
    rw [Z.native_spread_reverse_stock A yq r.real r.rates.active,List.nil_append]
    exact u
  intro z
  have := c z
  omega

include r in
theorem columns (tiny : 10^30*b₀≤n) :
    ∀ j : Fin d₀,100*(p:Rat)-(p:Rat)/1000≤
      (forestLoad (Y.rows.flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat) ∧
      (forestLoad (Y.rows.flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤100*(p:Rat)+(p:Rat)/1000 := by
  have h := Y.sync
  change final Y.start Y.moves=readBook Q (Y.rows.flatMap (SpreadRow.invoice Z A S)++[]) at h
  rw [List.append_nil] at h
  change ∀ j,100*(p:Rat)-(p:Rat)/1000≤
      (readBook Q (Y.rows.flatMap (SpreadRow.invoice Z A S)) j:Rat) ∧
      (readBook Q (Y.rows.flatMap (SpreadRow.invoice Z A S)) j:Rat)≤100*(p:Rat)+(p:Rat)/1000
  rw [←h]
  have len : Y.rows.length=d₀ := by simpa only [List.length_attach, List.length_map] using congrArg List.length Y.idsEq
  have cnt := Y.total Z A S _ (initial_support Z A tips size cap)
  change _=mass (Y.rows.flatMap (SpreadRow.invoice Z A S)) Prod.snd at cnt
  have bounds := SpreadRow.invoice_bounds Z A S Y.rows
  rw [len,←cnt] at bounds
  apply spread_greedy_band Y.legal _ p _ _ _ _ _ _ (final_omitted Z A S r tips size cap Y tiny)
  · have := r.rates.active;have := S.large;omega
  · intro i;exact_mod_cast Y.initial i
  · exact_mod_cast bounds.1
  · have a := Rat.natCast_le_natCast.mpr bounds.2
    rw [Rat.natCast_mul,Rat.natCast_add (100*p) (p/AuxiliaryJ),Rat.natCast_mul 100 p,
      show ((100:Nat):Rat)=100 by decide] at a
    apply Rat.le_trans a
    apply Rat.mul_le_mul_of_nonneg_right _ Rat.natCast_nonneg
    apply Rat.add_le_add_left.mpr
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<1000000)
    rw [Rat.div_mul_cancel (by decide)]
    have red : p/AuxiliaryJ*1000000≤p := by unfold AuxiliaryJ;omega
    exact_mod_cast red
  · intro e em
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<10000)
    rw [Rat.div_mul_cancel (by decide)]
    have small := Y.small e em
    have a : e.weight*10000≤p := by unfold AuxiliaryJ at small;omega
    exact_mod_cast a
  · intro e em;have l := (Y.supply e em).1;unfold spreadFloor at l;omega
  exact fun e em => (Y.supply e em).2

include r in
theorem full_spread_band (tiny : 10^30*b₀≤n) :
    ∃ tr : List (Fin d₀),∃ Y : SpreadEnd Z A S (spread_begin Z A tips size cap) (Q).attach
      (tr.map (Q).get),
      (∀ j : Fin d₀,100*(p:Rat)-(p:Rat)/1000≤
        (forestLoad (Y.rows.flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat) ∧
        (forestLoad (Y.rows.flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤100*(p:Rat)+(p:Rat)/1000) ∧
      ∀ I Y : List (Fin d₀),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤d₀/2→
        19/100*10000*(I.length:Rat)≤
          (SampleFactorial.originalHits (sampleTable Z A S (Q).attach) tr I
            (SampleFactorial.complementary Y)).sum := by
  obtain ⟨tr,⟨hist⟩,expand⟩ := native_spread_expand Z A S r tips size cap
  obtain ⟨J⟩ := complete_middles Z A S r _ hist (initial_cover Z A tips size cap)
    (initial_support Z A tips size cap) (by simp)
  exact ⟨tr,J,columns Z A S r tips size cap J tiny,expand⟩
end Endgame
end BHPT.SmallCore.Regular.Layout

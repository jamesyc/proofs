module
public import BHPT.SmallCoreDiffuseTerminalBook

@[expose] public section

/-! Project the *actual* accepted walk to the deterministic type in
one cell. A skipped visit is represented by a zero-weight singleton;
this preserves every prefix and suffix index. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21) (tag : Bool)
variable {large : 462≤b} {mask : Fin b→Fin b→Bool}

def collapse (L : 462≤b) (j : Fin 21) (x : Fin b) : Fin (cellSize b j) :=
  if h : label x=j then Fin.cast (congrArg (cellSize b) h) (localIndex x) else ⟨0,cell_pos b L j⟩

theorem collapse_left (L : 462≤b) (j : Fin 21) (x : Fin b) (same : label x=j) :
    location b j (collapse L j x)=x := by
  unfold collapse
  rw [dite_eq_left same]
  subst j
  apply Fin.ext
  change 21*(x.val/21)+x.val%21=x.val
  omega

theorem collapse_right (L : 462≤b) (j : Fin 21) (a : Fin (cellSize b j)) :
    collapse L j (location b j a)=a := by
  rw [collapse,dite_eq_left (location_label b j a)]
  exact localIndex_location _ _ (location_label b j a)

theorem offered_here (s : Task F 21 3) (E : Ledger F 3) (m : Mode b) (x : Fin b)
    (yes : x∈options (postLayout b large mask) m E s) :
    label x=s.read.pool ∧ mask s.read.guest x=true := by
  have g := option_in_mask _ _ _ _ _ yes
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp g).1,(Bool.and_eq_true_iff.mp g).2⟩

theorem collapse_list (L : 462≤b) (j : Fin 21) (l : List (Fin b))
    (all : ∀ x∈l,label x=j) :
    (l.map (collapse L j)).map (location b j)=l := by
  rw [List.map_map]
  exact Eq.trans (List.map_congr_left (fun x xm => collapse_left L j x (all x xm))) (List.map_id _)

theorem collapse_nd (L : 462≤b) (j : Fin 21) (l : List (Fin b))
    (all : ∀ x∈l,label x=j) (nd : l.Nodup) : (l.map (collapse L j)).Nodup := by
  have p : ((l.map (collapse L j)).map (location b j)).Nodup := by rwa [collapse_list _ _ _ all]
  exact List.Pairwise.of_map _ (fun _ _ ne eq => ne (congrArg _ eq)) p

theorem collapse_iff (L : 462≤b) (j : Fin 21) (l : List (Fin b))
    (all : ∀ x∈l,label x=j) (y : Fin (cellSize b j)) :
    y∈l.map (collapse L j)↔location b j y∈l := by
  constructor
  · intro ym
    have m := List.mem_map_of_mem (f:=location b j) ym
    rwa [collapse_list _ _ _ all] at m
  · intro m
    exact List.mem_map.mpr ⟨_,m,collapse_right L j y⟩

noncomputable def localMove
    {m : Mode b} {policy : Policy (postLayout b large mask) m F 3}
    (j : Fin 21) (v : Entered policy) : Move (cellSize b j) :=
  let base := v.base
  let a : Fin (cellSize b j) := ⟨0,cell_pos b large j⟩
  if A.charged tag j base.task then
    ⟨collapse large j (v.row.labels.headD (location b j a)), A.cost tag j base.task,
     (options (postLayout b large mask) m base.before base.task).map (collapse large j)⟩
  else ⟨a,0,[a]⟩

theorem local_weight
    {m : Mode b} {policy : Policy (postLayout b large mask) m F 3}
    (j : Fin 21) (v : Entered policy) : (A.localMove tag j v).weight=A.cost tag j v.base.task := by
  by_cases h : A.charged tag j v.base.task=true <;> simp [localMove,h,cost]

theorem local_allowed
    {m : Mode b} {policy : Policy (postLayout b large mask) m F 3}
    (j : Fin 21) (v : Entered policy) (on : A.charged tag j v.base.task=true)
    (y : Fin (cellSize b j)) : y∈(A.localMove tag j v).allowed↔location b j y∈
      options (postLayout b large mask) m v.base.before v.base.task := by
  simp only [localMove,on,ite_true]
  have same := of_decide_eq_true (Bool.and_eq_true_iff.mp on).2
  exact collapse_iff _ _ _ (fun x xm => (offered_here _ _ _ x xm).1.trans same) _

def seedAt (tag : Bool) (X : Ledger F 3) (x : Fin b) : Nat := if tag then X.usage 1 x else 0

noncomputable def localBill (X : Ledger F 3) (j : Fin 21) (E : Ledger F 3) (L : List (Task F 21 3))
    (y : Fin (cellSize b j)) :=
  seedAt tag X (location b j y)+A.goodBook E L (A.flag tag) (location b j y)

private theorem snoc_history {P : SampleFactorial.PoolLayout b 21} {m : Mode b}
    {S E : Ledger F 3} {L : List (Task F 21 3)} {xs : List (Fin b)}
    (tr : Trace P m S L xs E) (k : Task F 21 3) (ok : ready P m E k)
    (a : {x // x∈options P m E k}) :
    Trace P m S (L++[k]) (xs++[a.val]) (next P m E k ok a) := by
  induction tr with
  | done => exact .step _ _ _ ok a _ _ (.done _)
  | step S t T fit x history endS tail ih =>
    exact .step S t (T++[k]) fit x (history++[a.val]) _ (ih ok a)

private theorem native_shift (X : Ledger F 3) (s : Task F 21 3)
    (kind : A.ordinaryFlag s=tag) (x : Fin b) :
    A.nativeAdjustment X s x=(seedAt tag X x:Rat)-
      (if tag then sampledMean 1 A.tasks 1 (label x) else 0) := by
  have here : location b (label x) (localIndex x)=x := by
    apply Fin.ext
    change 21*(x.val/21)+x.val%21=x.val
    omega
  unfold nativeAdjustment
  rw [kind]
  cases tag <;> simp [seedAt,ordinaryBase,sampleAdjust,sampledLoad,here,Rat.div_def] <;> grind

variable (tiny : Bool)

noncomputable def pricedPolicy (L : 462≤b) (M : Fin b→Fin b→Bool) (X : Ledger F 3)
    (H : TiltFamily b) : Policy (postLayout b L M) (.owners C.owners) F 3 :=
  choosePolicy _ _ (A.nativeKind tiny) H.weight H.positive (A.nativePrice ip X)
variable (det : (tiny && tag)=false)
include det

private theorem selected_minimal {X E : Ledger F 3} {H : TiltFamily b}
    {L : List (Task F 21 3)} (seen : A.seenTasks ip E=L)
    (s : Task F 21 3) (ok : ready (postLayout b large mask) (.owners C.owners) E s)
    (row : Row (postLayout b large mask) (.owners C.owners) E s)
    (sound : row=A.pricedPolicy ip tiny large mask X H E s ok)
    (x : {x // x∈row.labels}) (j : Fin 21) (on : A.charged tag j s=true) :
    row.labels=[x.val] ∧ ∀ y∈options (postLayout b large mask) (.owners C.owners) E s,
      seedAt tag X x.val+A.goodBook E L (A.flag tag) x.val≤
        seedAt tag X y+A.goodBook E L (A.flag tag) y := by
  obtain ⟨flags,_⟩ := Bool.and_eq_true_iff.mp on
  obtain ⟨other,go⟩ := Bool.and_eq_true_iff.mp flags
  have off : A.ordinaryFlag s=tag := by
    cases tag <;> simpa [flag,otherFlag] using other
  have how : A.nativeKind tiny s=.least := by simp [nativeKind,go,off,det]
  have singleton : row=Row.least ok (A.nativePrice ip X E s) := by
    rw [sound,pricedPolicy,choosePolicy,how]
  have here := Eq.mp (congrArg (fun l => x.val∈l) (congrArg Row.labels singleton)) x.property
  refine ⟨?_,?_⟩
  · refine Eq.trans (congrArg Row.labels singleton) ?_
    change [(Row.minimum ok (A.nativePrice ip X E s)).val]=[x.val]
    exact congrArg (fun u => [u]) (List.mem_singleton.mp here).symm
  · intro y ym
    have min := Row.least_balanced ok _ _ here y ym
    have eq : (fun t => A.ordinaryFlag t==A.ordinaryFlag s)=A.flag tag := by
      funext z
      cases tag <;> cases a : A.ordinaryFlag z <;> simp [flag,otherFlag,a,off]
    have same := (offered_here s E _ x.val (row.legal x.val x.property)).1.trans
      (offered_here s E _ y ym).1.symm
    unfold nativePrice at min
    rw [eq,seen,A.native_shift tag X s off,A.native_shift tag X s off,same] at min
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_add,Rat.natCast_add]
    grind

private theorem local_step {X E : Ledger F 3} {H : TiltFamily b}
    {L : List (Task F 21 3)} {xs : List (Fin b)}
    (trace : Trace (postLayout b large mask) (.owners C.owners) (A.carriedLedger ip X) L xs E)
    (seen : A.seenTasks ip E=L)
    (s : Task F 21 3) (ok : ready (postLayout b large mask) (.owners C.owners) E s)
    (row : Row (postLayout b large mask) (.owners C.owners) E s)
    (sound : row=A.pricedPolicy ip tiny large mask X H E s ok)
    (x : {x // x∈row.labels}) (j : Fin 21) :
    let e := A.localMove tag j (policy:=A.pricedPolicy ip tiny large mask X H) ⟨⟨E,s,ok⟩,row,sound⟩
    e.host∈e.allowed ∧ (∀ y∈e.allowed,A.localBill tag X j E L e.host≤A.localBill tag X j E L y) ∧
    update (A.localBill tag X j E L) e=
      A.localBill tag X j (next (postLayout b large mask) (.owners C.owners) E s ok (row.lift x)) (L++[s]) := by
  let data := row.legal x.val x.property
  have addr := (offered_here _ _ _ _ data).1
  have pay (y : Fin (cellSize b j)) := A.goodBook_update trace (A.flag tag) s ok (row.lift x) (location b j y)
  by_cases on : A.charged tag j s=true
  · obtain ⟨single,minimal⟩ := A.selected_minimal ip tag tiny det seen s ok row sound x j on
    obtain ⟨flags,pool⟩ := Bool.and_eq_true_iff.mp on
    have key := of_decide_eq_true pool
    have pos := addr.trans key
    simp only [localMove,on,ite_true,single,List.headD_cons]
    refine ⟨List.mem_map_of_mem data,?_,?_⟩
    · intro y ym
      unfold localBill
      rw [collapse_left _ _ _ pos]
      exact minimal _ ((collapse_iff _ _ _ (fun a am => (offered_here _ _ _ a am).1.trans key) y).mp ym)
    · funext y
      have eq : x.val=location b j y↔y=collapse large j x.val := by
        constructor
        · intro h; rw [h,collapse_right]
        · intro h; rw [h,collapse_left _ _ _ pos]
      unfold localBill update
      rw [pay]
      simp [Row.lift,flags,eq,cost,on,Nat.add_assoc]
  · simp only [localMove,ite_eq_right on]
    refine ⟨List.mem_singleton_self _,?_,?_⟩
    · intro y hy
      rw [List.mem_singleton.mp hy]
      exact Nat.le_refl _
    · funext y
      have failed : ¬(A.flag tag s && A.goodFlagNative s && decide (x.val=location b j y))=true := by
        intro yes
        obtain ⟨flags,atY⟩ := Bool.and_eq_true_iff.mp yes
        have eq := of_decide_eq_true atY
        rw [eq,location_label] at addr
        exact on (Bool.and_eq_true_iff.mpr ⟨flags,decide_eq_true addr.symm⟩)
      unfold localBill update
      rw [pay]
      simp only [Row.lift]
      simp only [ite_self]
      split
      · rename_i h; exact False.elim (failed h)
      · rfl
theorem local_walk {X : Ledger F 3} {st : List (Fin b)} {H : TiltFamily b}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    {S : Ledger F 3} {L : List (Task F 21 3)} {run : Run b L.length} {dummy : Fin b}
    (D : Walk (postLayout b large mask) (.owners C.owners) dummy (A.nativeStop ip tiny)
      (A.pricedPolicy ip tiny large mask X H) S L run)
    (word : List (Fin b)) (reach : run.Reached word) (safe : A.nativeStop ip tiny (D.realized word)=false)
    {W : List (Task F 21 3)} {xs : List (Fin b)}
    (history : Trace (postLayout b large mask) (.owners C.owners) (A.carriedLedger ip X) W xs S)
    (split : A.postTasks ip=W++L) (j : Fin 21) :
    RegularGreedy.Legal (A.localBill tag X j S W) ((D.entered word).map (A.localMove tag j)) ∧
    final (A.localBill tag X j S W) ((D.entered word).map (A.localMove tag j))=
      A.localBill tag X j (D.realized word) (A.postTasks ip) := by
  induction D generalizing word W xs with
  | finish E =>
    simp only [List.append_nil] at split
    rw [split]
    exact ⟨.done _,rfl⟩
  | frozen E L stop =>
    change A.nativeStop ip tiny E=false at safe
    rw [safe] at stop
    contradiction
  | move E s L alive ok row sound rest steps ih =>
    cases reach with
    | @step _ _ _ _ _ x r entered =>
      simp only [Walk.entered,Walk.realized,dite_eq_left x.property,List.map_cons] at safe ⊢
      have seen := A.seenTasks_eq ip sample history split
      obtain ⟨yes,minimal,price⟩ := A.local_step ip tag tiny det history seen s ok row sound x j
      have add := snoc_history history s ok (row.lift x)
      have join : A.postTasks ip=(W++[s])++L := by simpa only [List.append_assoc,List.singleton_append] using split
      obtain ⟨pay,eq⟩ := ih x r entered safe add join
      refine ⟨.step _ _ _ yes minimal ?_,?_⟩
      · rw [price]; exact pay
      · rw [←price] at eq
        exact eq

omit det

namespace Bench
variable (W : Bench C T R d)

noncomputable abbrev rows := W.D.walk.entered W.word
noncomputable def moves (j : Fin 21) := W.rows.map (W.plan.localMove W.tag j)
def seed (j : Fin 21) (x : Fin (cellSize b j)) := seedAt W.tag W.X (location b j x)

noncomputable def raw (x : Fin b) : Rat :=
  (W.plan.goodBook (W.D.walk.realized W.word) (W.plan.postTasks W.ip) (W.plan.flag W.tag) x:Rat)
noncomputable def adjusted (x : Fin b) : Rat := (seedAt W.tag W.X x:Rat)+W.raw x

theorem moves_legal (j : Fin 21) :
    RegularGreedy.Legal (W.seed j) (W.moves j) ∧
    final (W.seed j) (W.moves j)=
      W.plan.localBill W.tag W.X j (W.D.walk.realized W.word) (W.plan.postTasks W.ip) := by
  have law := W.plan.local_walk W.ip W.tag W.tiny W.deterministic (H:=W.tilt)
    W.sample W.D.walk W.word W.reach W.safe (.done _) rfl j
  have e : W.plan.localBill W.tag W.X j (W.plan.carriedLedger W.ip W.X) []=W.seed j := by
    funext x
    exact Nat.add_zero _
  rw [e] at law
  exact law

theorem moves_bill (j : Fin 21) (x : Fin (cellSize b j)) :
    (final (W.seed j) (W.moves j) x:Rat)=W.adjusted (location b j x) := by
  rw [(W.moves_legal j).2,localBill,Rat.natCast_add]
  rfl

theorem raw_bill (j : Fin 21) (x : Fin (cellSize b j)) :
    (final (fun _ => 0) (W.moves j) x:Rat)=W.raw (location b j x) := by
  have eq := W.moves_bill j x
  rw [final_shift,Rat.natCast_add,adjusted,seed] at eq
  grind

end Bench

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan

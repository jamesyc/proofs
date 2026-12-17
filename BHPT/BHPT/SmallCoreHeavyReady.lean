module
public import BHPT.SmallCoreHeavyPressure

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}

theorem history_join
    {Q : SampleFactorial.PoolLayout b p} {m : Mode b} {X E D : Ledger F r}
    {L K : List (Task F p r)} {xs ys : List (Fin b)}
    (a : Trace Q m X L xs E) (b : Trace Q m E K ys D) :
    Trace Q m X (L++K) (xs++ys) D := by
  induction a with
  | done => exact b
  | step S t rest ro selected x finish tail ih =>
    exact .step S t (rest++K) ro selected (x++ys) D (ih b)

theorem Source.everywhere (A : Source F T R) (s : Task F 1 4) :
    s.base A.layout=List.finRange b := by
  have e : s.read.pool=0 := Fin.ext (by omega)
  apply List.filter_eq_self.mpr
  intro x _
  change decide ((0:Fin 1)=s.read.pool) && true = true
  rw [e]
  rfl

theorem Source.tiny_limit (A : Source F T R) : precision R≤(1:Rat)/1000000 :=
  Rat.le_trans A.small (by decide +kernel)

theorem Source.can_add (A : Source F T R) (s : Task F 1 4)
    {X : Ledger F 4} {a : Fin b} (ok : a∈options A.layout .directed X s) :
    a∉LoadCaps.guard X.usage s.active s.cap :=
  ((X.block.allowed_iff _ _ _ _ _ _).mp ok).2.2.2.1

theorem Source.sample_update (A : Source F T R) (i : Fin b) (u : Fin (F i).order)
    (um : u∈A.unplaced i) (B : Bank 4 b)
    (old : ∀ x,(B 3 x:Rat)≤(11:Rat)/1000*exactMean F)
    (a : Fin b) (ok : a∉LoadCaps.guard B (A.task true i u).active (A.task true i u).cap) :
    ∀ x,((updated B a (A.task true i u).increment) 3 x:Rat)≤(11:Rat)/1000*exactMean F := by
  intro x
  by_cases h : x=a
  · subst x
    rw [selected_increment,Rat.natCast_add]
    have z : (A.task true i u).increment 3=(if A.ok i u then tipCount (F i) u else 0) := rfl
    rw [z]
    split
    next good =>
      have active : (3:Fin 4)∈(A.task true i u).active := by simp [task,good]
      have cap : B 3 a≤floorCap (exactMean F/100) :=
        Nat.le_of_not_gt (fun g => ok ((guard_iff _ _ _ _).mpr ⟨3,active,g⟩))
      have t := A.t0
      have fp : 0≤(exactMean F/100).floor := Rat.le_floor_iff.mpr (by push_cast;grind)
      have bound := Rat.natCast_le_natCast.mpr cap
      unfold floorCap at bound
      rw [←Rat.intCast_natCast ((exactMean F/100).floor.toNat),Int.toNat_of_nonneg fp] at bound
      have c := Rat.le_trans bound (Rat.floor_le _)
      have fee := A.small_site i u um
      have lim := Rat.mul_le_mul_of_nonneg_right A.tiny_limit (Rat.le_of_lt t)
      grind
    next => simpa [Rat.add_zero] using old a
  · simpa [updated,h,Ne.symm h] using old x

namespace Phases
variable (P : Phases A)

theorem next_ready {L K : List (Task F 1 4)} {X : Ledger F 4} {xs : List (Fin b)}
    (tag : Bool) (i : Fin b) (u : Fin (F i).order)
    (cut : P.all=L++A.task tag i u::K) (early : tag=true→L⊆P.stream true)
    (tr : Trace A.layout .directed A.start L xs X)
    (caps : A.Caps X.usage) (cost : ∀ x,(X.usage 3 x:Rat)≤4*exactMean F) :
    ready A.layout .directed X (A.task tag i u) := by
  have sub : L⊆P.all := by rw [cut];exact List.subset_append_left _ _
  obtain ⟨live,users,degree⟩ := A.physical_pressure P tr sub caps cost
  have charge := A.small_overloads P tr sub tag early i u
  have d := tr.predecessor_cap_from_trace i (A.root i) u
    (fun a am eq => (P.before_task cut a am eq).2)
  have len : (X.block.predecessorNames i u).length≤2001+2*R^2 :=
    Nat.le_trans d (by change (A.seed.live i).length + 1 ≤ _;have h:=A.roles i;omega)
  let s := A.task tag i u
  refine ⟨P.fresh cut tr,?_⟩
  have ordinary := X.block.paper_side_offer i u .directed (s.base A.layout)
    (LoadCaps.guard X.usage s.active s.cap) (s.base_nodup _) R T b A.big A.micro
    (fun j => Nat.le_trans (X.block.occupied_core_count live j) (A.cores j)) users
    (by intro O e;cases e) len degree
  apply sampled_offer_floor X.block i u .directed (s.base A.layout)
    (LoadCaps.guard X.usage s.active s.cap) R b A.big 1 (by decide +kernel) _ charge ordinary
  rw [A.everywhere,List.length_finRange]
  have z : 0≤(b:Rat) := Rat.natCast_nonneg
  grind

end Phases
end BHPT.SmallCore.Heavy

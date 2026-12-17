module
public import BHPT.SmallCoreHeavyGuards

@[expose] public section

/-! Degree, occupancy and child budgets on the same physical prefix,
including the actual seed even when its core is a singleton. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat}
namespace Source
variable (A : Source F T R)
include A

theorem degree_initial (x : Fin b) : A.seed.coreDegreeLoad x ≤ (2*R^2)*T := by
  have fee (i : Fin b) : mass (A.seed.liveAt x i) (F i).coreGraph.degree ≤
      (if i∈A.seed.usersOf x then T else 0) := by
    by_cases h : i∈A.seed.usersOf x
    · rw [ite_eq_left h]
      have lt := LoadCaps.mass_monotone (A.seed.liveAt x i) _ (fun _ => T)
        (fun u _ => A.degree_bound i u)
      rw [mass_const] at lt
      exact Nat.le_trans lt (by have s := Nat.mul_le_mul_left T (A.seed.liveAt_single x i)
                                simpa only [Nat.mul_one] using s)
    · have e : A.seed.liveAt x i=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u um
        have v := List.mem_filter.mp um
        exact h ((A.seed.users_iff _ _).mpr (List.mem_map.mpr ⟨u,v.1,of_decide_eq_true v.2⟩))
      simp [e,h,mass]
  have h := LoadCaps.mass_monotone (List.finRange b) _ _ (fun i _ => fee i)
  rw [RegularGreedy.indicator_mass (A.seed.usersOf x) ((List.nodup_finRange _).filter _) T,Nat.mul_comm T] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (A.users x))

theorem users_charged {S : State F} (x : Fin b) (live : S.LiveCore)
    (kept : A.seed.KeepsOriginal S) :
    (S.usersOf x).length≤(A.seed.usersOf x).length+S.coreDegreeLoad x := by
  have fee (i : Fin b) : (if i∈S.usersOf x then 1 else 0)≤
      (if i∈A.seed.usersOf x then 1 else 0)+mass (S.liveAt x i) (F i).coreGraph.degree := by
    by_cases si : i∈S.usersOf x
    · by_cases old : i∈A.seed.usersOf x
      · simp [si,old]
      obtain ⟨u,um,xu⟩ := List.mem_map.mp ((S.users_iff x i).mp si)
      have un : u∉A.seed.live i := fun fixed => old ((A.seed.users_iff x i).mpr
        (List.mem_map.mpr ⟨u,fixed,(kept _ _ fixed).2.symm.trans xu⟩))
      have d := A.positive_degree i u (live _ _ um) un
      have h : u∈S.liveAt x i := List.mem_filter.mpr ⟨um,decide_eq_true xu⟩
      have bound := S.liveAt_single x i
      obtain ⟨W,Y,X⟩ := List.append_of_mem h
      rw [X] at bound ⊢
      simp only [List.length_append,List.length_cons] at bound
      have w0 : W=[] := List.eq_nil_of_length_eq_zero (by omega)
      have y0 : Y=[] := List.eq_nil_of_length_eq_zero (by omega)
      simpa [mass,w0,y0,si,old] using (show 1 ≤ (F i).coreGraph.degree u from d)
    · simp [si]
  have h := LoadCaps.mass_monotone (List.finRange b) _ _ (fun i _ => fee i)
  rw [mass_add,RegularGreedy.indicator_mass (S.usersOf x) ((List.nodup_finRange _).filter _) 1,
    RegularGreedy.indicator_mass (A.seed.usersOf x) ((List.nodup_finRange _).filter _) 1,Nat.one_mul,Nat.one_mul] at h
  exact h

theorem room : 4*R^2+10000003+4*R^4≤K R := by
  have r1 := A.r0
  have a := Nat.pow_le_pow_right r1 (by decide : 2≤4)
  have big := A.big
  have high := Nat.le_trans (by decide +kernel : 10000003≤1000000^4) (Nat.pow_le_pow_left big 4)
  have more := Nat.mul_le_mul_left (R^4) (show 9≤R by omega)
  rw [Nat.mul_comm _ 9,←Nat.pow_succ] at more
  change 9*R^4≤R^5 at more
  exact Nat.le_trans (show 4*R^2+10000003+4*R^4≤R^5 by omega)
    (Nat.pow_le_pow_right r1 (by decide : 5≤10))

theorem row_pressure (B : Bank 4 b) (caps : A.Caps B) (x : Fin b)
    (cost : (B 3 x:Rat)≤4*exactMean F) :
    B 0 x≤(10000001+4*R^4)*T ∧
    (B 1 x:Rat)+(2*R^2:Nat)*((101:Rat)/100*exactMean F)≤(K R:Rat)*exactMean F := by
  obtain ⟨d,c,_⟩ := caps x
  have r4 : 0<(R:Rat)^4 := Rat.pow_pos (Rat.natCast_pos.mpr A.r0)
  have t := A.t0
  have price := Rat.mul_pos (Rat.mul_pos r4 (Rat.natCast_pos.mpr A.T0)) (Rat.inv_pos.mpr t)
  have dd := Rat.mul_le_mul_of_nonneg_left cost (Rat.le_of_lt price)
  have cc := Rat.mul_le_mul_of_nonneg_left cost (Rat.le_of_lt r4)
  change _≤((R:Rat)^4*(T:Rat)/exactMean F)*(4*exactMean F) at dd
  rw [Rat.mul_comm 4,←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt t)] at dd
  constructor
  · apply Rat.natCast_le_natCast.mp
    push_cast
    grind
  · have pay := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr A.room) (Rat.le_of_lt t)
    have none := Rat.mul_nonneg (Rat.natCast_nonneg (a:=R^2)) (Rat.le_of_lt t)
    push_cast at pay none ⊢
    grind

theorem physical_pressure {L : List (Task F 1 4)} {X : Ledger F 4} {xs : List (Fin b)}
    (P : Phases A) (tr : Trace A.layout .directed A.start L xs X) (sub : L⊆P.all)
    (caps : A.Caps X.usage) (cost : ∀ x,(X.usage 3 x:Rat)≤4*exactMean F) :
    X.block.LiveCore ∧ (∀ x,(X.block.usersOf x).length≤K R*T) ∧
    ∀ x,X.block.used.degree x≤K R*T := by
  have live := tr.live_core A.fixed (by
    intro s sm
    obtain ⟨tag,i,u,um,rfl⟩ := P.genuine _ (sub sm)
    exact (A.off i u um).1)
  have charged := tr.charged A.charged
  have bill (x : Fin b) : X.block.coreDegreeLoad x+2*R^2≤K R*T := by
    have dx := tr.degree_charge_row 0 (D:=2*R^2*T) (by
      intro s sm
      obtain ⟨tag,i,u,um,rfl⟩ := P.genuine _ (sub sm)
      exact Nat.le_refl _) (fun y => Nat.le_trans (A.degree_initial y) (Nat.le_add_left _ _)) x
    have buy := (A.row_pressure _ caps x (cost x)).1
    have a := Nat.mul_le_mul_right T A.room
    have c := Nat.le_mul_of_pos_right (2*R^2) A.T0
    simp only [Nat.add_mul,Nat.mul_assoc] at a dx buy c
    have h := Nat.le_mul_of_pos_left T (show 0<2 by decide)
    omega
  exact ⟨live,fun x => by
    have bound := A.users_charged x live tr.keeps_original
    have u := A.users x
    have c := bill x
    omega,fun x => Nat.le_trans (X.block.used_degree_from_live charged live x)
      (Nat.le_trans (Nat.le_add_right _ _) (bill x))⟩

end Source
end BHPT.SmallCore.Heavy

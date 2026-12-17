module
public import BHPT.SmallCoreDiffuseDegree

@[expose] public section

/-! During the actual sample prefix, its good and interleaved bad
steps charge different rows of one chronological bank. Their own
guards force the depth-independent bound on the used physical degree. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs BlockEligibility Chronology LoadCaps PaperPressure

def sampleWeightCap (t : Rat) : Nat := ((t/100).floor).toNat

theorem sampleWeightCap_le (t : Rat) (t0 : 0≤t) :
    (sampleWeightCap t:Rat)≤t/100 := by
  let q : Rat := t/100
  have q0 : 0≤q :=
    Rat.mul_nonneg t0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel)))
  have f0 : 0≤q.floor := Rat.le_floor_iff.mpr (by simpa using q0)
  change (q.floor.toNat:Rat)≤q
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
  exact Rat.floor_le q

structure SampleBankRule {F : Family b} {p : Nat} (t : Rat) (T R : Nat)
    (step : Task F p 3) : Prop where
  degreeRecorded : step.increment 0=(F step.read.guest).coreGraph.degree step.original
  kind :
    (step.increment 1=tipCount (F step.read.guest) step.original ∧
      step.increment 2=0 ∧ 1∈step.active ∧ step.cap 1=sampleWeightCap t ∧
      (step.increment 1:Rat)≤t/1000 ∧
      (step.increment 0:Rat)≤((R:Rat)^4*(T:Rat)/t)*(step.increment 1:Rat)) ∨
    (step.increment 1=0 ∧ step.increment 2=step.increment 0 ∧
      2∈step.active ∧ step.cap 2=10000000*T ∧ step.increment 2≤T)

def SamplePressure {b : Nat} (B : Bank 3 b) (t : Rat) (T R : Nat) : Prop :=
  ∀ x, (B 1 x:Rat)≤(11:Rat)/1000*t ∧ B 2 x≤10000001*T ∧
    (B 0 x:Rat)≤((R:Rat)^4*(T:Rat)/t)*(B 1 x:Rat)+(B 2 x:Rat)

theorem samplePressure_start (t : Rat) (t0 : 0≤t) (T R : Nat) :
    SamplePressure (fun _ _ => 0 : Bank 3 b) t T R := by
  intro x
  refine ⟨?_,Nat.zero_le _,?_⟩
  · exact Rat.mul_nonneg (by decide +kernel) t0
  · change (0:Rat)≤_
    simp [Rat.zero_add]

theorem samplePressure_update {F : Family b} {p : Nat} {t : Rat} (t0 : 0≤t) {T R : Nat}
    {step : Task F p 3} {B : Bank 3 b} {a : Fin b}
    (before : SamplePressure B t T R)
    (row : SampleBankRule t T R step)
    (admitted : a∉guard B step.active step.cap) :
    SamplePressure (updated B a step.increment) t T R := by
  intro x
  by_cases e : x=a
  · subst x
    have notFull (j : Fin 3) (active : j∈step.active) : B j a≤step.cap j :=
      Nat.le_of_not_gt (fun full => admitted ((guard_iff _ _ _ _).mpr ⟨j,active,full⟩))
    simp only [selected_increment]
    push_cast
    obtain ⟨prev1,prev2,prev0⟩ := before a
    rcases row.kind with ⟨w,z,act,cap,jump,deg⟩ | ⟨z,de,act,cap,jump⟩
    · have hm := Rat.natCast_le_natCast.mpr (notFull 1 act)
      rw [cap] at hm
      have room := sampleWeightCap_le t t0
      refine ⟨by grind,by simpa only [z,Nat.add_zero] using prev2,?_⟩
      rw [z,Rat.natCast_ofNat,Rat.add_zero,Rat.mul_add]
      grind
    · have hm := notFull 2 act
      rw [cap] at hm
      refine ⟨by simpa only [z,Rat.natCast_ofNat,Rat.add_zero] using prev1,?_,?_⟩
      · have h := Nat.add_le_add hm jump
        rw [show 10000001 * T = 10000000*T+T from Nat.add_mul 10000000 1 T |> fun e => e.trans (by rw [Nat.one_mul])]
        exact h
      · rw [z,Rat.natCast_ofNat,Rat.add_zero,de]
        grind
  · simpa [updated,e] using before x

/-- A task records exactly the original vertex degree. The native good
test below selects its sample-weight charge, otherwise its bad-degree
charge; no pressure estimate is supplied as another task field. -/
noncomputable def sampleTask {F : Family b} {p : Nat}
    (t : Rat) (T R : Nat) (site : SampleFactorial.Site b p)
    (root u : Fin (F site.guest).order) (fixed : List (Fin (F site.guest).order)) : Task F p 3 :=
  let pass := SiteInventory.good (F site.guest) root fixed (t/(T:Rat)) ((R:Rat)^4) u
  let d := (F site.guest).coreGraph.degree u
  ⟨site,u,fun j => if j=0 then d else if j=1 then
    (if pass then tipCount (F site.guest) u else 0) else (if pass then 0 else d),
    if pass then [1] else [2],fun j => if j=1 then sampleWeightCap t else 10000000*T⟩

theorem sampleTask_rule {F : Family b} {p : Nat} (t : Rat) (t0 : 0<t)
    (T R : Nat) (T0 : 0<T)
    (site : SampleFactorial.Site b p) (root u : Fin (F site.guest).order)
    (fixed : List (Fin (F site.guest).order))
    (dCap : (F site.guest).coreGraph.degree u≤T)
    (wCap : (tipCount (F site.guest) u:Rat)≤t/1000) :
    SampleBankRule t T R (sampleTask t T R site root u fixed) := by
  constructor
  · simp [sampleTask]
  let pass := SiteInventory.good (F site.guest) root fixed (t/(T:Rat)) ((R:Rat)^4) u
  have cases : pass=true ∨ pass=false := by cases pass <;> simp
  rcases cases with yes | no
  · left
    have law := (of_decide_eq_true yes).1
    have Tk : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr T0
    have scale := Rat.mul_le_mul_of_nonneg_right law
      (Rat.mul_nonneg (Rat.le_of_lt Tk) (Rat.le_of_lt (Rat.inv_pos.mpr t0)))
    have cancel : (t/(T:Rat))*((T:Rat)/t)=1 := by
      change t/(T:Rat)*((T:Rat)*t⁻¹)=1
      rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt Tk)]
      exact Rat.mul_inv_cancel t (Rat.ne_of_gt t0)
    have bill : ((F site.guest).coreGraph.degree u:Rat)≤
        ((R:Rat)^4*(T:Rat)/t)*(tipCount (F site.guest) u:Rat) := by
      let d : Rat := ((F site.guest).coreGraph.degree u:Rat)
      let w : Rat := (tipCount (F site.guest) u:Rat)
      calc
        d = (t/(T:Rat)*((T:Rat)/t))*d := by rw [cancel,Rat.one_mul]
        _ = ((t/(T:Rat))*d)*((T:Rat)/t) := by grind
        _ ≤ (((R:Rat)^4)*w)*((T:Rat)/t) := scale
        _ = ((R:Rat)^4*(T:Rat)/t)*w := by grind
    change SiteInventory.good (F site.guest) root fixed (t/(T:Rat)) ((R:Rat)^4) u=true at yes
    simpa [sampleTask,yes,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,
      show (2:Fin 3)≠1 by decide] using And.intro wCap bill
  · right
    change SiteInventory.good (F site.guest) root fixed (t/(T:Rat)) ((R:Rat)^4) u=false at no
    simpa [sampleTask,no,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,
      show (2:Fin 3)≠1 by decide] using dCap

namespace SampleBank
variable {F : Family b} {p : Nat} {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {S E : Ledger F 3} {L : List (Task F p 3)} {xs : List (Fin b)}

theorem actual_guard_cap (run : Trace P mode S L xs E)
    (t : Rat) (t0 : 0≤t) (T R : Nat)
    (native : ∀ step∈L,SampleBankRule t T R step) (start : SamplePressure S.usage t T R) :
    SamplePressure E.usage t T R := by
  induction run with
  | done => exact start
  | step curr step rest ready a hist finish tail ih =>
    apply ih (fun s sm => native s (List.mem_cons_of_mem _ sm))
    have allowed := (curr.block.allowed_iff step.read.guest step.original mode (step.base P)
      (guard curr.usage step.active step.cap) a.val).mp a.property
    exact samplePressure_update t0 start (native step List.mem_cons_self) allowed.2.2.2.1

private theorem power_margin (R : Nat) (big : 1000000≤R) :
    R^4+10000009≤K R := by
  have r : 1≤R := by omega
  have enough : 10000009≤R^4 :=
    Nat.le_trans (by decide +kernel : 10000009≤1000000^4) (Nat.pow_le_pow_left big 4)
  have q : R^4+R^4≤R^4*R := by
    have h := Nat.mul_le_mul_left (R^4) (show 2≤R by omega)
    simpa only [Nat.mul_two] using h
  have w : R^5≤R^10 := Nat.pow_le_pow_right r (by decide)
  exact Nat.le_trans (Nat.add_le_add_left enough _) (Nat.le_trans q w)

theorem paper_sample_degree {t ρ : Rat} (C : Prepared F t ρ)
    {Q : SampleFactorial.PoolLayout b p} {R T : Nat} {W : List (Task F p 3)}
    (run : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) W xs E)
    (t0 : 0<t) (big : 1000000≤R)
    (native : ∀ s∈W,SampleBankRule t T R s)
    (site : ∀ s∈W,s.original∈(F s.read.guest).coreLabels)
    (seedCap : ∀ i u,u∈(F i).coreLabels→(F i).coreGraph.degree u≤T) (x : Fin b) :
    E.block.used.degree x≤K R*T := by
  have bound := C.used_degree_on_trace 0 run site
    (fun a hm => Nat.le_of_eq (native a hm).degreeRecorded.symm) T seedCap x
  have measured := actual_guard_cap run t (Rat.le_of_lt t0) T R native
    (samplePressure_start t (Rat.le_of_lt t0) T R) x
  rcases measured with ⟨sam,bad,degree⟩
  have A0 : 0≤(R:Rat)^4*(T:Rat)/t := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg)
    (Rat.le_of_lt (Rat.inv_pos.mpr t0))
  have size : (E.usage 1 x:Rat)≤t := by grind
  have weighted := Rat.mul_le_mul_of_nonneg_left size A0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)] at weighted
  have bd := Rat.natCast_le_natCast.mpr bad
  push_cast at bd
  have cast : (E.usage 0 x:Rat)≤((R:Rat)^4+10000001)*(T:Rat) := by
    rw [Rat.add_mul]
    grind
  have budget : E.usage 0 x≤(R^4+10000001)*T := by
    apply Rat.natCast_le_natCast.mp
    push_cast
    exact cast
  have pay := Nat.add_le_add_right budget (8*T)
  rw [←Nat.add_mul] at pay
  have e : R^4+10000001+8=R^4+10000009 := by omega
  rw [e] at pay
  exact Nat.le_trans bound (Nat.le_trans pay (Nat.mul_le_mul_right T (power_margin R big)))

/-- A native schedule compiled from original sites and the checked
good-site test meets the paper's degree budget throughout its sample
prefix. For this bound no choice of masks is needed beyond the fact
that each preceding step was actually accepted. -/
theorem paper_degree_for_native_tasks {t ρ : Rat} (C : Prepared F t ρ)
    {Q : SampleFactorial.PoolLayout b p} {R T : Nat} {W : List (Task F p 3)}
    (run : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) W xs E)
    (t0 : 0<t) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (ct : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (actual : ∀ s∈W,∃ (read : SampleFactorial.Site b p)
      (root u : Fin (F read.guest).order), u∈(F read.guest).coreLabels ∧
      s=sampleTask t T R read root u (C.initial.live read.guest))
    (x : Fin b) :
    E.block.used.degree x≤K R*T := by
  have deg (i : Fin b) (u : Fin (F i).order) (core : u∈(F i).coreLabels) :
      (F i).coreGraph.degree u≤T := by
    have h := (F i).core_edge_count core
    exact Nat.le_trans (List.length_filter_le _ _) (by have q := ct i; omega)
  apply paper_sample_degree C run t0 big _ _ deg
  · intro s sm
    obtain ⟨read,root,u,um,rfl⟩ := actual s sm
    apply sampleTask_rule t t0 T R T0 read root u _ (deg _ _ um)
    have h := tip _ _ um
    have r := Rat.mul_le_mul_of_nonneg_right ρtiny (Rat.le_of_lt t0)
    grind
  · intro s sm
    obtain ⟨read,root,u,um,rfl⟩ := actual s sm
    exact um

end SampleBank

end BHPT.SmallCore.DiffuseOwner

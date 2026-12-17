module
public import BHPT.SmallCoreDiffuseMaskJoin

@[expose] public section

/-! Lower sample mass is required by the native expansion theorem.
Count the exact normalized original weights on the same plan. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule
open SafePairs BlockEligibility Chronology SiteInventory
variable {F : Family b} {t ρ : Rat} {C : Prepared F t ρ} {T R p : Nat}

def sampleAlpha : Rat := (1:Rat)/10000000000

theorem plan_with_floor (C : Prepared F t ρ) (p T R : Nat)
    (root : (i : Fin b)→Fin (F i).order) (pool : (i : Fin b)→Fin (F i).order→Fin p)
    (T0 : 0<T) (Tsmall : (T:Rat)≤t/4) (t0 : 0<t) (C100 : 100≤(R:Rat)^4)
    (ρ0 : 0≤ρ) (ρfew : ρ≤sampleAlpha/2)
    (size : ∀ i,2≤(F i).size)
    (near : ∀ i,(99:Rat)/100*t≤((F i).size:Rat) ∧ ((F i).size:Rat)≤(101:Rat)/100*t)
    (few : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t) :
    ∃ A : Plan C p T R, ∀ i,
      sampleAlpha*t≤rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat)) ∧
      rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*t := by
  let w (i : Fin b) (u : Fin (F i).order) : Rat := (tipCount (F i) u:Rat)
  let flag i := good (F i) (root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4)
  have ρtiny : ρ≤(1:Rat)/400000 := Rat.le_trans ρfew (by decide +kernel)
  have each (i : Fin b) : ∃ U : List (Fin (F i).order),
      U.IsPrefix (order (F i) (root i) (C.initial.live i)) ∧
      sampleAlpha*t≤rowMass (U.filter (flag i)) (w i) ∧
      rowMass (U.filter (flag i)) (w i)<(sampleAlpha+2*ρ)*t := by
    obtain ⟨h,hm⟩ := core_root (F i) (size i)
    have z := (F i).core_edge_count hm
    have e := few i
    have edge : ((F i).coreGraph.edges.length:Rat)≤(T:Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    have stock := C.unplaced_good i (root i) (T:Rat) ((R:Rat)^4) (Rat.natCast_pos.mpr T0)
      t0 C100 ρ0 ρtiny (size i) (near i) edge Tsmall (tip i)
    have tar := Rat.mul_le_mul_of_nonneg_right (show sampleAlpha≤(28:Rat)/100 by decide +kernel)
      (Rat.le_of_lt t0)
    obtain ⟨U,V,eq,lo,hi,_⟩ := sample_prefix (F i) (root i) (C.initial.live i) (t/(T:Rat))
      ((R:Rat)^4) (sampleAlpha*t) (2*ρ*t) (Rat.mul_pos (by decide +kernel) t0)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) ρ0) (Rat.le_of_lt t0))
      (Rat.le_trans tar stock) (fun u um => tip i u ((order_iff _ _ _ _).mp um).1)
    refine ⟨U,⟨V,eq.symm⟩,lo,?_⟩
    rwa [Rat.add_mul]
  let loc := fun i => Classical.choose (each i)
  let A : Plan C p T R := ⟨root,pool,loc,fun i => (Classical.choose_spec (each i)).1,
    fun i => by
      have x := (Classical.choose_spec (each i)).2.2
      have y := Rat.mul_le_mul_of_nonneg_right ρfew (Rat.le_of_lt t0)
      refine Rat.le_trans (Rat.le_of_lt x) ?_
      unfold sampleAlpha at y ⊢
      grind⟩
  exact ⟨A,fun i => (Classical.choose_spec (each i)).2⟩

namespace Plan

noncomputable def scaledReads (A : Plan C p T R) (h : 0<ρ) : List (SampleFactorial.Site b p) :=
  (A.tasks.map Task.read).map (scaleSite (2*ρ) (Rat.mul_pos (by decide +kernel) h))

theorem guest_mass_identity (A : Plan C p T R) (t0 : 0<t) (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/2)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (i : Fin b) :
    SampleFactorial.guestMass (A.scaledReads ρ0) i =
      rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))/(2*ρ*t) := by
  let scale := scaleSite (b:=b) (p:=p) (2*ρ) (Rat.mul_pos (by decide +kernel) ρ0)
  let w (j : Fin b) (u : Fin (F j).order) : Rat := (tipCount (F j) u:Rat)/(2*ρ*t)
  have total (j : Fin b) : rowMass ((A.sites j).map (A.task j))
      (fun s => if (scale s.read).guest=i then (scale s.read).weight else 0) =
      if j=i then rowMass (A.goodList j) (w j) else 0 := by
    rw [rowMass_map]
    by_cases e : j=i
    · subst j
      rw [ite_eq_left rfl,goodList,rowMass_filter]
      apply rowMass_congr
      intro u um
      have actual := A.plan_scaled_weight t0 ρ0 ρtiny tip _ ((A.task_iff _).mpr ⟨i,u,um,rfl⟩)
      change (scale (A.task i u).read).weight=_ at actual
      change (if i=i then (scale (A.task i u).read).weight else 0)=_
      rw [ite_eq_left rfl,actual]
      by_cases yes : SiteInventory.good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u=true
      · simp [task,sampleTask,read,yes,w,show (1:Fin 3)≠0 by decide]
      · have no := Bool.eq_false_iff.mpr yes
        simp [task,sampleTask,read,no,w,show (1:Fin 3)≠0 by decide]
        exact Rat.zero_mul _
    · rw [ite_eq_right e]
      exact (rowMass_congr _ _ (fun _ => 0) (fun u _ => by
        change (if j=i then _ else (0:Rat))=0
        rw [ite_eq_right e])).trans (by rw [rowMass_const,Rat.zero_mul])
  unfold SampleFactorial.guestMass scaledReads
  rw [rowMass_map,rowMass_map,tasks,SampleFactorial.rowMass_flatMap,rowMass_congr _ _ _ (fun j _ => total j)]
  let v : Rat := rowMass (A.goodList i) (w i)
  have replace (j : Fin b) (_ : j∈List.finRange b) :
      (if j=i then rowMass (A.goodList j) (w j) else 0)=(if i=j then v else 0) := by
    by_cases h : j=i
    · subst j; simp [v]
    · have ne : i≠j := fun h' => h h'.symm
      simp [h,ne]
  rw [rowMass_congr _ _ _ replace,rowMass_point _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,ite_true]
  dsimp only [v,w,Rat.div_def]
  let a := (2*ρ*t)⁻¹
  change rowMass (A.goodList i) (fun z => (tipCount (F i) z:Rat)*a)=_
  rw [rowMass_congr _ _ (fun z => a*(tipCount (F i) z:Rat)) (fun z _ => Rat.mul_comm _ _),
    rowMass_scale,Rat.mul_comm]

def expansionMass (ρ : Rat) : Rat := sampleAlpha/(2*ρ)

theorem scaled_guest_range (A : Plan C p T R) (t0 : 0<t) (ρ0 : 0<ρ)
    (ρfew : ρ≤sampleAlpha/5120)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (mass : ∀ i,
      sampleAlpha*t≤rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat)) ∧
      rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*t) :
    2560≤expansionMass ρ ∧
      ∀ i,expansionMass ρ≤SampleFactorial.guestMass (A.scaledReads ρ0) i ∧
        SampleFactorial.guestMass (A.scaledReads ρ0) i≤(101:Rat)/100*expansionMass ρ := by
  let a := sampleAlpha
  let c := 2*ρ
  have c0 : 0<c := Rat.mul_pos (by decide +kernel) ρ0
  have ct : 0<c*t := Rat.mul_pos c0 t0
  have p : c≤a/2560 := by
    change 2*ρ≤a/2560
    unfold a sampleAlpha at *
    grind
  have ac : a/c*c=a := Rat.div_mul_cancel (Rat.ne_of_gt c0)
  have ah : 2560≤a/c := by
    apply Rat.le_of_mul_le_mul_right _ c0
    rw [ac]
    unfold a sampleAlpha at p ⊢
    grind
  refine ⟨ah,?_⟩
  intro i
  have tiny : ρ≤(1:Rat)/2 := Rat.le_trans ρfew (by decide +kernel)
  rw [A.guest_mass_identity t0 ρ0 tiny tip]
  have room := mass i
  have near : a+c≤(101:Rat)/100*a := by
    have aa : 0≤a := by decide +kernel
    grind
  have low : (a/c)*(c*t)=a*t := by
    rw [←Rat.mul_assoc,ac]
  change a/c≤_/(c*t) ∧ _/(c*t)≤(101:Rat)/100*(a/c)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ ct
    rw [low,Rat.div_mul_cancel (Rat.ne_of_gt ct)]
    exact room.1
  · apply Rat.le_of_mul_le_mul_right _ ct
    rw [Rat.div_mul_cancel (Rat.ne_of_gt ct),Rat.mul_assoc,low]
    exact Rat.le_trans (Rat.le_of_lt room.2)
       (by rw [←Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_right near (Rat.le_of_lt t0))

/-- Consumer: the genuine same-mask draw tree now meets both guest
mass requirements of the existing sample-expansion theorem. The only
remaining mass input is the typed per-cell upper bound. -/
theorem expansion_from_native_cell_budget (A : Plan C p T R) (ρ0 : 0<ρ) (t0 : 0<t)
    (ρfew : ρ≤sampleAlpha/5120)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (mass : ∀ i,
      sampleAlpha*t≤rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat)) ∧
      rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*t)
    (Q : SampleFactorial.PoolLayout b p) (run : ForestRun b A.tasks.length)
    (same : SampleFactorial.actualLayout Q run (A.tasks.map Task.read))
    (σ ζ : Rat) (σ0 : 0<σ) (ζ0 : 0≤ζ) (tiny : ζ≤σ/1000000000) (b0 : 0<b)
    (smallFloor : ∀ j,(b:Rat)≤23000*(Q.minDenom j:Rat))
    (largeFloor : ∀ j,(99:Rat)/100*σ*(Q.poolSize j:Rat)≤(Q.minDenom j:Rat))
    (cellPay : ∀ i j,SampleFactorial.siteMass (A.scaledReads ρ0) i j≤
      (1001:Rat)/1000*expansionMass ρ*(Q.poolSize j:Rat)/(b:Rat))
    (rectangles : ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→∀ j,
      rowMass I (fun i => SampleFactorial.hitCountIn Q i j Y)≤
        σ*(I.length:Rat)*((Q.inPool j Y).length:Rat)+ζ*(Q.poolSize j:Rat)*(Q.poolSize j:Rat)) :
    ∃ tr,run.Reached tr ∧
      ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
        (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
          (SampleFactorial.originalHits (A.scaledReads ρ0) tr I (SampleFactorial.complementary Y)).sum := by
  have cap := A.scaled_guest_range t0 ρ0 ρfew tip mass
  have found := scaled_actualLayout Q run _ same (2*ρ) (Rat.mul_pos (by decide +kernel) ρ0)
  exact SampleFactorial.native_sample_expansion Q run _ found (expansionMass ρ)
    σ ζ cap.1 σ0 ζ0 tiny b0 cap.2 smallFloor largeFloor cellPay rectangles

end Plan
end BHPT.SmallCore.DiffuseOwner.SampleSchedule

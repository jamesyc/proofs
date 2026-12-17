module
public import BHPT.AtomColorActual
public import BHPT.PinMixedBank

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins
variable {l r : Nat}

theorem copyZero (k : Nat) : copiesAt k 0=0 := by
  unfold copiesAt
  rw [Rat.mul_zero]
  change ((0:Rat).floor).toNat=0
  rfl

theorem protected_weight_zero (B : PinBank l r) (keep : Port l r→Bool)
    {u : Port l r} {e : Line l r} (h : keep u=false) (a : touch u e) :
    B.liveWeight keep e=0 := by
  rcases a with rfl|rfl
  · simp [PinBank.liveWeight,restricted,h]
  · simp [PinBank.liveWeight,restricted,h]

theorem protected_port_never_copied (B : PinBank l r) (n : Nat) (keep : Port l r→Bool)
    {u : Port l r} (h : keep u=false) (e : Line l r)
    (eBorn : e∈repeated (2^n) B.lines (B.liveWeight keep)) : ¬touch u e := by
  intro t
  obtain ⟨f,_,fm⟩ := List.mem_flatMap.mp eBorn
  have eq : e=f := by
    have c := List.mem_replicate.mp fm
    exact c.2
  subst f
  rw [protected_weight_zero B keep h t,copyZero] at fm
  cases fm

theorem protected_port_no_token (B : PinBank l r) (n : Nat) (keep : Port l r→Bool)
    {u : Port l r} (h : keep u=false) (i : Fin (B.prepared n keep).colored.length) :
    ¬touch u ((B.prepared n keep).colored[i.val].1) := by
  apply protected_port_never_copied B n keep h
  rw [←(B.prepared n keep).exact_copies]
  exact List.mem_map.mpr ⟨(B.prepared n keep).colored[i.val],List.getElem_mem _,rfl⟩

noncomputable def PinBank.portState (B : PinBank l r) (n d : Nat) (keep : Port l r→Bool)
    (u : Port l r) (ω : PlanAddress (B.prepared n keep).colored.length→Bool) : VacancyState := by
  let P := B.prepared n keep
  let lines : Fin P.colored.length→Line l r := fun i => P.colored[i.val].1
  let occ := (markCopies lines (fun e => decide (touch u e))).any (executePlan P.plan (readPlan ω) d).mask
  refine ⟨!(keep u),!occ,?_⟩
  intro h
  have pr : keep u=false := by cases k : keep u <;> simp [k] at h ⊢
  have k : occ=false := by
    apply Bool.eq_false_iff.mpr
    intro y
    obtain ⟨i,iV,_⟩ := List.any_eq_true.mp y
    have hasU := of_decide_eq_true (List.mem_filter.mp iV).2
    exact protected_port_no_token B n keep pr i hasU
  rw [k]
  rfl

theorem PinBank.vacancy_at_protected (B : PinBank l r) (n d : Nat) (keep : Port l r→Bool)
    (u : Port l r) (pr : keep u=false) (ω : PlanAddress (B.prepared n keep).colored.length→Bool) :
    (B.portState n d keep u ω).vacant=true :=
  (B.portState n d keep u ω).protected_vacant (by change !(keep u)=true; simp [pr])

end BHPT.AtomPrep.PinMerge

module
public import BHPT.AtomEdgeLaw

@[expose] public section

namespace BHPT.AtomPrep

open Binary Coins Nibble
variable {v : Nat}

abbrev Trace (v : Nat) := List (Fin v)
abbrev WeightedTrace (v : Nat) := Trace v×Rat

/-- A normalized finite reveal. The next distribution may depend on
the whole realized history. Independence of exposed positions is not
a hypothesis of the cylinder bound. -/
structure RevealStep (v : Nat) (p : Rat) where
  mass : Trace v→Fin v→Rat
  nonneg : ∀ h x,0≤mass h x
  total : ∀ h,((List.finRange v).map (mass h)).sum=1
  cap : ∀ h x,mass h x≤p

structure FiniteDemand (v : Nat) (p : Rat) where
  step : RevealStep v p
  prescribed : Option (Fin v)

def agrees (x : Fin v) : Option (Fin v)→Bool
  | none => true
  | some y => decide (x=y)

def nextTraces (D : FiniteDemand v p) (s : WeightedTrace v) : List (WeightedTrace v) :=
  (List.finRange v).map (fun x => (x::s.1,if agrees x D.prescribed then s.2*D.step.mass s.1 x else 0))

def reveal (D : FiniteDemand v p) (F : List (WeightedTrace v)) : List (WeightedTrace v) :=
  F.flatMap (nextTraces D)

def totalTraceMass (F : List (WeightedTrace v)) : Rat := (F.map Prod.snd).sum

def runReveals (steps : List (FiniteDemand v p)) (F : List (WeightedTrace v)) : List (WeightedTrace v) :=
  steps.foldl (fun F d => reveal d F) F

def prescribedCount (steps : List (FiniteDemand v p)) : Nat :=
  count steps (fun d => d.prescribed.isSome)

private theorem reveal_sum (D : FiniteDemand v p) (F : List (WeightedTrace v)) :
    totalTraceMass (reveal D F)=(F.map (fun s => totalTraceMass (nextTraces D s))).sum := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    simp only [totalTraceMass,reveal,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

private theorem next_normalized (D : FiniteDemand v p) (s : WeightedTrace v)
    (h : D.prescribed=none) : totalTraceMass (nextTraces D s)=s.2 := by
  simp only [totalTraceMass,nextTraces,h,agrees,ite_true,List.map_map,Function.comp_def]
  rw [rat_sum_map_scale,D.step.total,Rat.mul_one]

private theorem next_one (D : FiniteDemand v p) (s : WeightedTrace v)
    (y : Fin v) (h : D.prescribed=some y) :
    totalTraceMass (nextTraces D s)=s.2*D.step.mass s.1 y := by
  simp only [totalTraceMass,nextTraces,h,agrees,List.map_map,Function.comp_def]
  let w x := s.2*D.step.mass s.1 x
  change ((List.finRange v).map (fun x => if decide (x=y) then w x else 0)).sum=_
  rw [←sum_filter_as_ite]
  have eq : ((List.finRange v).filter (fun x => decide (x=y))).Perm [y] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      (fun x => by simp)
  rw [rat_sum_perm eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

theorem trace_nonnegative (D : FiniteDemand v p) (F : List (WeightedTrace v))
    (pos : ∀ q∈F,0≤q.2) : ∀ s∈reveal D F,0≤s.2 := by
  intro s hs
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hs
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  change 0≤if agrees x D.prescribed then q.2*D.step.mass q.1 x else 0
  split
  · exact Rat.mul_nonneg (pos q hq) (D.step.nonneg q.1 x)
  · exact Rat.le_refl

theorem reveal_bound (D : FiniteDemand v p) (F : List (WeightedTrace v))
    (pos : ∀ q∈F,0≤q.2) :
    totalTraceMass (reveal D F)≤(if D.prescribed.isSome then p else 1)*totalTraceMass F := by
  rw [reveal_sum]
  unfold totalTraceMass
  rw [←rat_sum_map_scale]
  apply rat_sum_map_le
  intro q hq
  cases h : D.prescribed with
  | none =>
    change totalTraceMass (nextTraces D q)≤_
    rw [next_normalized D q h]
    change q.2≤1*q.2
    rw [Rat.one_mul]
    exact Rat.le_refl
  | some y =>
    change totalTraceMass (nextTraces D q)≤_
    rw [next_one D q y h]
    change q.2*D.step.mass q.1 y≤p*q.2
    have a := Rat.mul_le_mul_of_nonneg_left (D.step.cap q.1 y) (pos q hq)
    simpa only [Rat.mul_comm q.2 p] using a

/-- Every set of j prescribed reveal positions has probability at most
p^j even when the unprescribed steps are adaptive. This is the exact
finite bound used for up to three ordinary atom vertices. -/
theorem reveal_prescribed_bound (p0 : 0≤p) (A : List (FiniteDemand v p))
    (F : List (WeightedTrace v)) (pos : ∀ q∈F,0≤q.2) :
    totalTraceMass (runReveals A F)≤p^(prescribedCount A)*totalTraceMass F := by
  induction A generalizing F with
  | nil =>
    change totalTraceMass F≤p^0*totalTraceMass F
    rw [Rat.pow_zero,Rat.one_mul]
    exact Rat.le_refl
  | cons d A ih =>
    change totalTraceMass (runReveals A (reveal d F))≤_
    have next := ih (reveal d F) (trace_nonnegative d F pos)
    have current := reveal_bound d F pos
    have e := Rat.le_trans next (Rat.mul_le_mul_of_nonneg_left current (Rat.pow_nonneg p0))
    unfold prescribedCount
    rw [cons_count]
    cases h : d.prescribed
    · rw [h] at e
      change totalTraceMass (runReveals A (reveal d F))≤p^(prescribedCount A)*(1*totalTraceMass F) at e
      change totalTraceMass (runReveals A (reveal d F))≤p^(0+prescribedCount A)*totalTraceMass F
      rw [Nat.zero_add]
      simpa only [Rat.one_mul] using e
    · rw [h] at e
      change totalTraceMass (runReveals A (reveal d F))≤p^(prescribedCount A)*(p*totalTraceMass F) at e
      change totalTraceMass (runReveals A (reveal d F))≤p^(1+prescribedCount A)*totalTraceMass F
      rw [Nat.add_comm 1,Rat.pow_succ,Rat.mul_assoc]
      exact e

theorem reveal_from_empty (p0 : 0≤p) (d : List (FiniteDemand v p)) :
    totalTraceMass (runReveals d [([],1)])≤p^(prescribedCount d) := by
  have e := reveal_prescribed_bound p0 d [([],1)] (fun q h => by
    have b := List.mem_singleton.mp h
    rw [b]
    change (0:Rat)≤1
    decide)
  simpa only [totalTraceMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,Rat.mul_one] using e

end BHPT.AtomPrep

module
public import BHPT.SmallCoreAssistedClosedCharge

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

structure ClosedGuest (F : Fin w→Tree) (q K n b : Nat) where
  id : Fin w
  source : ClosedSource (F id) q K n b
  guards : Fin w×Fin w

namespace ClosedGuest
variable {F : Fin w→Tree} {q K n b : Nat}

def guardBill (G : ClosedGuest F q K n b) : List (Fin w×Nat) :=
  [(G.guards.1,tipCount (F G.id) G.source.g₀),
   (G.guards.2,tipCount (F G.id) G.source.g₁)]

def centerBill (G : ClosedGuest F q K n b) {A : Graph w}
    (f : PartialEmbedding (F G.id).graph A (finalLive G.source.fixed G.source.steps)) :
    List (Fin w×Nat) := G.source.centers.map (fun u => (f.image u,tipCount (F G.id) u))

abbrev waitingBill (L : List (ClosedGuest F q K n b)) : List (Fin w×Nat) :=
  L.flatMap guardBill

theorem book_prefix (G : ClosedGuest F q K n b) {A : Graph w}
    (f : PartialEmbedding (F G.id).graph A (finalLive G.source.fixed G.source.steps))
    (at₀ : f.image G.source.g₀=G.guards.1) (at₁ : f.image G.source.g₁=G.guards.2) :
    G.source.weightBill f=G.guardBill++G.centerBill f := by
  simp [ClosedSource.weightBill,guardBill,centerBill,at₀,at₁]

theorem guard_bill_mass (G : ClosedGuest F q K n b) :
    mass G.guardBill Prod.snd≤3000000*q := by
  have z := G.source.raw
  change tipCount (F G.id) G.source.g₀+
    (tipCount (F G.id) G.source.g₁+mass G.source.centers (tipCount (F G.id)))≤_ at z
  unfold guardBill mass
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

theorem waiting_bill_mass (L : List (ClosedGuest F q K n b)) :
    mass (waitingBill L) Prod.snd≤ L.length*(3000000*q) := by
  induction L with
  | nil => simp [mass]
  | cons g L ih =>
    rw [show waitingBill (g::L)=g.guardBill++waitingBill L from rfl,mass_append_exact,
      List.length_cons,Nat.succ_mul]
    have e := Nat.add_le_add g.guard_bill_mass ih
    omega

theorem waiting_bill_peak (L : List (ClosedGuest F q K n b))
    (nd : (pairHeads (L.map guards)).Nodup) (x : Fin w) :
    forestLoad (waitingBill L) x≤q := by
  have eq : (waitingBill L).map Prod.fst=pairHeads (L.map guards) := by
    clear nd
    induction L with
    | nil => rfl
    | cons g L ih =>
      change (g.guardBill++waitingBill L).map Prod.fst=
        g.guards.1::g.guards.2::pairHeads (L.map guards)
      simp [guardBill,ih]
  have small : ∀ row∈waitingBill L,row.2≤q := by
    intro row hr
    obtain ⟨g,_,hit⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hit with e|e
    · subst row
      exact Nat.le_of_lt (g.source.threshold _ List.mem_cons_self).2.1
    · have z := List.eq_of_mem_singleton e
      subst row
      exact Nat.le_of_lt (g.source.threshold _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  have dn : ((waitingBill L).map Prod.fst).Nodup := eq ▸ nd
  unfold forestLoad
  have h := DegreeLedger.sum_map_le (waitingBill L)
    (fun row => if row.1=x then row.2 else 0) (fun row => if row.1=x then q else 0) (by
      intro a ha; by_cases m : a.1=x <;> simp [m,small a ha])
  have weight : mass (waitingBill L) (fun row => if row.1=x then q else 0)=
      q*usage (waitingBill L) x := by
    have f : (fun row => if row.1=x then q else 0) =
        (fun row : Fin w×Nat => q*(if row.1=x then 1 else 0)) := by
      funext r; by_cases m : r.1=x <;> simp [m]
    rw [f,mass_scale]
    congr 1
    unfold usage
    rw [mass_filter_unit]
    simp only [decide_eq_true_eq]
  change mass (waitingBill L) _≤mass (waitingBill L) _ at h
  rw [weight] at h
  simpa using Nat.le_trans h (Nat.mul_le_mul_left _ (usage_ones _ dn x))

/-- The effective occupancy guard is a statement about the actual
DAG of placed source sites, even when future guards were charged from
the beginning. Swapping the current reserved guard line for its full
line only adds its actually realized centers. -/
theorem replace_guard_book (G : ClosedGuest F q K n b) {A : Graph w}
    (f : PartialEmbedding (F G.id).graph A (finalLive G.source.fixed G.source.steps))
    (at₀ : f.image G.source.g₀=G.guards.1) (at₁ : f.image G.source.g₁=G.guards.2)
    (paid : List (Fin w×Nat)) (rest : List (ClosedGuest F q K n b))
    (oldPeak : ∀ x,forestLoad (paid++waitingBill (G::rest)) x≤(10^10+1)*q)
    (eligible : ∀ u∈G.source.centers,
      forestLoad (paid++waitingBill (G::rest)) (f.image u)<10^10*q) :
    ∀ x,forestLoad ((paid++G.source.weightBill f)++waitingBill rest) x≤(10^10+1)*q := by
  intro x
  let B := paid++waitingBill (G::rest)
  have wr : forestLoad ((paid++G.source.weightBill f)++waitingBill rest) x=
        forestLoad B x+forestLoad (G.centerBill f) x := by
    unfold forestLoad B
    rw [G.book_prefix f at₀ at₁,show waitingBill (G::rest)=G.guardBill++waitingBill rest from rfl]
    simp only [mass_append_exact]
    omega
  rw [wr]
  have h := oldPeak x
  by_cases existsCenter : ∃ u∈G.source.centers,f.image u=x
  · obtain ⟨u,um,ux⟩ := existsCenter
    have lo := eligible u um
    rw [ux] at lo
    have z := G.source.weight_bill_at f x u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ um)) ux
    rw [G.book_prefix f at₀ at₁] at z
    unfold forestLoad at z
    rw [mass_append_exact] at z
    have cap := (G.source.threshold u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ um))).2.1
    change forestLoad B x<10^10*q at lo
    change forestLoad G.guardBill x+forestLoad (G.centerBill f) x=tipCount (F G.id) u at z
    omega
  · have h₀ : forestLoad (G.centerBill f) x=0 := by
      unfold forestLoad centerBill mass
      rw [List.map_map,show ((fun row : Fin w×Nat => if row.1=x then row.2 else 0) ∘
          (fun u => (f.image u,tipCount (F G.id) u)))=(fun u => if f.image u=x then tipCount (F G.id) u else 0) from rfl]
      rw [List.map_congr_left (g:=fun _ => 0) (fun u um => by
        have no : f.image u≠x := fun h => existsCenter ⟨u,um,h⟩
        simp only [ite_eq_right no])]
      simpa [mass] using (mass_const G.source.centers 0)
    simpa [h₀,B] using h

end ClosedGuest
end BHPT.SmallCore.Assisted

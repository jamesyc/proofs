module
public import BHPT.SmallCoreExceptionalSpreadPrefix
public import BHPT.SmallCoreForestLoad
public import BHPT.SmallCoreAssistedClosedCharge

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread
open Assisted

theorem spread_busy_count (bill : List (Fin w × Nat)) (p d : Nat)
    (p0 : 0<p) (billCap : 1000 * mass bill Prod.snd ≤ 1001*p*d) :
    1000 * (busyForest bill (20*p)).length ≤ 51*d := by
  have a := Nat.mul_le_mul_left 1000 (busyForest_count bill (20*p))
  have b := Nat.le_trans a billCap
  have c : p*(20000*(busyForest bill (20*p)).length) ≤ p*(1001*d) := by
    rw [show (20000 : Nat)=20*1000 from rfl]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using b
  have k := Nat.le_of_mul_le_mul_left c p0
  omega

def spreadFloor (d : Nat) : Nat := (94*d+99)/100

theorem spread_floor_scale (d : Nat) : 94*d≤100*spreadFloor d := by
  unfold spreadFloor
  omega

/-- A true weighted mask leaves the required uniform palette. Its
.051 loss estimate is on whole earlier original weighted samples. -/
theorem spread_sample_room (Q W wBan : List (Fin w)) (bill : List (Fin w × Nat))
    (p sample core cLoss dLoss : Nat)
    (p0 : 0<p) (billCap : 1000 * mass bill Prod.snd ≤ 1001*p*Q.length)
    (loss : 1000*(sample+cLoss)≤Q.length)
    (donor : 1+wBan.length+core+dLoss≤W.length)
    (disjoint : ∀ a∈W,a∉Q) (qnd : Q.Nodup) (wnd : W.Nodup) :
    Room Q W (busyForest bill (20*p)) wBan (spreadFloor Q.length) sample core 0 cLoss dLoss 0 where
  cRoom := by
    have b := spread_busy_count bill p Q.length p0 billCap
    unfold spreadFloor
    omega
  dRoom := by simpa using donor
  disjoint := disjoint
  qNodup := qnd
  wNodup := wnd

theorem bill_sum (sample : List α) (f : α → Fin w) (weight : α → Nat) :
    mass (sample.map fun u => (f u,weight u)) Prod.snd = mass sample weight := by
  simp [mass,List.map_map,Function.comp_def]

private theorem no_sample_charge (L : List α) (f : α → Fin w) (weight : α → Nat)
    (y : Fin w) (seen : y∉L.map f) :
    forestLoad (L.map fun u => (f u,weight u)) y=0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change (if f x=y then weight x else 0)+
      forestLoad (xs.map fun u => (f u,weight u)) y=0
    rw [ite_eq_right (fun e => seen (List.mem_map.mpr ⟨x,List.mem_cons_self,e⟩))]
    simpa only [Nat.zero_add] using ih (fun h => seen (List.mem_cons_of_mem _ h))

theorem bill_single_cap (sample : List α) (f : α → Fin w) (weight : α → Nat)
    (nd : (sample.map f).Nodup) (p : Nat) (cap : ∀ u∈sample,weight u≤p) (y : Fin w) :
    forestLoad (sample.map fun u => (f u,weight u)) y≤p := by
  induction sample with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have z := List.nodup_cons.mp nd
    have tail := ih z.2 (fun u um => cap u (List.mem_cons_of_mem _ um))
    change (if f x=y then weight x else 0)+
      forestLoad (xs.map fun u => (f u,weight u)) y≤p
    by_cases e : f x=y
    · have empty := no_sample_charge xs f weight y (e ▸ z.1)
      simpa [e,empty] using cap x List.mem_cons_self
    · simpa [e] using tail

/-- An earlier sample label over threshold is never charged. Each
newly hit host is charged at most one original site of this guest. -/
theorem bill_append_cap (old : List (Fin w × Nat)) (sample : List α)
    (f : α → Fin w) (weight : α → Nat) (p : Nat)
    (prior : ∀ y,forestLoad old y≤21*p) (nd : (sample.map f).Nodup)
    (cap : ∀ u∈sample,weight u≤p)
    (free : ∀ u∈sample,f u∉busyForest old (20*p)) :
    ∀ y,forestLoad ((sample.map fun u => (f u,weight u))++old) y≤21*p := by
  intro y
  change mass ((sample.map fun u => (f u,weight u))++old)
    (fun row => if row.1=y then row.2 else 0)≤21*p
  rw [mass_append_exact]
  change forestLoad (sample.map fun u => (f u,weight u)) y+forestLoad old y≤21*p
  by_cases seen : y∈sample.map f
  · obtain ⟨u,um,eq⟩ := List.mem_map.mp seen
    have not := eq ▸ free u um
    have lo : forestLoad old y<20*p := by
      by_cases h : 20*p≤forestLoad old y
      · exact False.elim (not (List.mem_filter.mpr ⟨List.mem_finRange y,decide_eq_true h⟩))
      · omega
    have hi := bill_single_cap sample f weight nd p cap y
    omega
  · have empty := no_sample_charge sample f weight y seen
    simpa [empty] using prior y

variable {T : Tree} {E : List (Edge w)} {Q W wBan : List (Fin w)}
    {old : List (Fin w×Nat)} {sample trace : List (Fin T.order)}
    {tag : Fin T.order→Bool} {floor p : Nat} {fixed : Fin w}

/-- Interpret actual random choices as original placements and update
the physical bill. No concentration or independence hypothesis is
asserted for this transfer. -/
theorem SampleCore.pay_sample (A : SampleCore T E sample Q W (busyForest old (20*p)) wBan
        floor fixed trace tag)
    (prior : ∀ y,forestLoad old y≤21*p) (nd : trace.Nodup)
    (weight : Fin T.order→Nat) (cap : ∀ u∈sample,weight u≤p)
    (tr : List (Fin w)) (reached : A.R.law.Reached tr) :
    ∃ f : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E)
        (finalLive [] (spreadMoves trace tag)),
      sample.map f.image=tr ∧
      (∀ x∈sample,f.image x∈Q ∧ f.image x∉busyForest old (20*p)) ∧
      (∀ x∈donorSites (spreadMoves trace tag),f.image x∈W ∧ f.image x∉wBan) ∧
      (∀ y,forestLoad ((sample.map fun u => (f.image u,weight u))++old) y≤21*p) := by
  obtain ⟨f,_,read,center,donor⟩ := A.R.place_addresses tr reached Q W _ wBan A.book
  have sourceEq := (spread_sample_sites trace tag).trans A.exactRoster
  rw [sourceEq] at read center
  have live : sample⊆finalLive [] (spreadMoves trace tag) := by
    intro x xm
    have a := List.mem_filter.mp (A.exactRoster.symm ▸ xm)
    simpa [finalLive,List.map_reverse,spread_move_sites] using a.1
  have sn : sample.Nodup := A.exactRoster ▸ nd.filter tag
  have nn : (sample.map f.image).Nodup := List.pairwise_map.mpr
    (sn.imp_of_mem (fun a b ne h => ne (f.injectiveOn (live a) (live b) h)))
  exact ⟨f,read,center,donor,bill_append_cap old sample f.image weight p prior nn cap
    (fun u um => (center u um).2)⟩

end BHPT.SmallCore.ExceptionalSpread

module
public import BHPT.SmallCoreExceptionalSpreadSampleBook
public import BHPT.SmallCoreSiteInventory

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.SpreadMarch
open Assisted DiffuseOwner ExceptionalSpread SiteInventory
variable {T : Tree} {w : Nat} {H : Graph w} {live : List (Fin T.order)}

theorem mass_sub {l L : List α} [DecidableEq α] (a : l.Nodup) (b : L.Nodup)
    (sub : l⊆L) (f : α→Nat) : mass l f≤mass L f := by
  have perm : l.Perm (L.filter (fun u => decide (u∈l))) := by
    apply (List.perm_ext_iff_of_nodup a (b.filter _)).mpr
    intro i
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h,h⟩,And.right⟩
  unfold mass
  rw [(perm.map f).sum_nat,DegreeLedger.sum_filter_as_weight]
  exact DegreeLedger.sum_map_le _ _ _ (by intro i _;split <;> omega)

theorem mass_flat (l : List α) (C : α→List β) (f : β→Nat) :
    mass (l.flatMap C) f=mass l (fun u => mass (C u) f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,mass_append_exact,ih]
    rfl

noncomputable def due (T : Tree) (root : Fin T.order) (L : List (Fin T.order)) (u : Fin T.order) :=
  (children T root [] u).filter (fun v => decide (v∈L))

noncomputable def childFee (T : Tree) (root : Fin T.order) (L : List (Fin T.order)) (u : Fin T.order) :=
  mass (due T root L u) (tipCount T)

theorem fee_sum (root : Fin T.order) (L : List (Fin T.order)) (nd : live.Nodup)
    (ln : L.Nodup) : mass live (childFee T root L)≤mass L (tipCount T) := by
  have dn : (live.flatMap (due T root L)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun u _ => (children_nd T root [] u).filter _,?_⟩
    exact nd.imp (fun {u v} ne x hm y hn eq =>
      ne (child_unique T root [] (List.mem_filter.mp hm).1 (eq.symm ▸ (List.mem_filter.mp hn).1)))
  have sub : live.flatMap (due T root L)⊆L := by
    intro x h
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp h
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  exact (mass_flat live (due T root L) (tipCount T)) ▸ mass_sub dn ln sub (tipCount T)

variable (f : PartialEmbedding T.graph H live) (W : List (Fin w))
noncomputable def prepay (cost : Fin T.order→Nat) :=
  (live.filter (fun u => decide (f.image u∈W))).map fun u => (f.image u,cost u)

theorem prepay_mass (nd : live.Nodup) (root : Fin T.order) (L : List (Fin T.order)) (ln : L.Nodup) :
    mass (prepay f W (childFee T root L)) Prod.snd≤mass L (tipCount T) := by
  rw [prepay,bill_sum]
  exact fee_sum root L (nd.filter _) ln

theorem prepay_advance (bill : List (Fin w×Nat)) (threshold bump : Nat)
    (nd : live.Nodup) (root : Fin T.order) (L : List (Fin T.order)) (ln : L.Nodup)
    (prior : ∀ y,forestLoad bill y≤threshold+bump)
    (cap : mass L (tipCount T)≤bump)
    (avoid : ∀ u∈live,f.image u∈W→f.image u∉busyForest bill threshold) :
    ∀ y,forestLoad (prepay f W (childFee T root L)++bill) y≤threshold+bump := by
  intro y
  let cost := childFee T root L
  let K := live.filter (fun u => decide (f.image u∈W))
  let charge := prepay f W cost
  have each : forestLoad charge y≤bump := by
    exact Nat.le_trans (DegreeLedger.sum_map_le charge _ Prod.snd
      (by intro a _;split <;> omega)) (Nat.le_trans (prepay_mass f W nd root L ln) cap)
  change mass (charge++bill) (fun row => if row.1=y then row.2 else 0)≤_
  rw [mass_append_exact]
  change forestLoad charge y+forestLoad bill y≤_
  by_cases hit : y∈K.map f.image
  · obtain ⟨u,um,eq⟩ := List.mem_map.mp hit
    have no := avoid u (List.mem_filter.mp um).1 (of_decide_eq_true (List.mem_filter.mp um).2)
    have lt : forestLoad bill y<threshold := by
      apply Nat.lt_of_not_ge
      intro h
      exact no (eq.symm ▸ List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩)
    omega
  · have zero : forestLoad charge y=0 := by
      unfold forestLoad charge prepay mass
      rw [List.map_map]
      change ((K.map (fun u => if f.image u=y then cost u else 0))).sum=0
      rw [List.map_congr_left (g:=fun _ => (0:Nat))]
      · simpa only [mass,Nat.zero_mul] using (mass_const K 0)
      · exact fun u hm => ite_eq_right (fun eq => hit (List.mem_map.mpr ⟨u,hm,eq⟩))
    rw [zero,Nat.zero_add]
    exact prior y

structure Meter (w : Nat) where
  aux : List (Fin w×Nat)
  sel : List (Fin w×Nat)

def Meter.ban (B : Meter w) (p m : Nat) :=
  busyForest B.aux (1000*p)++busyForest B.sel (400000*m)

structure Meter.Valid (B : Meter w) (p m t : Nat) : Prop where
  aMass : mass B.aux Prod.snd≤101*p*t
  sMass : mass B.sel Prod.snd≤10021*m*t
  aCap : ∀ y,forestLoad B.aux y≤1000*p+101*p
  sCap : ∀ y,forestLoad B.sel y≤400000*m+10021*m

theorem Meter.Valid.length {B : Meter w} {p m t : Nat} (C : B.Valid p m t)
    (pp : 0<p) (mp : 0<m) : (B.ban p m).length≤t := by
  have a := Nat.le_trans (busyForest_count _ (1000*p)) C.aMass
  have b := Nat.le_trans (busyForest_count _ (400000*m)) C.sMass
  rw [Nat.mul_comm 1000 p,Nat.mul_assoc,Nat.mul_comm 101 p,Nat.mul_assoc p] at a
  rw [Nat.mul_comm 400000 m,Nat.mul_assoc,Nat.mul_comm 10021 m,Nat.mul_assoc m] at b
  have aa := Nat.le_of_mul_le_mul_left a pp
  have bb := Nat.le_of_mul_le_mul_left b mp
  rw [Meter.ban,List.length_append,Nat.mul_comm 1000 p,Nat.mul_comm 400000 m]
  omega

noncomputable def nextMeter (B : Meter w) (root : Fin T.order) (aux sel : List (Fin T.order)) :
    Meter w := ⟨prepay f W (childFee T root aux)++B.aux,prepay f W (childFee T root sel)++B.sel⟩

theorem nextMeter_ok {B : Meter w} {p m t : Nat} (C : B.Valid p m t)
    (nd : live.Nodup) (root : Fin T.order) (aux sel : List (Fin T.order))
    (a : aux.Nodup) (s : sel.Nodup) (ma : mass aux (tipCount T)≤101*p)
    (ms : mass sel (tipCount T)≤10021*m)
    (avoid : ∀ u∈live,f.image u∈W→f.image u∉B.ban p m) :
    (nextMeter f W B root aux sel).Valid p m (t+1) := by
  constructor
  · simp only [nextMeter,mass_append_exact,Nat.mul_succ]
    have := C.aMass
    have x := prepay_mass f W nd root aux a
    omega
  · simp only [nextMeter,mass_append_exact,Nat.mul_succ]
    have := C.sMass
    have x := prepay_mass f W nd root sel s
    omega
  · exact prepay_advance f W _ _ _ nd root aux a C.aCap ma
      (fun u um w h => avoid u um w (List.mem_append_left _ h))
  · exact prepay_advance f W _ _ _ nd root sel s C.sCap ms
      (fun u um w h => avoid u um w (List.mem_append_right _ h))

end BHPT.SmallCore.Regular.Layout.SpreadMarch

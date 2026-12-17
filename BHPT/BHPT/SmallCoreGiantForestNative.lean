module
public import BHPT.SmallCoreGiantForestOverlay
public import BHPT.SmallCoreTerminalReplayBridge
public import BHPT.SmallCoreForestOrder

@[expose] public section

/-! A one-guest low-forest construction on physical safe edges. It
charges full original low degrees once, while using old high/pivot
edges only as a geometric embedding seed. -/
namespace BHPT.SmallCore

theorem forest_charge_at (G : Graph v) (L : List (Fin v)) (f : Fin v→Fin w)
    (x : Fin v) (xm : x∈L) :
    G.degree x≤forestLoad (forestCharges G L f) (f x) := by
  unfold forestLoad forestCharges mass
  have keep : (f x,G.degree x)∈L.map (fun q => (f q,G.degree q)) := List.mem_map.mpr ⟨x,xm,rfl⟩
  have hx : G.degree x∈
      ((L.map (fun q => (f q,G.degree q))).map (fun row => if row.1=f x then row.2 else 0)) :=
    List.mem_map.mpr ⟨(f x,G.degree x),keep,by simp⟩
  have bound (M : List Nat) (m : G.degree x∈M) : G.degree x≤M.sum := by
    induction M with
    | nil => simp at m
    | cons a M ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp m with q|q
      · omega
      · have u := ih q
        omega
  exact bound _ hx

theorem forest_charge_append (A B : List (Fin w×Nat)) (y : Fin w) :
    forestLoad (A++B) y=forestLoad A y+forestLoad B y := by
  simp only [forestLoad,mass,List.map_append,List.sum_append]

namespace Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
variable (old : List (Edge (m+1+p))) (oldND : old.Nodup)
variable (T : Tree) {fixed low : List (Fin T.order)} (s : PartialEmbedding T.graph (Edge.graphComplete (m+1+p)) fixed)
variable (chain : List (Fin (m+1+p)×Nat)) (banned : List (Fin (m+1+p))) (threshold cut : Nat)

noncomputable abbrev lowGiantHost :=
  seedOverlay (Z.ordinaryStock C old) s.seedEdges

structure PaidLowGiant where
  map : PartialEmbedding T.graph (Z.lowGiantHost C old T s) (low++fixed)
  stable : ∀ x∈fixed,map.image x=s.image x
  legal : ∀ x∈low,map.image x∈Z.regLabels ∧ map.image x∉banned ∧ map.image x∉busyForest chain threshold
  available : map.lowPayment⊆(Z.ordinaryStock C old).edges
  charged : ∀ y,forestLoad (forestCharges T.graph low map.image++chain) y≤threshold+cut
  degreeCharge : ∀ a∈Z.regLabels,
    (map.paymentGraph (PartialEmbedding.lowOwner low)).degree a≤
      forestLoad (forestCharges T.graph low map.image) a

namespace PaidLowGiant
variable {Z C old T s chain banned threshold cut} (P : Z.PaidLowGiant C old T (low:=low) s chain banned threshold cut)

theorem safe : Z.CrossDebitSafe C P.map.lowPayment :=
  Z.cross_safe_of_policy C P.available

theorem new_nodup (nd : old.Nodup) : (old++P.map.lowPayment).Nodup :=
  List.nodup_append.mpr ⟨nd,P.map.payment_nodup _,fun x xm y ym eq => by
    have support := P.available ym
    exact (mem_debitForest.mp (OrdinaryPolicy.mem_policy.mp support).1).2 (eq ▸ xm)⟩

end PaidLowGiant

/-- The chart uses actual old safe damage. Neither the primitive stock
nor the blacklist is recomputed by returning old edges to the pool. -/
theorem install_low_giant (root : Fin T.order)
    (nd : (low++fixed).Nodup) (seedFringe : ∀ x∈fixed,s.image x∈Z.fringeLabels)
    (size : ∀ x∈low,T.graph.degree x≤cut)
    (oldCharge : ∀ y,forestLoad chain y≤threshold+cut)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (debitCap : Nat)
    (spent : ∀ i x,(Z.priorSafeDamage C old oldND).degree ((Z.regLoc i).toFun x)≤debitCap)
    (room : low.length+banned.length+(busyForest chain threshold).length+debitCap≤n)
    (attachments : ∀ x∈low,∀ y∈fixed,T.graph.Adj x y→
      ∀ a∈Z.regLabels,a∉banned→a∉busyForest chain threshold→
        Orientation.name (a,s.image y)∉old.map Subtype.val) :
    Nonempty (Z.PaidLowGiant C old T (low:=low) s chain banned threshold cut) := by
  let bWidth := width n R
  let R := Z.regLabels
  let A := banned++busyForest chain threshold
  let P := maskForest R A
  let used := Z.safeAfter C old oldND
  let H := Z.lowGiantHost C old T s
  let L := orderedForest T root low
  have LP := orderedForest_perm T root low
  have Lnd : (L++fixed).Nodup := (LP.append_right _).nodup_iff.mpr nd
  have RN := Z.block_labels_nd (List.nodup_finRange _)
  have PN := maskForest_nodup (banned:=A) RN
  have poolSize := maskForest_length (banned:=A) RN
  have physical := Z.regular_cover_count
  change R.length+Z.fringeLabels.length=m+1+p at physical
  have len : L.length≤P.length := by
    change R.length≤P.length+A.length at poolSize
    have o := LP.length_eq
    change L.length=low.length at o
    unfold A at poolSize
    rw [List.length_append] at poolSize
    omega
  have regions (a : Fin (m+1+p)) (ha : a∈R) : a∉Z.fringeLabels := by
    obtain ⟨i,_,u,eq⟩ := Z.block_labels_mem.mp ha
    exact eq ▸ Z.reg_addr_fringe i u
  have oldAvail (x : Fin (m+1+p)) (xr : x∈R) : (forestNeighbors H P x).length≥L.length := by
    obtain ⟨i,_,u,eq⟩ := Z.block_labels_mem.mp xr
    have enlarged : 199*n≤100*(Z.l*bWidth) := by
      have len := Z.block_labels_size (List.finRange Z.l)
      rw [List.length_finRange] at len
      change R.length=Z.l*bWidth at len
      have regularSize : 199*n≤100*R.length := by omega
      rw [len] at regularSize
      exact regularSize
    have safe := Z.selected_safe_floor C many i u
    have full :(forestNeighbors (Z.safeHost (Z.selectedPair C)) R x).length≥n := by
      rw [eq] at safe
      rw [Nat.mul_assoc] at safe
      change 53*(Z.l*bWidth)≤100*(forestNeighbors (Z.safeHost (Z.selectedPair C)) R x).length at safe
      omega
    have reduced := Z.safeAfter_neighborhood C old oldND x
    have damaged : (Z.priorSafeDamage C old oldND).degree x≤debitCap := eq ▸ spent i u
    have move := safeForest_neighbors used H R A [] x RN (by
      intro a ar _ adj
      exact overlay_contains (Z.safe_after_base C oldND adj))
    have Lsize : L.length=low.length := LP.length_eq
    change (forestNeighbors (Z.safeHost (Z.selectedPair C)) R x).length≤(forestNeighbors used R x).length+(Z.priorSafeDamage C old oldND).degree x at reduced
    change (forestNeighbors used R x).length≤(forestNeighbors H P x).length+A.length+0 at move
    rw [show A.length=banned.length+(busyForest chain threshold).length from List.length_append] at move
    calc
      L.length = low.length := Lsize
      _ ≤ (forestNeighbors H P x).length := by omega
  let installed := (s.inSeedOverlay (Z.ordinaryStock C old)).relist (nextLive:=[]++fixed) (by simp)
  obtain ⟨out,ext,placed⟩ := completeForest T H root P (fun a => a∈R) fixed [] L installed PN
    (fun a am => (mem_maskForest.mp am).1) Lnd (orderedForest_ordered T root low) len
    (by simp) oldAvail
    (fun a am y yf eq => regions a (mem_maskForest.mp am).1 (eq.symm ▸ seedFringe y yf))
    (fun x xl y yf xy a am => by
      have ag := mem_maskForest.mp am
      have yS := seedFringe y yf
      have no := regions a ag.1
      have ne : a≠s.image y := fun eq => no (eq.symm ▸ yS)
      have notSpent := attachments x (LP.mem_iff.mp xl) y yf xy a ag.1
        (fun m => ag.2 (List.mem_append_left _ m))
        (fun m => ag.2 (List.mem_append_right _ m))
      let e := Edge.ofDistinct a (s.image y) ne
      have unpaid : e∉old := by
        intro em
        exact notSpent (List.mem_map.mpr ⟨e,em,Leaf.name_ofDistinct ne⟩)
      have allowed : (debitForest (Edge.graphComplete (m+1+p)) old).Adj a (s.image y) := by
        have ways : (a=e.low ∧ s.image y=e.high) ∨ (a=e.high ∧ s.image y=e.low) := by
          unfold e Edge.ofDistinct
          split
          · exact Or.inl ⟨rfl,rfl⟩
          · exact Or.inr ⟨rfl,rfl⟩
        exact ⟨e,mem_debitForest.mpr ⟨Edge.mem_complete _,unpaid⟩,ways⟩
      exact overlay_contains (OrdinaryPolicy.adj_policy.mpr ⟨allowed,.inr (.inl yS)⟩))
  let f := out.relist (nextLive:=low++fixed) (by
    intro x
    have mem : x∈L↔x∈low := LP.mem_iff
    rw [List.nil_append,List.mem_append,List.mem_append,mem])
  have stable (x : Fin T.order) (hx : x∈fixed) : f.image x=s.image x := ext x hx
  have legal (x : Fin T.order) (hx : x∈low) :
      f.image x∈R ∧ f.image x∉banned ∧ f.image x∉busyForest chain threshold := by
    have h := mem_maskForest.mp (placed x (LP.mem_iff.mpr hx))
    exact ⟨h.1,fun m => h.2 (List.mem_append_left _ m),fun m => h.2 (List.mem_append_right _ m)⟩
  have support := f.low_spent_in_base (fun x xm => (legal x xm).1)
    (fun e em => s.seedEnds (fun x xm xr => regions _ xr (seedFringe x xm)) em)
  have freshND : (low.map f.image).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_append.mp nd).1.imp_of_mem
    intro a b am bm ne eq
    exact ne (f.injectiveOn (List.mem_append_left _ am) (List.mem_append_left _ bm) eq)
  have charge := forest_charge_batch T.graph chain low f.image threshold cut freshND oldCharge
    (fun x xm => (legal x xm).2.2) size
  refine ⟨⟨f,stable,legal,support,charge,?_⟩⟩
  intro a ar
  by_cases hit : a∈low.map f.image
  · obtain ⟨x,xm,eq⟩ := List.mem_map.mp hit
    have h := f.payment_degree (PartialEmbedding.lowOwner low) (List.mem_append_left _ xm)
    exact eq ▸ Nat.le_trans h (forest_charge_at T.graph low f.image x xm)
  · have h := f.payment_degree_off (PartialEmbedding.lowOwner low) (y:=a) (by
      intro x xm eq
      rcases List.mem_append.mp xm with lx|fx
      · exact hit (List.mem_map.mpr ⟨x,lx,eq⟩)
      · exact regions a ar (eq ▸ ((stable x fx).symm ▸ seedFringe x fx)))
    rw [h]
    exact Nat.zero_le _

end Regular.Layout
end BHPT.SmallCore

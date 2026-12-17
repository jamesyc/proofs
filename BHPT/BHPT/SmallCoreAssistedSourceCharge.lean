module
public import BHPT.SmallCoreAssistedCharge

@[expose] public section

namespace BHPT.SmallCore.Assisted

theorem mass_exchange (L : List α) (M : List β) (f : α→β→Nat) :
    mass L (fun a => mass M (f a))=mass M (fun b => mass L (fun a => f a b)) := by
  induction L with
  | nil =>
    change 0=mass M (fun _ => 0)
    simp [mass_const]
  | cons a l ih =>
    change mass M (f a)+mass l (fun a => mass M (f a))=
      mass M (fun b => f a b+mass l (fun x => f x b))
    rw [mass_add,ih]

theorem mass_filter_unit (L : List α) (p : α→Bool) :
    (L.filter p).length=mass L (fun a => if p a then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    change (List.filter p (a::l)).length=(if p a then 1 else 0)+mass l _
    cases hp : p a <;> simp [hp,ih,Nat.add_comm]

theorem edge_incidence_count (Q : List (Fin w)) (nd : Q.Nodup) (e : Edge w) :
    (Q.filter (fun x => Graph.incident x e)).length=
      (if e.low∈Q then 1 else 0)+(if e.high∈Q then 1 else 0) := by
  let F := Q.filter (fun x => Graph.incident x e)
  let W := [e.low,e.high].filter (fun x => decide (x∈Q))
  have nn : [e.low,e.high].Nodup := by simp [e.low_ne_high]
  have same : F.Perm W := (List.perm_ext_iff_of_nodup (nd.filter _) (nn.filter _)).mpr (by
    intro x
    simp [Graph.incident,And.comm])
  have n := same.length_eq
  change F.length=_
  rw [n]
  by_cases h : e.low∈Q <;> by_cases k : e.high∈Q <;> simp [W,h,k]

theorem incident_sum (Q : List (Fin w)) (nd : Q.Nodup) (E : List (Edge w)) :
    mass E (fun e => (if e.low∈Q then 1 else 0)+(if e.high∈Q then 1 else 0))=
      mass Q (fun x => (debitTargets E x).length) := by
  calc
    _=mass E (fun e => (Q.filter (fun x => Graph.incident x e)).length) := by
      apply congrArg _
      funext e
      exact (edge_incidence_count Q nd e).symm
    _=mass E (fun e => mass Q (fun x => if Graph.incident x e then 1 else 0)) := by
      simp only [mass_filter_unit]
    _=mass Q (fun x => mass E (fun e => if Graph.incident x e then 1 else 0)) := mass_exchange _ _ _
    _=mass Q (fun x => (debitTargets E x).length) := by
      simp only [←mass_filter_unit,debitTargets,List.length_map]
      rfl

/-- Previously realized donor-to-Q incident edge charges are paid by
the original source core degree of the actual Q sites. Vertices not
mapped to Q do not contribute to the charge count, including all
passive or outside ordinary donor addresses. -/
theorem q_source_charge {G : Graph v} {A : Graph w} {live : List (Fin v)}
    (P : PartialEmbedding G A live) (owner : Edge v→Bool) (ln : live.Nodup)
    (Q : List (Fin w)) (qn : Q.Nodup) (price : Fin v→Nat)
    (weight : ∀ u∈live,P.image u∈Q→(G.induce live).degree u≤price u) :
    mass (P.payment owner) (fun e => (if e.low∈Q then 1 else 0)+(if e.high∈Q then 1 else 0))≤
      mass (live.filter (fun u => decide (P.image u∈Q))) price := by
  rw [incident_sum Q qn]
  let fee := fun x => (debitTargets (P.payment owner) x).length
  let U := live.filter (fun u => decide (P.image u∈Q))
  let V := Q.filter (fun x => decide (x∈live.map P.image))
  have out (x : Fin w) (no : x∉live.map P.image) : fee x=0 := by
    have empty := P.payment_debit_zero owner (fun u hm eq => no (List.mem_map.mpr ⟨u,hm,eq⟩))
    change (debitTargets (P.payment owner) x).length=0
    rw [empty]
    rfl
  have cut : mass Q fee=mass V fee := by
    unfold V mass
    rw [DegreeLedger.sum_filter_as_weight]
    apply congrArg _
    apply List.map_congr_left
    intro x _
    by_cases hm : x∈live.map P.image <;> simp [hm,out x]
  have p : V.Perm (U.map P.image) := by
    have dn : U.Nodup := ln.filter _
    have uND : (U.map P.image).Nodup := List.pairwise_map.mpr (dn.imp_of_mem (fun ha hb ne e =>
      ne (P.injectiveOn (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 e)))
    apply (List.perm_ext_iff_of_nodup (qn.filter _) uND).mpr
    intro x
    change x∈Q.filter _ ↔ x∈U.map P.image
    rw [List.mem_filter]
    constructor
    · rintro ⟨xq,xu⟩
      obtain ⟨u,um,e⟩ := List.mem_map.mp (of_decide_eq_true xu)
      exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨um,decide_eq_true (e.symm ▸ xq)⟩,e⟩
    · intro xh
      obtain ⟨u,um,e⟩ := List.mem_map.mp xh
      obtain ⟨inL,inQ⟩ := List.mem_filter.mp um
      exact ⟨e ▸ of_decide_eq_true inQ,decide_eq_true (List.mem_map.mpr ⟨u,inL,e⟩)⟩
  have eq (L M : List (Fin w)) (same : L.Perm M) : mass L fee=mass M fee := by
    induction same with
    | nil => rfl
    | cons x _ ih => exact congrArg (fun p => fee x+p) ih
    | swap => change fee _+(fee _+_) = fee _+(fee _+_); omega
    | trans _ _ a b => exact a.trans b
  rw [cut,eq V _ p]
  have mapEq : mass (U.map P.image) fee=mass U (fun u => fee (P.image u)) := by
    simp [mass,List.map_map,Function.comp_def]
  rw [mapEq]
  exact DegreeLedger.sum_map_le U _ _ (fun u um => by
    have m := List.mem_filter.mp um
    exact Nat.le_trans (P.payment_debit_charge owner m.1 rfl)
      (weight u m.1 (of_decide_eq_true m.2)))

end BHPT.SmallCore.Assisted

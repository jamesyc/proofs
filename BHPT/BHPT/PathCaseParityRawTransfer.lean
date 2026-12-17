module
public import BHPT.PathCaseParityRaw

@[expose] public section

namespace BHPT.PathCase.ParityOrientation
open Coins SmallCore
variable {v g : Nat}
variable (L : LeafRoster v g) (H : Graph v)

theorem raw_iff_adj {x : Fin v} {a : Fin L.count} :
    Raw L H x a ↔ L.allowed (L.guest a) x=true ∧ H.Adj (L.parent a) x := by
  constructor
  · rintro ⟨h,d,e⟩
    let p : RealLeafEdge v := ⟨L.parent a,x,d⟩
    exact ⟨h,p.image,e,(image_endpoints p).elim
      (fun q => .inl ⟨q.1.symm,q.2.symm⟩) (fun q => .inr ⟨q.2.symm,q.1.symm⟩)⟩
  · rintro ⟨h,j⟩
    exact ⟨h,Graph.adj_ne j,H.mem_edge_of_adj _ j⟩

theorem joint_is_actual (a b : Fin L.count) : joints L H a b=L.jointCandidates H a b := by
  have e (x : Fin v) : H.Adj (L.parent b) x ↔ H.Adj x (L.parent b) := by
    constructor <;> rintro ⟨f,hm,⟨h,k⟩|⟨h,k⟩⟩
    · exact ⟨f,hm,.inr ⟨k,h⟩⟩
    · exact ⟨f,hm,.inl ⟨k,h⟩⟩
    · exact ⟨f,hm,.inr ⟨k,h⟩⟩
    · exact ⟨f,hm,.inl ⟨k,h⟩⟩
  unfold joints LeafRoster.jointCandidates commonCandidates
  apply List.filter_congr
  intro x h
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,raw_iff_adj,e,List.mem_filter,h,true_and,
    Bool.and_eq_true_iff]
  grind

theorem room_from_small_eps (v q : Nat) (eps : Rat) (v0 : 0<v) (qv : q≤v)
    (eps0 : 0<eps) (epsCheck : 4*eps*(v:Rat)≤(q:Rat)) :
    ((v-q:Nat):Rat)*(1+2*eps)<(1-eps)*(1-eps)*(v:Rat) := by
  let n : Rat := v
  let a : Rat := q
  let r : Rat := ((v-q:Nat):Rat)
  have n0 : 0<n := Rat.natCast_pos.mpr v0
  have rel : r+a=n := by
    change (((v-q):Nat):Rat)+(q:Rat)=(v:Rat)
    rw [←Rat.natCast_add,Nat.sub_add_cancel qv]
  have less : r≤n := Rat.natCast_le_natCast.mpr (Nat.sub_le _ _)
  have p0 : 0≤2*eps := Rat.mul_nonneg (by decide) (Rat.le_of_lt eps0)
  have e2 := Rat.mul_le_mul_of_nonneg_right less p0
  have epssq := Rat.mul_pos (Rat.mul_pos eps0 eps0) n0
  have left : r*(1+2*eps)=r+r*(2*eps) := by rw [Rat.mul_add,Rat.mul_one]
  have right : (1-eps)*(1-eps)*n=n-2*eps*n+eps*eps*n := by
    simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.add_mul,Rat.one_mul,Rat.mul_one,Rat.neg_mul,Rat.mul_neg]
    grind
  change r*(1+2*eps)<(1-eps)*(1-eps)*n
  rw [left,right]
  change 4*eps*n≤a at epsCheck
  grind

end BHPT.PathCase.ParityOrientation

namespace BHPT.PathCase.ParityRaw
open Coins SmallCore
variable {v g : Nat} (L : LeafRoster v g) (excluded : Fin v → Fin v → Bool)

private theorem true_omit_cap (x : Fin v) (U : List (Fin g)) (GC : Nat)
    (guest : ∀ i,L.guestCount i≤GC) (ω : RawAddress v g→Bool) :
    ((hits L excluded ω x).filter fun a => decide (L.guest a.val∈U)).length≤U.length*GC := by
  classical
  let X := ((hits L excluded ω x).filter fun a => decide (L.guest a.val∈U)).map Subtype.val
  let cover (i : Fin g) := (List.finRange L.count).filter (fun a => L.guest a == i)
  have nd : X.Nodup := by
    have h : X.Sublist ((candidates L excluded x).attach.map Subtype.val) :=
      (List.filter_sublist.trans List.filter_sublist).map _
    rw [List.attach_map_subtype_val] at h
    exact h.nodup ((List.nodup_finRange _).filter _)
  have sub : X⊆U.flatMap cover := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have h := decide_eq_true_eq.mp (List.mem_filter.mp hz).2
    exact List.mem_flatMap.mpr ⟨L.guest z.val,h,
      List.mem_filter.mpr ⟨List.mem_finRange _,beq_self_eq_true _⟩⟩
  have ou (W : List (Fin g)) : (W.flatMap cover).length≤W.length*GC := by
    induction W with
    | nil => simp
    | cons i W ih =>
      have e := guest i
      change (List.finRange L.count).countP (fun a => L.guest a == i)≤GC at e
      rw [List.countP_eq_length_filter] at e
      change (cover i).length≤GC at e
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  exact Nat.le_trans (by simpa only [X,List.length_map] using nd.length_le_of_subset sub) (ou U)

/-- A raw weighted incoming count transfers through only the changed
guest masks and the explicitly fixed omitted physical addresses. No
physical edit count is multiplied by a host-size-dependent load. -/
theorem hits_transfer (H : Graph v) (x : Fin v) (U : List (Fin g)) (GC : Nat)
    (guest : ∀ i,L.guestCount i≤GC) (ω : RawAddress v g→Bool)
    (safe : ∀ a : Candidate L excluded x, ω (.inl (physical L excluded a))=true →
      physical L excluded a∈H.edges)
    (mask : ∀ i, rawAllowed ω i x=true → i∉U → L.allowed i x=true) :
    (hits L excluded ω x).length≤ (ParityOrientation.heads L H x).length+U.length*GC := by
  classical
  let Y := hits L excluded ω x
  let p (a : Candidate L excluded x) := decide (L.guest a.val∈U)
  let A := (Y.filter fun a => !p a).map Subtype.val
  have nd : A.Nodup := by
    have h : A.Sublist ((candidates L excluded x).attach.map Subtype.val) :=
      (List.filter_sublist.trans List.filter_sublist).map _
    rw [List.attach_map_subtype_val] at h
    exact h.nodup ((List.nodup_finRange _).filter _)
  have sub : A⊆ParityOrientation.heads L H x := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have k := List.mem_filter.mp hb
    have h := hit_bits L excluded ω k.1
    have m : L.guest b.val∉U := by
      intro J
      have a := k.2
      simp [p,J] at a
    exact (ParityOrientation.mem_heads L H).mpr
      ⟨mask _ h.2 m,candidate_ne L excluded b,safe b h.1⟩
  have w : (Y.filter fun a => !p a).length≤(ParityOrientation.heads L H x).length := by
    simpa only [A,List.length_map] using nd.length_le_of_subset sub
  have s := Graph.length_filter_split Y p
  have o := true_omit_cap L excluded x U GC guest ω
  change (Y.filter p).length≤U.length*GC at o
  change Y.length≤_
  omega

end BHPT.PathCase.ParityRaw

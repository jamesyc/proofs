module
public import BHPT.SmallCoreAssistedDonorStock
public import BHPT.SmallCoreAssistedNoHelp

@[expose] public section

namespace BHPT.SmallCore.ExceptionalCyclic
open Assisted

/-- Consecutive cyclic vertices, with no group or computation
certificate needed for cyclic shift and its inverse. -/
def shift (enough : J≤m) (i : Fin m) (j : Fin J) : Fin m :=
  ⟨if i.val+j.val<m then i.val+j.val else i.val+j.val-m,by
    have a := i.isLt
    have b := j.isLt
    split <;> omega⟩

theorem shift_cases (enough : J≤m) (i : Fin m) (j : Fin J) :
    (shift enough i j).val=i.val+j.val ∨ (shift enough i j).val+m=i.val+j.val := by
  unfold shift
  have a := i.isLt
  have b := j.isLt
  split
  · exact .inl rfl
  · right
    change i.val+j.val-m+m=i.val+j.val
    omega

def unshift (enough : J≤m) (x : Fin m) (j : Fin J) : Fin m :=
  ⟨if j.val≤x.val then x.val-j.val else x.val+m-j.val,by
    have a := x.isLt
    have b := j.isLt
    split <;> omega⟩

theorem shift_left_inverse (enough : J≤m) (x : Fin m) (j : Fin J) :
    shift enough (unshift enough x j) j=x := by
  apply Fin.ext
  have a := x.isLt
  have b := j.isLt
  unfold shift unshift
  dsimp
  split <;> split <;> omega

theorem shift_guest_injective (enough : J≤m) (j : Fin J) {i k : Fin m}
    (eq : shift enough i j=shift enough k j) : i=k := by
  apply Fin.ext
  have l := congrArg Fin.val eq
  have a := i.isLt
  have b := k.isLt
  rcases shift_cases enough i j with x|x <;> rcases shift_cases enough k j with y|y <;> omega

theorem shift_site_injective (enough : J≤m) (i : Fin m) {j k : Fin J}
    (eq : shift enough i j=shift enough i k) : j=k := by
  apply Fin.ext
  have l := congrArg Fin.val eq
  have a := j.isLt
  have b := k.isLt
  rcases shift_cases enough i j with x|x <;> rcases shift_cases enough i k with y|y <;> omega

def phase (jp : 0<J) (h : Fin p) : Fin J := ⟨h.val%J,Nat.mod_lt _ jp⟩

/-- All p passive heads use a single coordinate j=h mod J and the
actual quotient ticket h/J. p≤J times the lower pile cap is enough,
including the last partial pass around the cycle. -/
theorem ticket_rank {J p cap : Nat} (jp : 0<J) (room : p≤J*cap) (h : Fin p) :
    h.val/J<cap := (Nat.div_lt_iff_lt_mul jp).mpr (Nat.mul_comm J cap ▸ Nat.lt_of_lt_of_le h.isLt room)

theorem ticket_pair_inj {J p : Nat} (jp : 0<J) {a b : Fin p}
    (e : phase jp a=phase jp b) (f : a.val/J=b.val/J) : a=b := by
  apply Fin.ext
  have em : a.val%J=b.val%J := congrArg Fin.val e
  calc
    a.val=a.val%J+J*(a.val/J) := (Nat.mod_add_div a.val J).symm
    _=b.val%J+J*(b.val/J) := by rw [em,f]
    _=b.val := Nat.mod_add_div b.val J

variable {T : Tree} {A H : Graph w} {old : List (Fin T.order)}

def cycleLeaf (jp : 0<J) (cap : Nat) (room : p≤J*cap)
    (site : Fin J→Fin T.order) (stock : ∀ j,cap≤(freeTips T old (site j)).length) (h : Fin p) : Fin T.order :=
  (freeTips T old (site (phase jp h))).get ⟨h.val/J,Nat.lt_of_lt_of_le (ticket_rank jp room h) (stock _)⟩

structure OriginalCyclicReceipt (f : PartialEmbedding T.graph H old) (head : Fin p→Fin w)
    (site : Fin J→Fin T.order) (jp : 0<J) where
  leaf : Fin p→Fin T.order
  leafInj : ∀ ⦃a b⦄,leaf a=leaf b→a=b
  new : ∀ h,leaf h∉old
  parent : ∀ h,leaf h∈withheldLeaves T.graph (site (phase jp h))
  out : PartialEmbedding T.graph H (old++(List.finRange p).map leaf)
  extendsOld : ∀ u∈old,out.image u=f.image u
  assigned : ∀ h,out.image (leaf h)=head h
  paid : List (Edge w)
  paidND : paid.Nodup
  available : paid⊆A.edges
  exactEdges : ∀ e,e∈paid ↔ ∃ h,endpoint e (f.image (site (phase jp h))) ∧ endpoint e (head h)

private theorem unique_spoke {e f : Edge w} {x y : Fin w}
    (a : endpoint e x) (b : endpoint e y) (c : endpoint f x) (d : endpoint f y) (ne : x≠y) :
    e=f := by
  have ordered (e : Edge w) := e.property
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d
  all_goals first
    | exact False.elim (ne (a.trans b.symm))
    | exact False.elim (ne (c.trans d.symm))
    | exact Subtype.ext (Prod.ext (a.symm.trans c) (b.symm.trans d))
    | exact Subtype.ext (Prod.ext (b.symm.trans d) (a.symm.trans c))
    | have L := ordered e; have M := ordered f
      change e.low.val<e.high.val at L
      change f.low.val<f.high.val at M
      rw [←a,←b] at L <;> rw [←c,←d] at M <;> omega

/-- Generic physical rejoin for a previously selected original tip
per head. Cyclic quotient allocation and the integral spread factor
both invoke this one proof. -/
theorem pay_explicit_original {f : PartialEmbedding T.graph H old} (head : Fin p→Fin w)
    (headInj : ∀ ⦃a b⦄,head a=head b→a=b) (site : Fin J→Fin T.order)
    (jp : 0<J) (leaf : Fin p→Fin T.order)
    (inj : ∀ ⦃a b⦄,leaf a=leaf b→a=b)
    (live : ∀ j,site j∈old) (own : ∀ h,leaf h∈withheldLeaves T.graph (site (phase jp h)))
    (new : ∀ h,leaf h∉old) (unseen : ∀ h,head h∉old.map f.image)
    (fresh : ∀ h,A.Adj (f.image (site (phase jp h))) (head h))
    (ambient : A.edges⊆H.edges) : ∃ R : OriginalCyclicReceipt (A:=A) f head site jp,R.leaf=leaf := by
  let L : List (Payment T w) := (List.finRange p).map (fun h => ((site (phase jp h),leaf h),head h))
  have tips : L.map (fun a => a.1.2)=(List.finRange p).map leaf := by
    simp [L,List.map_map,Function.comp_def]
  have heads : L.map Prod.snd=(List.finRange p).map head := by
    simp [L,List.map_map,Function.comp_def]
  have ok : ∀ a∈L,legalSpoke (A:=A) f a := by
    intro a h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact ⟨live _,own u,new u,unseen u,fresh u⟩
  have nd : (L.map (fun a => a.1.2)).Nodup := tips.symm ▸
    List.Pairwise.map _ (fun a b z eq => z (inj eq)) (List.nodup_finRange _)
  have hn : (L.map Prod.snd).Nodup := heads.symm ▸
    List.Pairwise.map _ (fun a b z eq => z (headInj eq)) (List.nodup_finRange _)
  obtain ⟨Q,hold,arrives,paid⟩ := realize f L ok nd hn ambient
  let out := Q.relist (nextLive:=old++(List.finRange p).map leaf)
    (by intro x; rw [tips])
  let E := L.attach.map (fun a => paidEdge f ⟨a.val,ok a.val a.property⟩)
  refine ⟨⟨leaf,(fun {a b} eq => inj eq),new,own,out,hold,?_,E,paid.1,paid.2.1,?_⟩,rfl⟩
  · intro h
    exact arrives _ (List.mem_map.mpr ⟨h,List.mem_finRange _,rfl⟩)
  · intro e
    constructor
    · intro es
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp es
      obtain ⟨h,_,eq⟩ := List.mem_map.mp a.property
      have s := paid_endpoints f (A:=A) ⟨a.val,ok a.val a.property⟩
      exact ⟨h,(congrArg (fun g : Payment T w => f.image g.1.1) eq).symm ▸ s.1,
        (congrArg (endpoint (paidEdge f (A:=A) ⟨a.val,ok a.val a.property⟩)) (congrArg Prod.snd eq).symm).mp s.2⟩
    · rintro ⟨h,e₁,e₂⟩
      let a : Payment T w := ((site (phase jp h),leaf h),head h)
      have am : a∈L := List.mem_map.mpr ⟨h,List.mem_finRange _,rfl⟩
      let ticket : {i : Payment T w // legalSpoke (A:=A) f i} := ⟨a,ok a am⟩
      let k := paidEdge f ticket
      have n := A.adj_ne (fresh h)
      have ep := paid_endpoints f ticket
      have same := unique_spoke e₁ e₂ ep.1 ep.2 n
      have km : k∈E := List.mem_map.mpr ⟨⟨a,am⟩,List.mem_attach _ _,rfl⟩
      exact same ▸ km

theorem pay_explicit {f : PartialEmbedding T.graph H old} (head : Fin p→Fin w)
    (headInj : ∀ ⦃a b⦄,head a=head b→a=b) (site : Fin J→Fin T.order)
    (jp : 0<J) (leaf : Fin p→Fin T.order)
    (inj : ∀ ⦃a b⦄,leaf a=leaf b→a=b)
    (live : ∀ j,site j∈old) (own : ∀ h,leaf h∈withheldLeaves T.graph (site (phase jp h)))
    (new : ∀ h,leaf h∉old) (unseen : ∀ h,head h∉old.map f.image)
    (fresh : ∀ h,A.Adj (f.image (site (phase jp h))) (head h))
    (ambient : A.edges⊆H.edges) : Nonempty (OriginalCyclicReceipt (A:=A) f head site jp) := by
  obtain ⟨R,_⟩ := pay_explicit_original head headInj site jp leaf inj live own new unseen fresh ambient
  exact ⟨R⟩

/-- Actual original-tip implementation of one cyclic guest's entire
cut payment, after its independent auxiliary sites have been seeded.
Each h uses its native quotient ticket in the jth distinct pile. -/
theorem pay_one_cyclic {f : PartialEmbedding T.graph H old} (head : Fin p→Fin w)
    (headInj : ∀ ⦃a b⦄,head a=head b→a=b) (site : Fin J→Fin T.order)
    (siteInj : ∀ ⦃a b⦄,site a=site b→a=b) (jp : 0<J) {cap : Nat} (room : p≤J*cap)
    (stock : ∀ j,cap≤(freeTips T old (site j)).length)
    (live : ∀ j,site j∈old)
    (unseen : ∀ h,head h∉old.map f.image)
    (fresh : ∀ h,(A.Adj (f.image (site (phase jp h))) (head h)))
    (ambient : A.edges⊆H.edges) : Nonempty (OriginalCyclicReceipt (A:=A) f head site jp) := by
  let leaf := cycleLeaf (T:=T) (old:=old) jp cap room site stock
  let bucket := fun h : Fin p => freeTips T old (site (phase jp h))
  have inBucket (h : Fin p) : leaf h∈bucket h := List.get_mem _ _
  have own (h : Fin p) : leaf h∈withheldLeaves T.graph (site (phase jp h)) :=
    (List.mem_filter.mp (inBucket h)).1
  have new (h : Fin p) : leaf h∉old := by
    have z := (List.mem_filter.mp (inBucket h)).2
    simpa using z
  have inj (a b : Fin p) (eq : leaf a=leaf b) : a=b := by
    have z := original_tip_injective (T:=T) (A:=(site (phase jp a),leaf a))
      (B:=(site (phase jp b),leaf b)) (own a) (own b) eq
    have p := siteInj (congrArg Prod.fst z)
    have nd : (bucket a).Nodup := (withheld_distinct T.graph (site (phase jp a))).filter (fun u => !decide (u∈old))
    have buckets : bucket a=bucket b := congrArg (fun j => freeTips T old (site j)) p
    have ra : a.val/J<(bucket a).length :=
      Nat.lt_of_lt_of_le (ticket_rank jp room a) (stock _)
    have rb : b.val/J<(bucket b).length :=
      Nat.lt_of_lt_of_le (ticket_rank jp room b) (stock _)
    have raB : b.val/J<(bucket a).length := buckets.symm ▸ rb
    have ga : (bucket a)[a.val/J]'ra=leaf a := rfl
    have gb : (bucket b)[b.val/J]'rb=leaf b := rfl
    have co : (bucket a)[b.val/J]'raB=(bucket b)[b.val/J]'rb :=
      getElem_congr buckets rfl raB
    have j := nd.eq_of_getElem_eq ra raB (ga.trans (eq.trans (gb.symm.trans co.symm)))
    exact ticket_pair_inj jp p j
  exact pay_explicit head headInj site jp leaf (fun {a b} eq => inj a b eq)
    live own new unseen fresh ambient

end BHPT.SmallCore.ExceptionalCyclic

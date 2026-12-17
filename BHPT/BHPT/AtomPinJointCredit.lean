module
public import BHPT.AtomPinJointTail

@[expose] public section

/-! The one-target score is evaluated on the same exact physical
copies chosen by the joint allocation. The original matching
supplies the single-hit width for a given hub and host. -/
namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies

open Coins Nibble PinColor Binary
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

noncomputable def copyName (k : B.Copy) : PinName v g :=
  B.bank.fiberName (rosterHome H) B.named B.n B.keep k

theorem fibre_guest (h : {h // h∈H}) {k : B.Copy} (mem : k∈(B.fibre h).bank) :
    (B.copyName k).guest=h.val.guest := by
  have m := (List.mem_filter.mp (List.mem_filter.mp mem).1).2
  change rosterHubTest h.val (B.bank.prepared B.n B.keep).colored[k.val].1=true at m
  rw [B.bank.fiber_name_line (rosterHome H) B.named B.n B.keep k] at m
  simp only [rosterHubTest,pin_line_source,decide_eq_true_eq,Option.some.injEq] at m
  exact (Prod.mk.inj m).1

theorem fibre_tip_unique (h : {h // h∈H}) {k l : B.Copy}
    (bk : k∈(B.fibre h).bank) (bl : l∈(B.fibre h).bank)
    (hit : (B.copyName k).tip=(B.copyName l).tip) : k=l := by
  by_cases e : k=l
  · exact e
  · let A := B.bank.prepared B.n B.keep
    let I := executePlan A.plan (readPlan B.tape) B.d
    have liveK : I.mask k=true := (List.mem_filter.mp bk).2
    have liveL : I.mask l=true := (List.mem_filter.mp bl).2
    have eqK : A.colored[k.val].1=pinLine (B.copyName k) :=
      B.bank.fiber_name_line (rosterHome H) B.named B.n B.keep k
    have eqL : A.colored[l.val].1=pinLine (B.copyName l) :=
      B.bank.fiber_name_line (rosterHome H) B.named B.n B.keep l
    have clash : A.colored[k.val].1.2=A.colored[l.val].1.2 := by
      rw [eqK,eqL]
      apply Fin.ext
      simp only [pinLine,indexIn,B.fibre_guest h bk,B.fibre_guest h bl,hit]
    exact False.elim (I.true_disjoint ⟨e,.inr clash⟩ liveK liveL)

noncomputable def fixedCredit (h : {h // h∈H}) (w : Fin h.val.pins→Nat)
    (x : Fin v) (L : List B.Copy) : Nat :=
  Series fun j => if (L[j.val]?).map (fun k => (B.copyName k).tip)=some x then w j else 0

theorem fixed_credit_width (h : {h // h∈H}) (w : Fin h.val.pins→Nat) (x : Fin v) (L : List B.Copy)
    (good : (B.fibre h).Legal L) (a : Nat) (cap : ∀ j,w j≤a) :
    B.fixedCredit h w x L≤a := by
  let t (j : Fin h.val.pins) := decide ((L[j.val]?).map (fun k => (B.copyName k).tip)=some x)
  have same (j k : Fin h.val.pins) (m : t j=true) (n : t k=true) : j=k := by
    have jl : j.val<L.length := good.1.symm ▸ j.isLt
    have kl : k.val<L.length := good.1.symm ▸ k.isLt
    have pj : (B.copyName L[j.val]).tip=x := by
      simpa only [t,decide_eq_true_eq,List.getElem?_eq_getElem jl,Option.map_some,Option.some.injEq] using m
    have pk : (B.copyName L[k.val]).tip=x := by
      simpa only [t,decide_eq_true_eq,List.getElem?_eq_getElem kl,Option.map_some,Option.some.injEq] using n
    have eq := B.fibre_tip_unique h (good.2.2 (List.getElem_mem jl)) (good.2.2 (List.getElem_mem kl)) (pj.trans pk.symm)
    exact Fin.ext (good.2.1.getElem_inj.mp eq)
  have jump (T : List (Fin h.val.pins)) (nd : T.Nodup) :
      (T.map (fun j => if t j then w j else 0)).sum≤a := by
    induction T with
    | nil => simp
    | cons j T ih =>
      cases e : t j
      · simpa only [List.map_cons,List.sum_cons,e,Bool.false_eq_true,ite_false,Nat.zero_add] using
          ih (List.nodup_cons.mp nd).2
      · have z : (T.map (fun k => if t k then w k else 0)).sum=0 := by
          have eq : T.map (fun k => if t k then w k else 0)=T.map (fun _ => (0:Nat)) := by
            apply List.map_congr_left
            intro k km
            have r : t k=false := by
              cases l : t k
              · rfl
              · exact False.elim ((List.nodup_cons.mp nd).1 ((same j k e l).symm ▸ km))
            simp only [r,Bool.false_eq_true,ite_false]
          rw [eq,List.map_const',List.sum_replicate_nat,Nat.mul_zero]
        simpa only [List.map_cons,List.sum_cons,e,ite_true,z,Nat.add_zero] using cap j
  simpa only [fixedCredit,Orientation.series_map,t,decide_eq_true_eq] using
    jump (List.finRange h.val.pins) (List.nodup_finRange _)

theorem fixed_credit_mean (h : {h // h∈H}) (w : Fin h.val.pins→Nat) (x : Fin v) :
    PinSample.takeMean (B.fibre h).bank h.val.pins
      (fun L => (B.fixedCredit h w x L:Rat))=
      (Series w:Rat)*(((B.fibre h).bank.countP (fun k => decide ((B.copyName k).tip=x))):Rat)*
        ((B.fibre h).bank.length:Rat)⁻¹ := by
  let S := (B.fibre h).bank
  let f := fun k => indicator (decide ((B.copyName k).tip=x))
  have actual (L : List B.Copy) : (B.fixedCredit h w x L:Rat)=
      ((List.finRange h.val.pins).map (fun j => (w j:Rat)*PinSample.valueAt j.val f L)).sum := by
    rw [fixedCredit,Orientation.series_map,cast_sum_nat,List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    unfold PinSample.valueAt
    cases q : L[j.val]?
    · simp [q]
    · rename_i k
      by_cases m : (B.copyName k).tip=x <;> simp [q,f,m,indicator]
  have unit (j : Fin h.val.pins) :
      PinSample.takeMean S h.val.pins (fun L => (w j:Rat)*PinSample.valueAt j.val f L)=
        (((S.map f).sum)*((S.length:Rat)⁻¹))*(w j:Rat) := by
    have fits : h.val.pins≤S.length := (B.fibre h).enough
    rw [PinSample.uniform_scale,PinSample.uniform_slot_observable S h.val.pins j.val
      (B.fibre h).distinct fits j.isLt f,Rat.mul_comm]
  have count : (S.map f).sum=(S.countP (fun k => decide ((B.copyName k).tip=x)):Rat) := by
    unfold f indicator
    rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one,List.countP_eq_length_filter]
  simp only [actual]
  rw [PinSample.uniform_sum]
  change ((List.finRange h.val.pins).map (fun j => PinSample.takeMean S h.val.pins
    (fun L => (w j:Rat)*PinSample.valueAt j.val f L))).sum=(_*(_ : Rat))*((S.length:Rat)⁻¹)
  rw [List.map_congr_left (fun j _ => unit j),rat_sum_map_scale,count,Orientation.series_map,cast_sum_nat]
  simp only [List.map_map,Function.comp_def]
  grind

end BHPT.AtomPrep.PinMerge.FrozenHubCopies

module
public import BHPT.SolPinNominalDirection

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary PinSample
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M)

noncomputable def hasTip (h : {h // h∈H}) (y : Fin v) : Bool :=
  (B.fibre h).bank.any (fun k=>decide ((B.copyName k).tip=y))

theorem source_key (h : {h // h∈H}) {k : B.Copy} (mem : k∈(B.fibre h).bank) :
    hubKey h.val=((B.copyName k).guest,(B.copyName k).host) := by
  have m := (List.mem_filter.mp (List.mem_filter.mp mem).1).2
  change rosterHubTest h.val (B.bank.prepared B.n B.keep).colored[k.val].1=true at m
  rw [B.bank.fiber_name_line (rosterHome H) B.named B.n B.keep k] at m
  simp only [rosterHubTest,pin_line_source,decide_eq_true_eq,Option.some.injEq] at m
  exact m.symm

theorem hasTip_guest_inj (y : Fin v) (h l : {h // h∈H})
    (bh : B.hasTip h y=true) (bl : B.hasTip l y=true)
    (guest : h.val.guest=l.val.guest) : h=l := by
  obtain ⟨k,km,ky⟩ := List.any_eq_true.mp bh
  obtain ⟨q,qm,qy⟩ := List.any_eq_true.mp bl
  have tip := (of_decide_eq_true ky).trans (of_decide_eq_true qy).symm
  have eq : k=q := by
    by_cases e : k=q
    · exact e
    · apply False.elim
      let A := B.bank.prepared B.n B.keep
      let I := executePlan A.plan (readPlan B.tape) B.d
      have liveK : I.mask k=true := (List.mem_filter.mp km).2
      have liveQ : I.mask q=true := (List.mem_filter.mp qm).2
      have eqK : A.colored[k.val].1=pinLine (B.copyName k) :=
        B.bank.fiber_name_line (rosterHome H) B.named B.n B.keep k
      have eqQ : A.colored[q.val].1=pinLine (B.copyName q) :=
        B.bank.fiber_name_line (rosterHome H) B.named B.n B.keep q
      have clash : A.colored[k.val].1.2=A.colored[q.val].1.2 := by
        rw [eqK,eqQ]
        apply Fin.ext
        simp only [pinLine,indexIn,B.fibre_guest h km,B.fibre_guest l qm,guest,tip]
      exact I.true_disjoint ⟨e,.inr clash⟩ liveK liveQ
  have r := B.source_key h km
  have s := B.source_key l qm
  rw [eq] at r
  exact Subtype.ext (roster_key_reflect H B.unique h.property l.property (r.trans s.symm))

theorem winner_count (y : Fin v) :
    (H.attach.filter (fun h=>B.hasTip h y)).length≤g := by
  let L := (H.attach.filter (fun h=>B.hasTip h y)).map (fun h=>h.val.guest)
  have nd : H.Nodup := B.unique.of_map _ (fun _ _ ne eq=>ne (congrArg hubKey eq))
  have nodup : L.Nodup := by
    change List.Pairwise (· ≠ ·) L
    rw [show L=(H.attach.filter (fun h=>B.hasTip h y)).map (fun h=>h.val.guest) from rfl,
      List.pairwise_map,List.pairwise_filter]
    exact (Decomp.attach_nd nd).imp (by
      intro a b ne pa pb eq
      exact ne (B.hasTip_guest_inj y a b pa pb eq))
  have sub : L ⊆ List.finRange g := fun _ _ => List.mem_finRange _
  have le := List.Nodup.length_le_of_subset nodup sub
  simpa only [L,List.length_map,List.length_finRange] using le

end BHPT.AtomPrep.PinMerge.FrozenHubCopies

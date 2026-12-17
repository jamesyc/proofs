module
public import BHPT.PathCaseParityAB
public import BHPT.PathCaseAP3Bridge
public import BHPT.PathProgramInventory
public import BHPT.PathCaseRunCompose
public import BHPT.AtomRosterPinGuards

@[expose] public section

namespace BHPT.PathCase.ParityRaw
open SmallCore Coins Nibble AtomPrep AtomPrep.PinMerge
variable {v g : Nat} (L : LeafRoster v g) (O : List (Edge v))

def skipped (u x : Fin v) : Bool := decide (u∈oldNeighbors O x)

theorem skipped_safe (ω : RawAddress v g→Bool) (H : Graph v)
    (kept : Remove (rawGraph ω) H⊆O) (x : Fin v)
    (i : Candidate L (skipped O) x) (m : ω (.inl (physical L (skipped O) i))=true) :
    physical L (skipped O) i∈H.edges := by
  apply Classical.byContradiction
  intro h
  have e : physical L (skipped O) i∈O :=
    kept (Hall.mem_without.mpr ⟨List.mem_filter.mpr ⟨Edge.mem_complete _,m⟩,h⟩)
  have d := candidate_ne L (skipped O) i
  unfold physical at e
  rw [Run.edge_ofDistinct_comm d] at e
  have f := old_neighbors_cover O x (L.parent i.val) d.symm e
  have u := candidate_legal L (skipped O) i
  simp [skipped,f] at u

theorem many_candidates (PC : Nat) (cap : ∀ x,L.parentCount x≤PC) (x : Fin v) :
    L.count ≤ (candidates L (skipped O) x).length+((oldNeighbors O x).length+1)*PC := by
  let J := x::oldNeighbors O x
  let U := List.finRange L.count
  let cover y := U.filter (fun i=>L.parent i == y)
  have size : ∀ Z : List (Fin v),(Z.flatMap cover).length≤Z.length*PC := by
    intro Z
    induction Z with
    | nil => simp
    | cons y Z ih =>
      have r := cap y
      rw [LeafRoster.parentCount,List.countP_eq_length_filter] at r
      change (cover y).length≤PC at r
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  have sub : U⊆(candidates L (skipped O) x ++ J.flatMap cover) := by
    intro i mi
    by_cases h : L.parent i ∈ J
    · exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨L.parent i,h,List.mem_filter.mpr ⟨mi,beq_self_eq_true _⟩⟩)
    · simp only [J,List.mem_cons,not_or] at h
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨mi,by simp [skipped,h.1,h.2]⟩)
  have b := (List.nodup_finRange L.count).length_le_of_subset sub
  rw [List.length_finRange,List.length_append] at b
  exact Nat.le_trans b (Nat.add_le_add_left (size J) _)

end BHPT.PathCase.ParityRaw
namespace BHPT.PathCase.ParityOrientation
open Coins Nibble RawThin ParityRaw AtomPrep PinMerge
variable {v g c : Nat} (L : LeafRoster v g) (O : List (Edge v))
  {P : BulkPaint v g c} {X : List (P3Read v g c)} {s : Fin g→Rat} {k : BulkKeep v g}
  {J₀ J₁ J₂ J : List (Fin g)} {n₀ : J₀.Nodup} {n₁ : J₁.Nodup} {n₂ : J₂.Nodup}
  {nJ : J.Nodup} {δ t p ρ : Rat}
local notation "Raw" => fullRawMenu (v:=v) J₀ J₁ J₂ n₀ n₁ n₂ J nJ
local notation "V" => (v:Rat)

variable (H : Graph v) 
variable (θ : P3Outer L (skipped O) (fullRawMenu J₀ J₁ J₂ n₀ n₁ n₂ J nJ) P X δ p ρ s k)
include θ

theorem lifts (hz : δ<t) :
    (∀ i,LiftA t p s (raw θ.tape) (singleStar L i)) ∧
    (∀ i j,∀ ne : L.apart i j,LiftA t p s (raw θ.tape) (pairStar L ne)) := by
  have all (B : RawStar v g) (m : RawQuery.neighbors B ∈ Raw) :
      LiftA t p s (raw θ.tape) B := by
    have z := θ.raw_query _ m
    change Box (((B.hits (raw θ.tape)).length:Rat)*V⁻¹-B.forecast p s) δ at z
    unfold Box at z
    unfold LiftA Close
    grind only
  refine ⟨?_,?_⟩
  · intro i;apply all
    apply List.mem_append_left
    apply List.mem_append_right
    exact joint_rooms_full [L.parent i] [L.guest i] (by simp) (by simp) (by simp) (by simp)
  · intro i j ne;apply all
    apply List.mem_append_left
    apply List.mem_append_right
    exact joint_rooms_full [L.parent i,L.parent j] [L.guest i,L.guest j]
      (by simp [ne.2]) (by simp [ne.1]) (by simp) (by simp)

theorem inbound (h : δ<t) (v0 : 0<v)
    (GC u : Nat) (x : Fin v)
    (guest : ∀ i,L.guestCount i≤GC)
    (safe : Remove (rawGraph (raw θ.tape)) H⊆O)
    (edit : edits (List.finRange g) (fun i=>rawAllowed (raw θ.tape) i x)
      (fun i=>L.allowed i x)≤u) :
    (forecast L (skipped O) p s x-t)*V-((u*GC:Nat):Rat)≤((heads L H x).length:Rat) := by
  let F i := rawAllowed (raw θ.tape) i x
  let lost := (List.finRange g).filter (fun i=>F i != L.allowed i x)
  have n : lost.length≤u := by
    rw [edits,List.countP_eq_length_filter] at edit
    exact edit
  apply Rat.le_trans _ (inbound_bounds L H (skipped O) t p s (raw θ.tape) v0 GC x lost
    guest (skipped_safe L O _ H safe x) ?_ ?_)
  · have f := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right GC n)
    grind only
  · intro i raw no
    have e : F i=L.allowed i x := by
      by_cases d : F i=L.allowed i x
      · exact d
      · exact False.elim (no (List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr d⟩))
    exact e.symm.trans raw
  · have f := θ.raw_inbound x
    unfold Box at f
    unfold Close
    grind only

end BHPT.PathCase.ParityOrientation
namespace BHPT.PathCase.ParityOrientation
open SmallCore Coins Nibble
variable {v g : Nat} (L : LeafRoster v g)
local notation "V" => (v:Rat)

theorem real_rate (B : RawStar v g) (v0 : 0<v) (p : Rat) (s : Fin g→Rat) :
    B.forecast p s*V=(V-(B.centers.length:Rat))*
      (p^B.centers.length*(B.flags.map (fun a=>prescribedWeight (s a.1) (some a.2))).prod) := by
  have e := (Hall.perm_without (List.nodup_finRange v) B.distinct
    (fun _ _=>List.mem_finRange _)).length_eq
  rw [List.length_append,List.length_finRange] at e
  have r := congrArg (fun n:Nat=>(n:Rat)) e
  change ((B.centers.length+B.targets.length:Nat):Rat)=V at r
  rw [Rat.natCast_add] at r
  rw [RawStar.forecast, Rat.mul_assoc, Rat.mul_comm _ V, ←Rat.mul_assoc, Rat.mul_assoc (B.targets.length:Rat), Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))]
  grind only

theorem single_rate (i : Fin L.count) (v0 : 0<v) (p : Rat) (s : Fin g→Rat) :
    (singleStar L i).forecast p s*V=(V-1)*(p*s (L.guest i)) := by
  rw [real_rate _ v0]
  simp [singleStar,prescribedWeight]

theorem pair_rate {i j : Fin L.count} (a : L.apart i j) (v0 : 0<v) (p : Rat) (s : Fin g→Rat) :
    (pairStar L a).forecast p s*V=(V-2)*(p*s (L.guest i))*(p*s (L.guest j)) := by
  rw [real_rate _ v0]
  simp [pairStar,prescribedWeight]
  grind only

end BHPT.PathCase.ParityOrientation
